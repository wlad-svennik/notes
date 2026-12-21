"""Clean Lean verification of Fusion eight-row tables, including kernel replay."""
import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from generate import generate

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
CHECKER = ['lean', '-j1', '-DElab.async=false']
JOBS = max(1, int(os.environ.get('JOBS', '1')))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(test, why):
    if not test:
        raise SystemExit(why)


def graph(src):
    modules = {f.stem: f.read_text() for f in src.glob('*.lean')}
    dep = {}
    todo = ['POPWIP']
    while todo:
        name = todo.pop()
        if name not in dep:
            dep[name] = [m for m in IMPORT.findall(modules[name]) if m in modules]
            todo.extend(dep[name])
    require(set(modules) == set(dep), 'Unreferenced modules in source tree')
    return list(graphlib.TopologicalSorter(dep).static_order())


def run(args, src, env, expected=0):
    p = subprocess.run(args, cwd=src, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    require(p.returncode == expected, f'{args} exited {p.returncode}\n{p.stdout[-4000:]}')
    return p.stdout


def audit(olean):
    names = ['Published.file_matches', 'Published.literal', 'FusionSearch.literal_program',
             'FusionSearch.roundtrip', 'FusionSearch.word_matches',
             'FusionSearch.halt_instruction', 'FusionSearch.table_checked',
             'FusionSearch.verified', 'FusionSequents.blank_popwip']
    output = ''.join((olean/(m+'.log')).read_text() for m in ('Published','Numerical','Verify','POPWIP'))
    for name in names:
        line = next((s for s in output.splitlines() if s.startswith(f"'{name}' ")), '')
        free = line.endswith('does not depend on any axioms')
        deps = re.fullmatch(r"'.*' depends on axioms: \[([^\]]+)\]", line)
        require(free or (deps and set(deps[1].split(', ')) <= ALLOWED),
                f'Unexpected axiom audit for {name}: {line}')
        if name.endswith(('file_matches', 'roundtrip', 'halt_instruction', 'word_matches')):
            require(free, f'Expected a direct equality check for {name}')
        if name == 'Published.literal':
            require(deps and deps[1] == 'Quot.sound', 'Unexpected dependency for Published.literal')
        print(line)
    sig = output[output.index('FusionSearch.table_checked :'):]
    print(sig.strip())
    print('Axiom audit passed.', flush=True)


def mutate(src, env, filename, module, marker):
    with tempfile.TemporaryDirectory(dir=src.parent) as tmp:
        temp = Path(tmp)
        for f in (module+'.lean', 'word.txt', 'machine.tm'):
            shutil.copyfile(src/f, temp/f)
        dest = temp/filename
        data = dest.read_bytes()
        if filename == 'machine.tm':
            # Toggle only the write bit of the first instruction.
            other = data[:4] + (b'0' if data[4:5] == b'1' else b'1') + data[5:]
        else:
            # Change only the first glyph.
            other = (b'Z' if data[0:1] != b'Z' else b'A') + data[1:]
        dest.write_bytes(other)
        text = run(CHECKER + [str(temp/(module+'.lean'))], temp, env, expected=1)
        require('error' in text and marker in text, 'Unexpected rejection\n' + text[:1000])
        print(f'Lean rejected one changed byte of {filename} in {module}.', flush=True)


def verify(inputs, dst, version):
    require(not dst.exists(), f'{dst} already exists. Use a fresh --out directory.')
    src, olean = dst/'source', dst/'olean'
    dst.mkdir(parents=True)
    print(f'=== {inputs.name} ===')
    print(version)
    for name in ('machine.tm','word.txt'):
        print(hashlib.sha256((inputs/name).read_bytes()).hexdigest(), name)
    meta = generate(inputs, src)
    shutil.copyfile(ROOT/'POPWIP.lean', src/'POPWIP.lean')
    print(' '.join(f'{k}={v}' for k,v in meta.items()), flush=True)
    for name in ('machine.tm','word.txt'):
        require((src/name).read_bytes() == (inputs/name).read_bytes(), f'Input changed: {name}')
    modules = graph(src)
    with (dst/'sources.sha256').open('w') as manifest:
        for f in sorted(src.iterdir()):
            print(hashlib.sha256(f.read_bytes()).hexdigest(), ' source/'+f.name, file=manifest)
    print(hashlib.sha256((dst/'sources.sha256').read_bytes()).hexdigest(), 'sources.sha256')
    olean.mkdir()
    env = dict(os.environ, LEAN_PATH=str(olean), LEAN_NUM_THREADS='1')
    def compile_one(m):
        text = run(CHECKER + ['-o', str(olean/(m+'.olean')), str(src/(m+'.lean'))], src, env)
        (olean/(m+'.log')).write_text(text)
        require('sorryAx' not in text and 'declaration uses `sorry`' not in text, m)

    dependencies = {m:[d for d in IMPORT.findall((src/(m+'.lean')).read_text())
                       if d in modules] for m in modules}
    topo = graphlib.TopologicalSorter(dependencies)
    topo.prepare()
    count = 0
    running = {}
    waiting = []
    with futures.ThreadPoolExecutor(JOBS) as pool:
        while topo.is_active():
            waiting.extend(topo.get_ready())
            while waiting and len(running) < JOBS:
                m = waiting.pop(0)
                running[pool.submit(compile_one, m)] = m
            done, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in done:
                task.result()
                m = running.pop(task)
                topo.done(m)
                count += 1
                print(f'{count}/{len(modules)} {m}', flush=True)
    print('Clean build passed.', flush=True)
    audit(olean)
    def replay(batch):
        log = run(['leanchecker', '--verbose', *batch], src, env)
        replayed = re.findall(r'^replaying (\w+)$', log, re.M)
        require(set(batch) <= set(replayed), 'Incomplete kernel replay\n' + log[-1500:])
        return log
    batches = [modules[i:i+7] for i in range(0,len(modules),7)]
    with futures.ThreadPoolExecutor(JOBS) as pool:
        for log in pool.map(replay, batches):
            print(log, end='', flush=True)
    print(f'Kernel replay passed for all {len(modules)} modules.', flush=True)
    mutate(src, env, 'machine.tm', 'Published', 'machine = (')
    mutate(src, env, 'word.txt', 'Verify', 'String.ofList (List.flatMap')
    points = inputs/'Points.lean'
    from check_models import CASES, verify_model
    if inputs.name in CASES and inputs == (ROOT.parent/'machines'/inputs.name).resolve():
        verify_model(inputs.name, inputs, dst)
    elif points.is_file():
        # Standalone case-specific module importing the newly checked Verify.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            shutil.copyfile(points, work/'Points.lean')
            opts = dict(env, LEAN_PATH=os.pathsep.join([str(work),str(olean)]))
            output = run(CHECKER + ['-o','Points.olean','Points.lean'], work, opts)
            require('sorryAx' not in output and 'declaration uses `sorry`' not in output, 'Points')
            print(output, end='')
            replayed = run(['leanchecker','--verbose','Points'], work, opts)
            require('replaying Points' in replayed, 'Incomplete Points replay')
            print(replayed, end='')
    print('Verification complete.', flush=True)


if __name__ == '__main__':
    require(__debug__, 'Run Python without optimization.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='*', type=Path, help='Bundled case name or input directory')
    parser.add_argument('--out', type=Path, default=ROOT/'build', help='Parent of fresh build directories')
    args = parser.parse_args()
    version = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip()
    require('version 4.35.0,' in version, 'Use the release in lean-toolchain.')
    for path in args.cases or sorted((ROOT.parent/'machines').iterdir()):
        inputs = path.resolve() if path.is_dir() else (ROOT.parent/'machines'/path).resolve()
        require(inputs.is_dir(), f'Missing case: {inputs}')
        verify(inputs, args.out.resolve()/inputs.name, version)
