"""Check the interpretation of a compiled numerical proof search in Lean 4.35.0."""
import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
CASES = ('PA139', 'Z2_138', 'ZF142', 'Z149', 'Z2_140', 'ZF144', 'SOLO172', 'LT161')
SEVEN = ('Z2_138', 'ZF142')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', re.M)
MACHINE = {'Symbols', 'Gate42', 'Verify', 'POPWIP'}
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", re.M)


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def endpoint(case):
    if case == 'LT161':
        return 'POPWIP', []
    if case == 'SOLO172':
        return 'Conclusion', ['PointModel.model_iff', 'MeasuredMachine.machine_iff_model',
                              'MeasuredMachine.literal_iff', 'MeasuredMachine.verified172']
    return 'Converse', ['Points.asWritten', 'Points.literal_halts',
                        'FusionModel.from_nonhalt', 'FusionModel.refutation_halts',
                        'FusionModel.runs_forever', 'FusionModel.halts_iff_refutation',
                        'FusionModel.literal_iff', 'FusionModel.popwip_iff_refutation',
                        'FusionModel.small_model_iff', 'FusionModel.verified' + case[-3:]]


def files_for(case):
    """Resolve the dependency closure for this word only."""
    require(case in CASES, f'Unknown case {case}')
    folders = [ROOT / case]
    if case in SEVEN:
        folders.append(ROOT / 'seven')
    if case != 'SOLO172':
        folders.append(ROOT / 'common')
    files, graph = {}, {}
    def visit(name):
        if name in files or name in MACHINE or name == 'Std':
            return
        file = name + '.lean'
        path = next((d/file for d in folders if (d/file).is_file()), None)
        require(path is not None, f'{case} is missing {file}')
        files[name] = path
        deps = IMPORT.findall(path.read_text())
        for module in deps:
            visit(module)
        graph[name] = [mod for mod in deps if mod in files]
    visit(endpoint(case)[0])
    return {name: files[name] for name in graphlib.TopologicalSorter(graph).static_order()}


def audit_reports(output, required):
    reports = REPORT.findall(output)
    for name, dependencies in reports:
        if dependencies:
            require(set(dependencies.split(', ')) <= ALLOWED,
                    f'Unexpected dependency of {name}: {dependencies}')
    missing = set(required) - {name for name, _ in reports}
    require(not missing, f'Missing axiom reports: {sorted(missing)}')
    return len(reports)


def verify_model(case, dst):
    """Use dst/source and dst/olean created by the machine check. Write dst/model."""
    dst = Path(dst).resolve()
    source, objects = dst/'source', dst/'olean'
    files = files_for(case)
    main, significant = endpoint(case)
    required = ['FusionSearch.literal_program', 'FusionSearch.verified',
                'FusionSequents.blank_popwip', *significant]
    for dep in MACHINE:
        require((objects/(dep+'.olean')).is_file(), f'Missing {dep}.olean in {objects}')
    for name in ('word.txt', 'machine.tm'):
        raw = (source/name).read_bytes()
        print(hashlib.sha256(raw).hexdigest(), name, flush=True)
        if name == 'machine.tm':
            require(len(raw.splitlines()) == 2*int(case[-3:]), 'Wrong state count for '+case)
    work = dst/'model'
    work.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(work), str(objects))),
               LEAN_NUM_THREADS='1')
    def run(cmd):
        p = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        require(p.returncode == 0, f'{cmd} failed\n{p.stdout[-5000:]}')
        require('sorryAx' not in p.stdout and 'declaration uses `sorry`' not in p.stdout,
                f'Incomplete proof in {cmd}')
        return p.stdout
    version = run(['lean', '--version']).strip()
    require('version 4.35.0,' in version, 'Use leanprover/lean4:v4.35.0')
    print(f'{case} interpretation and endpoint audit with {version}', flush=True)
    for name, path in files.items():
        require(not (objects/(name+'.olean')).exists(), 'Module name collision: '+name)
        shutil.copyfile(path, work/path.name)
    audit = work/'ModelAudit.lean'
    audit.write_text('import POPWIP\n' + (f'import {main}\n' if main != 'POPWIP' else '') +
                     ''.join(f'#check {n}\n#print axioms {n}\n' for n in required))
    modules = [*files, 'ModelAudit']
    count = 0
    with (dst/'model.sha256').open('w') as manifest:
        for i, name in enumerate(modules, 1):
            path = work/(name+'.lean')
            print(hashlib.sha256(path.read_bytes()).hexdigest(), ' model/'+path.name,
                  file=manifest)
            print(f'{case} model {i}/{len(modules)} {name}', flush=True)
            out = run(['lean', '-j1', '-DElab.async=false', '-Dpp.fullNames=true', '-o', name+'.olean', str(path)])
            (work/(name+'.log')).write_text(out)
            print(out, end='', flush=True)
            count += audit_reports(out, required if name == 'ModelAudit' else ())
    print(f'{case} passed {count} axiom reports, including {len(required)} required endpoints.',
          flush=True)
    replay = run(['leanchecker', '--verbose', *modules])
    (work/'replay.log').write_text(replay)
    require(set(modules) <= set(re.findall(r'^replaying (\w+)$', replay, re.M)),
            'Incomplete model replay\n' + replay[-1800:])
    print(replay, end='', flush=True)
    print(f'{case} kernel replay passed for all {len(modules)} model and audit modules.',
          flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=CASES)
    parser.add_argument('dst', type=Path, help='Machine build containing source and olean')
    args = parser.parse_args()
    verify_model(args.case, args.dst)
