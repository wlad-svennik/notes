"""Kernel proofs for Fusion tables using the vendored OpenTuring replay tactic."""
import argparse
import graphlib
import hashlib
import concurrent.futures as futures
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path[:0] = [str(BASE/'full'), str(BASE/'models')]
import build, controller, generate, model, transfer

spec = importlib.util.spec_from_file_location('ot', BASE.parent/'openturing-machines/generate.py')
ot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ot)
STEPS = dict(PA139=387606, Z2_138=387606, ZF142=391582, LT161=387606,
             SOLO172=386602, Z149=388600, Z2_140=393570, ZF144=391582, Rejected=434)


def template(src, name, **data):
    text = (HERE/(name+'.lean.in')).read_text()
    for k,v in data.items():
        text = text.replace('@@'+k+'@@', str(v))
    assert '@@' not in text
    (src/(name+'.lean')).write_text(text)


def prepare(dst, case):
    src, obj = dst/'source', dst/'olean'
    src.mkdir(parents=True)
    obj.mkdir()
    for dep in ('OpenTuring', 'TenMachines'):
        (obj/dep).symlink_to(dst.parent/'common'/dep, target_is_directory=True)
    path = src/'machine.tm'
    if case == 'Rejected':
        old,n,_ = controller.read_table((BASE/'rejected/Z147/reference.tm').read_bytes())
        path.write_bytes(transfer.pack(transfer.transfer(old,n)))
        q,l,r,n = 29,2164574872921,0,146
    else:
        shutil.copyfile(BASE/'machines'/case/'machine.tm',path)
        n = int(case[-3:])
        prefix = '1'*444+'00'+''.join('1'*(v+1)+'0' for v in [0,0,9,0,31,0,49])
        suffix = ''.join(map(str,controller.window(1622 if n==172 else 342)))+'001'
        q,l,r = 127,int(prefix[::-1]+suffix[:39],2),int(suffix[39:][::-1],2)
    rows = ot.read(path)
    assert len(rows)==2*n and path.read_bytes()==ot.render(rows).encode()
    template(src,'OTLiteral',N=n,PACKED=ot.pack(rows),Q=q,LEFT=l,RIGHT=r)
    template(src,'OTReplay',STEPS=STEPS[case])


def environment(obj):
    return dict(os.environ, LEAN_PATH=str(obj), LEAN_NUM_THREADS='1')


def compile_module(dst, name):
    src, obj = dst/'source', dst/'olean'
    print(dst.name,name,flush=True)
    out = build.run(build.CHECKER+['-o',str(obj/(name+'.olean')),str(src/(name+'.lean'))],
                    src,environment(obj))
    (obj/(name+'.log')).write_text(out)


def replay(dst,case):
    prepare(dst,case)
    for m in ['OTLiteral','OTReplay']:
        compile_module(dst,m)


def replace(path,before,after):
    text = path.read_text()
    assert text.count(before)==1, (path,before)
    path.write_text(text.replace(before,after))


def continuation(dst, case):
    # Reuse the Fusion generator, discarding its separate startup proof.
    src = dst/'source'
    tmp = dst/'generated'
    meta = generate.generate(BASE/'machines'/case,tmp)
    assert meta['STEPS']==STEPS[case]
    assert (tmp/'machine.tm').read_bytes()==(src/'machine.tm').read_bytes()
    for f in tmp.iterdir():
        if not f.stem.startswith('Trail') and f.stem not in {
                'Startup','Origin','Compose','BinaryTM','machine'}:
            shutil.copyfile(f,src/f.name)
    shutil.rmtree(tmp)
    shutil.copyfile(BASE/'full/POPWIP.lean',src/'POPWIP.lean')
    template(src,'OTMatch')
    template(src,'Origin',STEPS=meta['STEPS'])
    replace(src/'Classic.lean','import BinaryTM','import TenMachines.BinaryTM')
    replace(src/'Physical.lean','obtain ⟨k,x,atX⟩ := go (-10)',
            'obtain ⟨origin,hOrigin⟩ := seed\n  obtain ⟨k,x,atX⟩ := go origin')
    replace(src/'Physical.lean','[Boot.add,seed,atX]','[Boot.add,hOrigin,atX]')


def controller_proof(dst, jobs):
    src = dst/'source'
    modules = build.graph(src)
    deps = {m:[d for d in build.IMPORT.findall((src/(m+'.lean')).read_text()) if d in modules]
            for m in modules}
    top = graphlib.TopologicalSorter(deps)
    top.prepare()
    with futures.ThreadPoolExecutor(jobs) as pool:
        running, waiting = {}, []
        while top.is_active():
            for m in top.get_ready():
                if m in ['OTLiteral','OTReplay']:
                    top.done(m)
                else:
                    waiting.append(m)
            waiting.sort(key=lambda m: (m.startswith('Slice'),m))
            while waiting and len(running)<jobs:
                m = waiting.pop(0)
                running[pool.submit(compile_module,dst,m)] = m
            if running:
                done,_ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
                for f in done:
                    f.result()
                    top.done(running.pop(f))
    build.audit(dst/'olean')


def recheck(dst, modules, log, final=False):
    """Reconstruct proof terms with leanchecker and check each requested name."""
    work = dst/('model' if final else 'source')
    paths = [str(dst/'olean')]
    if final:
        paths.insert(0,str(work))
    result = build.run(['leanchecker','--verbose',*modules], work,
                       environment(os.pathsep.join(paths)))
    (dst/log).write_text(result)
    seen = set(re.findall(r'^replaying ([\w.]+)$', result, re.M))
    build.require(set(modules)<=seen, 'Incomplete kernel replay: '+str(set(modules)-seen))
    print(dst.name, 'kernel replay passed', *modules, flush=True)


def check_start(dst):
    recheck(dst, ['OTLiteral','OTReplay'], 'startup.log')


def final_source(dst):
    case = dst.name
    main = 'Converse'
    if case == 'LT161':
        main, result = '', ''
    elif case == 'SOLO172':
        main, result = 'Conclusion', (HERE/'Point.lean.in').read_text()
    else:
        if case in ('PA139','Z2_138','Z2_140'):
            flag = 'false' if case=='PA139' else 'true'
            bad = f'Arith.Inconsistent {flag}'
            good = f'∃ M : Arith.Structure, M.Laws {flag}'
        else:
            ns = {'Z149':'Zermelo','ZF142':'ZF150','ZF144':'ZF150'}[case]
            bad = ns+'.Inconsistent'
            good = f'∃ X : Type, ∃ r : X → X → Prop, {ns}.Laws r'
        result = (HERE/'Theory.lean.in').read_text().replace('@@INCONSISTENT@@',bad)
        result = result.replace('@@MODEL@@',good)
    template(dst/'model','OTFinal',N=int(case[-3:]),STEPS=STEPS[case],
             MODEL_IMPORT='import '+main if main else '', RESULT=result.rstrip())


def final_proof(dst):
    final_source(dst)
    work = dst/'model'
    env = environment(os.pathsep.join([str(work),str(dst/'olean')]))
    output = build.run(build.CHECKER+['-o','OTFinal.olean',str(work/'OTFinal.lean')],work,env)
    (work/'OTFinal.log').write_text(output)
    print(output,flush=True)
    names = ['calculus','verified']
    if dst.name=='SOLO172':
        names.append('point_algebra')
    elif dst.name!='LT161':
        names.extend(['refutation','model','runs_forever'])
    model.audit_reports(output,['FusionOT.'+n for n in names])
    recheck(dst,['OTFinal'],'final.log',final=True)


def mutation(dst):
    src = dst/'source'
    b = (src/'machine.tm').read_bytes()
    assert b[:4]==b'0 0 ' and b[4:5] in (b'0',b'1')
    (src/'changed.tm').write_bytes(b[:4]+bytes([b[4]^1])+b[5:])
    template(src,'OTMutation')
    compile_module(dst,'OTMutation')


def check_links(dst):
    if dst.name == 'Rejected':
        modules = ['OTDrift']
    else:
        modules = ['OTMatch','Origin','Physical','Correspondence','Verify','POPWIP']
    recheck(dst, modules + ['OTMutation'], 'links.log')


def report(dst):
    """Collect statement and axiom checks from this build only."""
    direct = ['exact_table','replay','live','changed']
    names = [*direct,'residual']
    objects = dst/'olean'
    modules = ['OTLiteral','OTReplay','OTMutation']
    files = ['machine.tm']
    checks = ['startup.log','links.log']
    if dst.name == 'Rejected':
        modules += ['OTDrift']
        names += ['drift','never_halts']
    else:
        modules += ['OTMatch','Origin']
        direct += ['agrees']
        names += ['agrees','equivalent']
        files.append('word.txt')
        checks += ['model/replay.log','final.log']
    output = ''.join((objects/(m+'.log')).read_text() for m in modules)
    if dst.name != 'Rejected':
        output += (dst/'model/OTFinal.log').read_text()
        model.audit_reports(output,['Wall.seed','FusionOT.verified'])
    model.audit_reports(output,['FusionOT.'+n for n in names])
    for n in direct:
        build.require(f"'FusionOT.{n}' does not depend on any axioms" in output,
                      'Expected an axiom-free proof for '+n)
    lines = [f'{dst.name}  {STEPS[dst.name]} transitions']
    for f in files:
        data = (dst/'source'/f).read_bytes()
        if dst.name != 'Rejected':
            build.require(data==(BASE/'machines'/dst.name/f).read_bytes(),'Input changed: '+f)
        lines.append(hashlib.sha256(data).hexdigest()+'  '+f)
    lines += [s for s in output.splitlines() if s.startswith(("'FusionOT.","'Wall.","FusionOT."))]
    for log in checks:
        replayed = re.findall(r'^replaying ([\w.]+)$',(dst/log).read_text(),re.M)
        build.require(replayed, 'Empty replay log '+log)
        lines.append('leanchecker  '+' '.join(sorted(replayed)))
    (dst/'result.txt').write_text('\n'.join(lines)+'\n')
    print(dst.name,'passed',flush=True)


def verify(dst, jobs):
    case = dst.name
    replay(dst,case)
    if case == 'Rejected':
        template(dst/'source','OTDrift')
        compile_module(dst,'OTDrift')
    else:
        continuation(dst,case)
        controller_proof(dst,jobs)
        model.verify_model(case,dst)
        final_proof(dst)
    mutation(dst)
    check_start(dst)
    check_links(dst)
    report(dst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True,help='New output directory')
    parser.add_argument('--jobs',type=int,default=2,help='Parallel Lean controller jobs')
    parser.add_argument('cases',nargs='*',help='Defaults to all tables and Rejected')
    args = parser.parse_args()
    cases = args.cases or list(STEPS)
    if args.jobs < 1 or len(set(cases))!=len(cases) or set(cases)-STEPS.keys():
        parser.error('Use positive jobs and unique names from '+', '.join(STEPS))
    build.require(__debug__, 'Use Python without -O')
    version = subprocess.check_output(['lean','--version'],text=True).strip()
    build.require('version 4.35.0,' in version,'Use leanprover/lean4:v4.35.0')
    root = args.out.resolve()
    root.mkdir(parents=True)
    (root/'version.txt').write_text(version+'\n')
    common = root/'common'
    subprocess.run(['sh',str(HERE/'common.sh'),str(common)],check=True)
    deps = sorted('.'.join(f.relative_to(common).with_suffix('').parts)
                  for f in common.rglob('*.olean'))
    build.require(len(deps)==9,'Missing common modules')
    log = build.run(['leanchecker','--verbose',*deps],BASE.parent/'openturing-machines',
                    environment(common))
    (root/'common-recheck.log').write_text(log)
    build.require(set(deps)==set(re.findall(r'^replaying ([\w.]+)$',log,re.M)),
                  'Incomplete OpenTuring and bridge replay')
    for case in cases:
        verify(root/case,args.jobs)


if __name__ == '__main__':
    main()
