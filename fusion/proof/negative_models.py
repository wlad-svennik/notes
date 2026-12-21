"""Mutation tests for each direction of the model proofs after a clean build."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
# Module, old text, replacement, declaration in which an error must occur.
MUTATIONS = {
    'PA140': [
        ('Storage', 'rd e d = p', 'rd e d = q', 'labels'),
        ('Dictionary', '(x,f x)', '(x,f d)', 'returns'),
    ],
    'Z2_141': [
        ('Storage', '= f (rd d y)', '= f y', 'twice'),
        ('Orbit', 'path (h.choose+1)', 'path h.choose', 'atOrbit'),
    ],
    'ZF145': [
        ('Storage', 'Slice.Stores s.read s.Map', 'Slice.Stores (fun x y => s.read y x) s.Map',
         'uniform'),
        ('Tables', 'graph (active g)', 'graph (active f)', 'cell'),
    ],
}


def check(parent, case, mutation):
    dst = parent.resolve()/case
    src = dst/'transfer'
    module, before, after, theorem = mutation
    file = module+'.lean'
    code = (src/file).read_text()
    if code != (ROOT/'model'/case/file).read_text():
        raise SystemExit(f'{case} needs a fresh build')
    if code.count(before) != 1 or before.count('\n') != after.count('\n'):
        raise SystemExit(f'Unexpected mutation site for {case}/{file}')
    lines = code.splitlines()
    start = next(i for i, s in enumerate(lines, 1) if re.match(rf'^theorem {theorem}\b', s))
    stop = next((i for i, s in enumerate(lines, 1) if i > start and s and not s[0].isspace()),
                len(lines)+1)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(src),str(dst/'olean')]),
               LEAN_NUM_THREADS='1')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/file
        for source, expected in [(code,0),(code.replace(before, after),1)]:
            path.write_text(source)
            p = subprocess.run(['lean','-j1','-DElab.async=false',file],cwd=tmp,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
            errors = re.findall(rf'^{re.escape(file)}:(\d+):\d+: error', p.stdout, re.M)
            rejected_here = any(start <= int(i) < stop for i in errors)
            if p.returncode != expected or (expected and not rejected_here):
                raise SystemExit(f'Unexpected result for {case}/{file}\n{p.stdout[:1500]}')
        print(f'{case}/{file} accepted original and rejected {before!r} -> {after!r} at {theorem}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=ROOT/'build')
    parser.add_argument('cases',nargs='*')
    args = parser.parse_args()
    for case in args.cases or MUTATIONS:
        for mutation in MUTATIONS[case]:
            check(args.out,case,mutation)
