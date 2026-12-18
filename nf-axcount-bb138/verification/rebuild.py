#!/usr/bin/env python3
"""Check the supplemental theorems against a source build and re-export them.
Pass the NF_CS_Full_Lean folder created by reproduce.py --target EndToEnd.
"""
import argparse, os, subprocess, sys
from pathlib import Path
from check_certificate import HERE, ROOTS, digest, increase_stack, audit
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('base',type=Path)
p.add_argument('out',type=Path,help='fresh work directory')
p.add_argument('--prepared',action='store_true',help='use Mathlib on LEAN_PATH')
args=p.parse_args()
base=args.base.resolve()
out=args.out.resolve()
build=base/'build'
source=base/'lean'
if not (build/'EndToEnd.olean').is_file():
    raise SystemExit('Compile EndToEnd first.')
if not args.prepared:
    subprocess.run(['lake','env',sys.executable,'-B',str(Path(__file__).resolve()),
                    str(base),str(out),'--prepared'],cwd=base/'deps/nf-interp/standalone',check=True)
    sys.exit(0)
increase_stack()
out.mkdir(parents=True,exist_ok=False)
for file in (HERE.parent/'proof').iterdir():
    if file.suffix in ('.lean','.tm') and file.read_bytes()!=(source/file.name).read_bytes():
        raise SystemExit('Source mismatch '+file.name)
lit=subprocess.check_output([sys.executable,'-B',str(HERE/'make_literal.py'),str(source/'machine.tm')])
if lit!=(HERE/'Literal138.lean').read_bytes():raise SystemExit('Literal mismatch.')
paths=[str(out),str(build)]+[str(Path(path).resolve()) for path in os.environ.get('LEAN_PATH','').split(os.pathsep) if path]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths),LEAN_NUM_THREADS='1')
def run(*cmd,**kw):
    print(*cmd,flush=True)
    subprocess.run(cmd,cwd=HERE,env=env,check=True,**kw)
run('lean','--version')
for m in ('Literal138','File138','Audit138'):
    run('lean','-j1','-DElab.async=false','-o',str(out/(m+'.olean')),str(HERE/(m+'.lean')))
    run('leanchecker','-v',m)
proof=out/'certificate.ndjson'
with proof.open('wb') as f: run('leanexport','Audit138','--',*ROOTS,stdout=f)
print('Export bytes',proof.stat().st_size,flush=True)
print('Export SHA-256',digest(proof),flush=True)
print(audit(proof,ROOTS),flush=True)
print('Supplemental Lean proofs and export passed.',flush=True)
