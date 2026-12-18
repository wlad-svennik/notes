"""Clean source build. Run from the bundle using Python 3.11+ and Lean 4.35.0."""
from pathlib import Path
import argparse, os, sys, subprocess, hashlib, zipfile, shutil
root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--jobs', type=int, default=2)
p.add_argument('--target', choices=['Numerical','EndToEnd'],default='EndToEnd')
p.add_argument('--prepared',action='store_true',help='use the Mathlib environment already on LEAN_PATH')
p.add_argument('--out',type=Path,default=root/'build')
args = p.parse_args()
if args.jobs < 1: p.error('jobs must be positive')
for line in (root/'SHA256SUMS').read_text().splitlines():
    h, name = line.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h: sys.exit('Digest mismatch for '+name)
if (root/'machine.tm').read_bytes()!=(root/'proof/machine.tm').read_bytes():sys.exit('Machine mismatch')
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
with zipfile.ZipFile(root/'NF_CS_Full_Lean.zip') as z: z.extractall(out)
base = out/'NF_CS_Full_Lean'
for f in (root/'proof').iterdir():
    if f.suffix not in ['.lean','.tm']:continue
    target = base/'lean'/f.name
    if target.exists() and f.read_bytes()!=target.read_bytes():sys.exit('Conflicting path '+f.name)
    shutil.copyfile(f,target)
cmd=[sys.executable,str(base/'replay.py'),args.target,'--jobs',str(args.jobs)]
if args.prepared or args.target=='Numerical':
    env=os.environ.copy()
    if args.target=='Numerical':env.pop('LEAN_PATH',None)
    subprocess.run(cmd,cwd=base,env=env,check=True)
else:
    lake=base/'deps/nf-interp/standalone'
    subprocess.run(['lake','exe','cache','get',*(base/'mathlib-targets.txt').read_text().splitlines()],cwd=lake,check=True)
    subprocess.run(['lake','env',*cmd],cwd=lake,check=True)

# This comparison needs only the binary and numerical modules.
env=dict(os.environ,LEAN_PATH=str(base/'build'))
if args.target=='Numerical':
    # The short dependency closure omits the independent serializer.
    src=base/'lean'
    subprocess.run(['lean','-j1','-DElab.async=false','-o',str(base/'build/Serialize.olean'),str(src/'Serialize.lean')],env=env,cwd=src,check=True)
    subprocess.run(['leanchecker','Serialize'],env=env,cwd=src,check=True)
subprocess.run(['lean','-j1','-DElab.async=false',str(root/'CheckWord.lean')],env=env,cwd=root,check=True)
if args.target=='EndToEnd':
    cmd=[sys.executable,str(root/'supplement.py'),str(base)]
    if args.prepared:subprocess.run(cmd,check=True)
    else:subprocess.run(['lake','env',*cmd],cwd=lake,check=True)
