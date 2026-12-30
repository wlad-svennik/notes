"""Clean source build. Run from the bundle using Python 3.11+ and Lean 4.35.0."""
from pathlib import Path
import argparse, os, sys, subprocess, hashlib, zipfile, shutil
root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--jobs', type=int, default=1)
p.add_argument('--target', choices=['Numerical','Early142','EndToEnd','NFCSLower143','Verified142','FiniteMahlo142'],default='Verified142')
p.add_argument('--prepared',action='store_true',help='use the Mathlib environment already on LEAN_PATH')
p.add_argument('--unpack-only',action='store_true',help='verify the manifests and materialise the exact Lean sources, then stop')
p.add_argument('--out',type=Path,default=root/'build')
args = p.parse_args()
if args.jobs < 1: p.error('jobs must be positive')
digests={}
for line in (root/'SHA256SUMS').read_text().splitlines():
    h, name = line.split('  ',1)
    digests[name]=h
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h: sys.exit('Digest mismatch for '+name)
if (root/'machine.tm').read_bytes()!=(root/'proof/machine.tm').read_bytes():sys.exit('Machine mismatch')
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
with zipfile.ZipFile(root/'NF_CS_Full_Lean.zip') as z: z.extractall(out)
base = out/'NF_CS_Full_Lean'
# Verify the original support distribution before applying the injection variant.
manifest = base/'SHA256SUMS'
inner={}
for line in manifest.read_text().splitlines():
    h,name=line.split('  ',1)
    if hashlib.sha256((base/name).read_bytes()).hexdigest()!=h:
        sys.exit('Support archive digest mismatch for '+name)
    inner[name]=h
overrides={'HostTerm','HostCantor','TowerCantor','TowerCantorSound',
           'CantorClauses','TermAlgK','CutTermK','CutFmlK'}
if {f.stem for f in (root/'tower').glob('*.lean')}!=overrides:
    sys.exit('Unexpected set of replacement modules')
for module in sorted(overrides):
    name=module+'.lean'
    if 'lean/'+name not in inner:sys.exit('Missing original module '+name)
    shutil.copyfile(root/'tower'/name,base/'lean'/name)
    inner['lean/'+name]=digests['tower/'+name]
for f in (root/'proof').iterdir():
    if f.suffix not in ['.lean','.tm']:continue
    target = base/'lean'/f.name
    if target.exists() and f.read_bytes()!=target.read_bytes():sys.exit('Conflicting path '+f.name)
    shutil.copyfile(f,target)
    inner['lean/'+f.name]=digests['proof/'+f.name]
manifest.write_text(''.join(h+'  '+name+'\n' for name,h in sorted(inner.items())))
if args.unpack_only:
    print(base)
    sys.exit(0)
cmd=[sys.executable,str(base/'replay.py'),args.target,'--jobs',str(args.jobs)]
if args.prepared or args.target in ('Numerical','Early142'):
    env=os.environ.copy()
    if args.target in ('Numerical','Early142'):env.pop('LEAN_PATH',None)
    subprocess.run(cmd,cwd=base,env=env,check=True)
else:
    lake=base/'deps/nf-interp/standalone'
    subprocess.run(['lake','exe','cache','get',*(base/'mathlib-targets.txt').read_text().splitlines()],cwd=lake,check=True)
    subprocess.run(['lake','env',*cmd],cwd=lake,check=True)

# This comparison needs only the binary and numerical modules.
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(base/'build'),os.environ.get('LEAN_PATH','')]))
if args.target=='Numerical':
    # The short dependency closure omits the independent serializer.
    src=base/'lean'
    subprocess.run(['lean','-j1','-DElab.async=false','-o',str(base/'build/Serialize.olean'),str(src/'Serialize.lean')],env=env,cwd=src,check=True)
    subprocess.run(['leanchecker','Serialize'],env=env,cwd=src,check=True)
subprocess.run(['lean','-j1','-DElab.async=false',str(root/'CheckWord.lean')],env=env,cwd=root,check=True)

if args.target in ('Verified142','FiniteMahlo142'):
    checks=['Numerical','Serialize','Epoch142','Late133','FiberModel','PackReader','PackedGraph',
            'FromSurjection','NFCSLower143','InjectionTower146','Verified142']
    if args.target=='FiniteMahlo142':
        checks += ['FiniteLevels146','NFUIAConsistent']
    for m in checks:
        if m==args.target: continue
        if args.prepared:
            command=['leanchecker',m]
            subprocess.run(command,cwd=base/'lean',env=env,check=True)
        else:
            command=['lake','env',sys.executable,'-c',
                'import sys,os,subprocess; os.environ["LEAN_PATH"]=sys.argv[1]+os.pathsep+os.environ["LEAN_PATH"]; subprocess.run(["leanchecker",sys.argv[2]],check=True)',
                str(base/'build'),m]
            subprocess.run(command,cwd=lake,check=True)
