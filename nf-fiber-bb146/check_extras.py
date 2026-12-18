"""Check the table reduction, the one-sided principles and the changed modules."""
import argparse, hashlib, os, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('out', type=Path, help='output directory of the full FiniteMahlo146 build')
p.add_argument('--prepared', action='store_true', help='use the existing Mathlib environment')
args = p.parse_args()
base = args.out.resolve()/'NF_CS_Full_Lean'
build = base/'build'
if not args.prepared:
    subprocess.run(['lake','env',sys.executable,str(Path(__file__).resolve()),str(args.out.resolve()),
                    '--prepared'],cwd=base/'deps/nf-interp/standalone',check=True)
    sys.exit(0)

for line in (root/'SHA256SUMS').read_text().splitlines():
    h,name = line.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:
        sys.exit('Digest mismatch for '+name)
    if name.startswith(('tower/','proof/')) and (base/'lean'/Path(name).name).read_bytes()!=(root/name).read_bytes():
        sys.exit('This build used a different version of '+name)

env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(build)+os.pathsep+os.environ['LEAN_PATH'])
modules = ('HostTerm CantorClauses TermAlgK CutTermK CutFmlK HostCantor TowerCantor TowerCantorSound '
           'InjectionRule146 IndexLift IndexSpace GridTail DecodeShift ShiftSelector AllCovered NFCSLower146 '
           'InjectionTower146 Preimage146 Verified146 FiniteLevels146 FiniteMahlo146').split()
for name in modules:
    if not (build/(name+'.olean')).is_file(): sys.exit('Missing module '+name)
for name in ['OneSided146','Reduction146']:
    r = subprocess.run(['lean','-j1','-DElab.async=false','-o',str(build/(name+'.olean')),
                        str(root/(name+'.lean'))], cwd=root,env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(r.stdout,flush=True,end='')
    if r.returncode or 'sorryAx' in r.stdout or 'declaration uses `sorry`' in r.stdout: sys.exit(1)
    modules.append(name)
for name in modules:
    subprocess.run(['leanchecker','--verbose',name],cwd=base/'lean',env=env,check=True)
print('Leanchecker passed for all',len(modules),'new and amended modules.')
