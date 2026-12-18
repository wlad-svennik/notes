"""Check the three extra FunctionNF lemmas against the clean EndToEnd build."""
import os, sys, subprocess
from pathlib import Path
base=Path(sys.argv[1]).resolve()
src=base/'lean'
build=base/'build'
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(build),os.environ['LEAN_PATH']]))
for name in ['StrongFiber','FiberCover','Interpretation']:
    print('Checking',name,flush=True)
    cmd=['lean','-j1','-DElab.async=false','-o',str(build/(name+'.olean')),str(src/(name+'.lean'))]
    r=subprocess.run(cmd,env=env,cwd=src,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout,flush=True,end='')
    if r.returncode or 'sorryAx' in r.stdout or 'declaration uses `sorry`' in r.stdout:sys.exit(1)
    subprocess.run(['leanchecker',name],env=env,cwd=src,check=True)
print('Supplement and leanchecker passed.')
