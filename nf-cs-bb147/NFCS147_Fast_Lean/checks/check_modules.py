"""Replay each compiled module of the standard-library Transfer target."""
import os,subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path(sys.argv[1]).resolve()
env=dict(os.environ, LEAN_PATH=str(root/'build'), LEAN_NUM_THREADS='1')
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
names=Path(__file__).with_name('Transfer.txt').read_text().splitlines()
def replay(mod):
 proc=subprocess.run(['leanchecker',mod],cwd=root/'lean',env=env,capture_output=True,text=True)
 if proc.returncode:raise RuntimeError(mod+' failed\n'+proc.stdout+proc.stderr)
 return 'leanchecker '+mod+' passed'
with ThreadPoolExecutor(int(sys.argv[2]) if len(sys.argv)>2 else 2) as pool:
 for line in pool.map(replay,names):
  print(line,flush=True)
print(f'All {len(names)} modules passed.')
