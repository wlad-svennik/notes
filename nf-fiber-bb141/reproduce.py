"""Regenerate and check the 141-state NF+CS machine. Run from a clean checkout."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from prepare import ROOT, prepare
from build import build


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=3)
    p.add_argument('--out', type=Path, default=ROOT/'build')
    args = p.parse_args()
    if args.jobs < 1:
        p.error('positive job count required')
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    subprocess.run(['lean','--version'],check=True)
    subprocess.run(['sha256sum','-c','OpenTuring.sha256'],cwd=ROOT,check=True)
    prepare(out)
    shutil.copytree(ROOT/'OpenTuring',out/'OpenTuring')
    os.chdir(out)
    os.environ.pop('LEAN_PATH',None)
    build(['Check141'],args.jobs)
    print('Compiled',len(list(out.rglob('*.olean'))),'modules',flush=True)
    for m in ('Classic','RankTransfer','RankBridge','Enter141','Closed',
              'Numerical141','Early141','Exact141','Replay141','Position141',
              'Bridge141','Head141','Check141'):
        print('Kernel replay',m,flush=True)
        subprocess.run(['leanchecker',m],check=True)
    for m in ('Numerical141','Early141','Check141'):
        print(Path(m+'.log').read_text(),flush=True)
    print('Lean and OpenTuring machine checks passed.',flush=True)


if __name__=='__main__':
    main()
