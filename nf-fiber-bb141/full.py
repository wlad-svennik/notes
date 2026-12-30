"""Optional first-order replay using the pinned NF+CS support distribution."""
from pathlib import Path
import argparse
import hashlib
import shutil
import subprocess
import sys
import zipfile

from prepare import BASE, ROOT, prepare
from lean_cache import replay


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def materialize(out):
    archive = BASE / 'NF_CS_Full_Lean.zip'
    if digest(archive) != '1068bc5a40e3e2a7db8270a686db68b305edb10cf74fd33eb441872ed700fb93':
        raise SystemExit('Unexpected support archive')
    out.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        z.extractall(out)
    base = out / 'NF_CS_Full_Lean'
    src = base / 'lean'
    manifest = base / 'SHA256SUMS'
    paths = set()
    for line in manifest.read_text().splitlines():
        h,name = line.split('  ',1)
        if digest(base/name) != h:
            raise SystemExit('Digest mismatch for '+name)
        paths.add(name)
    for p in (BASE/'tower').glob('*.lean'):
        shutil.copyfile(p,src/p.name)
    prepare(src)
    subprocess.run(['sha256sum','-c','OpenTuring.sha256'],cwd=ROOT,check=True)
    shutil.copytree(ROOT/'OpenTuring',src/'OpenTuring')
    # Keep the published first-order construction. Only update the machine imports,
    # its namespace and literal size. No changes to formulae or model operations.
    for module in ('NFCSLower143','EndToEnd','Verified142'):
        old = (BASE/'proof'/(module+'.lean')).read_text()
        revised = old.replace('import Numerical\n','import Numerical141\n')
        revised = revised.replace('import Early142\n','import Early141\n')
        revised = revised.replace('CountingMachine.', 'CountingMachine141.')
        revised = revised.replace('states = 142','states = 141').replace('file142','file141')
        name = 'Verified141' if module == 'Verified142' else module
        (src/(name+'.lean')).write_text(revised)
    paths.update(p.relative_to(base).as_posix() for p in src.rglob('*') if p.is_file())
    manifest.write_text(''.join(digest(base/p)+'  '+p+'\n' for p in sorted(paths)))
    return base


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=ROOT/'full-build')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--prepared',action='store_true',help='rebuild with dependencies already on LEAN_PATH')
    parser.add_argument('--clean',action='store_true',help='ignore local module cache and run source replay')
    parser.add_argument('--unpack-only',action='store_true')
    opt=parser.parse_args()
    base=materialize(opt.out.resolve())
    if opt.unpack_only:
        print(base)
        sys.exit(0)
    run=[sys.executable,str(base/'replay.py'),'FirstOrder141','--jobs',str(opt.jobs)]
    if opt.prepared:
        subprocess.run(run,cwd=base,check=True)
    elif not opt.clean:
        replay(base,'FirstOrder141',opt.jobs)
    else:
        lake=base/'deps/nf-interp/standalone'
        targets=(base/'mathlib-targets.txt').read_text().splitlines()
        subprocess.run(['lake','exe','cache','get',*targets],cwd=lake,check=True)
        subprocess.run(['lake','env',*run],cwd=lake,check=True)
