"""Persistent cache for the NF Lean builds. Use only trusted build products.

Integrity checks detect damage and mismatches. They do not authenticate the
author of an archive. Use --clean for an independent source replay.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

DEFAULT = Path(os.getenv('XDG_CACHE_HOME') or Path.home()/'.cache')/'nf-lean'
CACHE = Path(os.getenv('NF_LEAN_CACHE') or DEFAULT).expanduser().resolve()/'v1'
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', re.M)
INCLUDE = re.compile(r'\binclude_str\s+"([^"]+)"')
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
FLAGS = ['-j1', '-DElab.async=false']


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def signature(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()


def version():
    v = subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.35.0,' not in v:
        raise SystemExit('Expected Lean 4.35.0, found '+v)
    return v


def pins(base):
    files = [base/'mathlib-targets.txt']
    for sub in ['foundation-wrapper', 'nf-interp/standalone']:
        files.extend(base/'deps'/sub/name for name in
                     ('lake-manifest.json','lakefile.toml','lean-toolchain'))
    return signature([version(), *map(sha, files)])


def publish(temp, dest):
    try:
        temp.rename(dest)
    except OSError:
        if not dest.is_dir():  # Another build may have published it first.
            raise


def packages(base):
    """Save pinned external imports once. Subsequent builds work offline."""
    key = pins(base)
    dest = CACHE/'packages'/key
    if not dest.exists():
        lake = base/'deps/nf-interp/standalone'
        targets = (base/'mathlib-targets.txt').read_text().splitlines()
        subprocess.run(['lake','exe','cache','get',*targets],cwd=lake,check=True)
        paths = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],
                                        cwd=lake,text=True).strip().split(os.pathsep)
        save_packages(dest, lake, paths)
    info = json.loads((dest/'manifest.json').read_text())
    actual = {p.relative_to(dest).as_posix():sha(p) for p in dest.rglob('*')
              if p.is_file() and p != dest/'manifest.json'}
    if info['key'] != key or actual != info['files']:
        raise RuntimeError(f'Damaged package cache at {dest}. Restore it or use --clean.')
    print(f"Verified {len(actual)} cached dependency files",flush=True)
    return [dest/n for n in info['paths']], signature(info)


def save_packages(dest, lake, paths):
    dest.parent.mkdir(parents=True,exist_ok=True)
    root = (lake/'.lake/packages').resolve()
    with TemporaryDirectory(dir=dest.parent) as d:
        temp = Path(d)
        names = []
        for entry in paths:
            folder = (lake/entry).resolve()
            if not folder.is_relative_to(root) or not folder.is_dir():
                continue
            name = folder.relative_to(root).parts[0]
            names.append(name)
            for f in folder.rglob('*'):
                if f.is_file() and f.name.endswith(SUFFIXES):
                    out = temp/name/f.relative_to(folder)
                    out.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(f,out)
            for f in (root/name).glob('LICENSE*'):
                if f.is_file():
                    (temp/'licenses'/name).mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(f,temp/'licenses'/name/f.name)
        if 'mathlib' not in names:
            raise RuntimeError('Missing pinned mathlib build')
        files = {p.relative_to(temp).as_posix():sha(p) for p in temp.rglob('*') if p.is_file()}
        (temp/'manifest.json').write_text(json.dumps(
            dict(key=dest.name,paths=names,files=files),sort_keys=True))
        publish(temp,dest)


def artifact_files(obj):
    return {s:obj.with_suffix(s) for s in (*SUFFIXES,'.log')}


def store(obj, dest):
    dest.parent.mkdir(exist_ok=True,parents=True)
    with TemporaryDirectory(dir=dest.parent) as d:
        temp = Path(d)
        files = {}
        for suffix,path in artifact_files(obj).items():
            if path.is_file():
                shutil.copyfile(path,temp/('module'+suffix))
                files[suffix] = sha(temp/('module'+suffix))
        if '.olean' not in files or '.log' not in files:
            raise RuntimeError(f'Incomplete object {obj}')
        (temp/'manifest.json').write_text(json.dumps(dict(key=dest.name,files=files)))
        publish(temp,dest)


def restore(dest, obj):
    if not dest.exists():
        return False
    manifest = json.loads((dest/'manifest.json').read_text())
    files = manifest['files']
    outputs = artifact_files(obj)
    if (manifest['key'] != dest.name or not {'.olean','.log'} <= files.keys()
            or not files.keys() <= outputs.keys()):
        raise RuntimeError(f'Invalid entry at {dest}')
    for s,h in files.items():
        path = dest/('module'+s)
        if sha(path) != h:
            raise RuntimeError(f'Damaged cache at {dest}. Restore it or use --clean.')
        shutil.copyfile(path,outputs[s])
    return True


def plan(src, target, options, package_key):
    compiler = version()
    sources = {'.'.join(p.relative_to(src).with_suffix('').parts):p for p in src.rglob('*.lean')}
    deps, objects = {}, {}
    def visit(name):
        if name in objects:
            return
        source = sources[name]
        text = source.read_text()
        imports = IMPORT.findall(text)
        local = [m for m in imports if m in sources]
        ext = [m for m in imports if m not in sources and m.split('.')[0] not in
               ('Init','Lean','Std')]
        if ext and not package_key:
            raise RuntimeError(f'No pinned external dependencies for {name}: {ext}')
        for m in local:
            visit(m)
        includes = [(f,sha(source.parent/f)) for f in INCLUDE.findall(text)]
        if len(includes) != len(re.findall(r'\binclude_str\b',text)):
            raise RuntimeError(f'Unsupported include_str syntax in {name}')
        key = signature([compiler,FLAGS,name,options.get(name,[]),sha(source),includes,
                         package_key if ext else None,[objects[m].name for m in local]])
        deps[name] = local
        objects[name] = CACHE/'modules'/name/key
    visit(target)
    return sources, deps, objects


def cached_build(src, out, target, jobs, options=None, libs=(), package_key=None):
    """Populate an empty output tree. The caller runs leanchecker on the endpoint."""
    if jobs < 1:
        raise ValueError('jobs must be positive')
    src, out = src.resolve(), out.resolve()
    options = options or {}
    sources, deps, objects = plan(src,target,options,package_key)
    env = dict(os.environ,LEAN_NUM_THREADS='1',
               LEAN_PATH=os.pathsep.join(map(str,[out,*libs])))
    def one(name):
        source = sources[name]
        obj = (out/source.relative_to(src)).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        if restore(objects[name],obj):
            return True
        print('Compiling',name,flush=True)
        log = obj.with_suffix('.log')
        with log.open('w') as f:
            r = subprocess.run(['lean',*FLAGS,*options.get(name,[]),'-o',obj,source],
                               env=env,cwd=src,stdout=f,stderr=subprocess.STDOUT)
        text = log.read_text()
        if r.returncode or 'declaration uses `sorry`' in text or 'sorryAx' in text:
            raise RuntimeError(name+' failed\n'+text[-5000:])
        store(obj,objects[name])
        return False
    graph = TopologicalSorter(deps)
    graph.prepare()
    used = 0
    with ThreadPoolExecutor(jobs) as pool:
        running = {}
        while graph.is_active():
            for name in graph.get_ready():
                running[pool.submit(one,name)] = name
            done,_ = wait(running,return_when=FIRST_COMPLETED)
            for task in done:
                used += int(task.result())
                graph.done(running.pop(task))
    print(f'{target}: {used}/{len(deps)} modules restored, {len(deps)-used} compiled.',flush=True)
    return env


def replay(base, target, jobs):
    """Also accepts an unpacked sibling NF or NF+AxCount support tree."""
    if not re.fullmatch(r'\w+(?:\.\w+)*',target):
        raise ValueError('Expected a Lean module name')
    base = base.resolve()
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=base,check=True)
    libs,key = ([],None) if target == 'Numerical' else packages(base)
    options = json.loads((base/'module-options.json').read_text())
    src, out = base/'lean', base/'build'
    out.mkdir(exist_ok=False)
    env = cached_build(src,out,target,jobs,options,libs,key)
    checks = ('Check141','Verified141',target) if target == 'FirstOrder141' else (target,)
    for name in checks:
        print('Kernel replay',name,flush=True)
        subprocess.run(['leanchecker',name],env=env,cwd=src,check=True)
        print((out/Path(*name.split('.'))).with_suffix('.log').read_text(),flush=True)
    print('Kernel replay passed for',target)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base',type=Path,help='freshly unpacked NF_CS_Full_Lean directory')
    parser.add_argument('target',help='top-level module for the selected release')
    parser.add_argument('--jobs',type=int,default=2)
    args = parser.parse_args()
    replay(args.base,args.target,args.jobs)
