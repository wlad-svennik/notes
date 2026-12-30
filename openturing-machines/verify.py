"""Check pinned blobs, changed rows, controller checks and generated Lean input."""
import csv, hashlib, shutil, subprocess, sys, tempfile
from pathlib import Path
from generate import BASE, CHECKPOINTS, read
sys.path.insert(0,str(BASE/'Scanner'))
import walk

if not __debug__:
    raise SystemExit('Please enable Python assertions.')

def pinned():
    found=set()
    for name, ident, url in csv.reader((BASE/'SOURCES.tsv').read_text().splitlines(), delimiter='\t'):
        b=(BASE/'data'/name).read_bytes()
        assert name not in found and url.startswith('https://github.com/')
        found.add(name)
        assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==ident
        a,c=read(BASE/'data'/name),read(BASE/'revised'/name)
        assert len(a)==len(c)
        assert [(i,x,y) for i,(x,y) in enumerate(zip(a,c)) if x!=y]==[(11,(1,'L',5),(1,'L',2))]
    assert found=={n+'.tm' for n in CHECKPOINTS}
    print('Ten original Git blob IDs and all ten one-row changes match.',flush=True)

def regenerate():
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        files=list(BASE.glob('*.py'))+list((BASE/'data').glob('*.tm'))+list((BASE/'Scanner').glob('*.py'))+list((BASE/'Scanner').glob('*.txt'))
        for src in files:
            dest=root/src.relative_to(BASE)
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(src,dest)
        for script in ['generate.py','makeproofs.py','legacy.py','index.py','Scanner/certify.py']:
            subprocess.run([sys.executable,'-B',script],cwd=root,check=True)
        checked=0
        for p in root.rglob('*'):
            if p.is_file() and (p.suffix in ('.lean','.csv') or p.parent==root/'revised'):
                rel=p.relative_to(root)
                assert p.read_bytes()==(BASE/rel).read_bytes(),rel
                checked+=1
        assert checked==57,checked
        print('Regenerated all 57 generated files including 20 simulated runs.',flush=True)

def controllers():
    for name in list(CHECKPOINTS)[:3]:
        def table(d):
            return walk.read_table((BASE/d/(name+'.tm')).read_bytes())[:2]
        t,n=table('data')
        u,k=table('revised')
        assert n==k
        graph=walk.compile_rows((BASE/'Scanner'/(name+'.txt')).read_text().split())
        mask=walk.masks(graph)
        ds,stats=walk.closure(t,n,graph,mask)
        assert walk.closure(u,n,graph,mask)==(ds,stats)
        assert walk.data_cases(u,n)==dict(ordinary=768,install=600,invalid_borrow=1)
        print(name,stats['phases'],'controller routes, 1369 arithmetic tests passed.',flush=True)
if __name__=='__main__':
    pinned()
    regenerate()
    controllers()
    subprocess.run([sys.executable,'-B',str(BASE/'Scanner'/'verify_windows.py')],check=True)
