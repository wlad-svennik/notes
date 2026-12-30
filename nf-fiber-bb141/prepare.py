"""Reconstruct the candidate and generate the Lean hardware certificates."""
from collections import deque
from pathlib import Path
import hashlib
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / 'nf-fiber-bb142'
OLD = BASE / 'proof'
TABLE = ROOT / 'machine.tm'


def machine():
    # Use only the attested files from the earlier release. Its startup
    # certificates are deliberately replaced by the new blank-tape run.
    manifest = (BASE / 'SHA256SUMS').read_bytes()
    if hashlib.sha256(manifest).hexdigest() != '11f1e94b1b016029ebae9de769e3d4026e477043bc5fd48dd88fd4fe724a06c3':
        raise ValueError('Unexpected 142-state source manifest')
    expected = {name: digest for digest, name in
                (line.split('  ', 1) for line in manifest.decode().splitlines())}
    for name, digest in expected.items():
        if name.startswith(('proof/', 'tower/')) and not name.startswith('proof/Trail'):
            if hashlib.sha256((BASE / name).read_bytes()).hexdigest() != digest:
                raise ValueError('Source mismatch for ' + name)
    source = (BASE / 'machine.tm').read_bytes()
    assert hashlib.sha256(source).hexdigest() == '7769807d05aa9a287212a9b75adcd5185a66535e0dd55b98cbbd44c857a32c70'
    # Keys are twice the original state plus the read bit.
    # A value encodes 4 * destination + 2 * move_right + write_bit.
    changes = {0:137, 86:411, 87:5, 89:173, 92:177, 145:415, 153:80,
               205:46, 241:291, 243:502, 247:300, 250:155, 251:271, 257:493}
    labels = {q:q for q in range(143) if q != 124}
    labels.update({125:0, 0:125, 141:124, 142:141})
    table = [None]*282
    for i, line in enumerate(source.decode().splitlines()):
        q,b,w,d,y = line.split()
        assert i == 2*int(q) + int(b)
        if int(q)==124:
            continue
        u = changes.get(i, 4*int(y)+2*(d=='R')+int(w))
        table[2*labels[int(q)]+int(b)] = 4*labels[u//4] + u%4
    content = ''.join(f"{i//2} {i%2} {u%2} {'R' if u&2 else 'L'} {u//4}\n"
                      for i,u in enumerate(table))
    assert TABLE.read_bytes()==content.encode()
    assert [i for i,u in enumerate(table) if u//4==141]==[88]
    live, queue = set(), [0]
    while queue:
        q = queue.pop()
        if q not in live:
            live.add(q)
            queue.extend(u//4 for u in table[2*q:2*q+2])
    assert live==set(range(142)),set(range(142))-live
    return table


def graph():
    original = (OLD/'Image.lean').read_text()
    pages = list(map(int,re.findall(r'\d{24,}',original.split('def read')[0])))
    assert len(pages)==65
    # Each node stores the operation, yes/no destinations and address.
    nodes=[]
    for i in range(2051):
        raw=pages[i//32]>>(92*(i%32))
        address=int(f'{(~(raw>>12))%2**39:039b}'[::-1],2)
        nodes.append([raw&15,(raw>>68)%4096,(raw>>80)%4096,address])
    assert nodes[0][3]==16 and nodes[16][3]==34
    nodes[0][3]=8
    nodes[1]=[13,16,16,0]           # +S
    nodes[2]=[5,1985,1985,142]       # +R
    nodes[3][3]=16
    nodes[4][3]=20
    nodes[5][3]=4
    nodes[26][0]=6                   # -B
    nodes[1983]=[8,1984,2,1038]
    nodes[1984]=[8,2,2051,526]
    nodes[2046][2]=16
    for i in range(2040,2048): nodes[i][3] //= 2
    # Track which registers can be positive at a given instruction.
    # Zero masks justify the dummy decrements checked in Wall.check.
    masks=[-1]*2052
    masks[1996]=94
    todo=deque([1996])
    while todo:
        i=todo.popleft()
        if i==2051: continue
        op,y,n,_=nodes[i]
        bit=1<<(op//2)
        m=masks[i]
        targets = [(y,m|bit)] if op%2 else [(n,m&~bit)]+([(y,m)] if m&bit else [])
        for dest,mask in targets:
            b=max(masks[dest],0)|mask
            if masks[dest]!=b:
                masks[dest]=b
                todo.append(dest)
    unused = [i for i,m in enumerate(masks) if m<0]
    print('Unused slots',unused,flush=True)
    for i in unused:
        nodes[i]=nodes[1974][:]
        masks[i]=masks[1974]
    return nodes,masks,unused


def image(nodes,masks):
    pages=[0]*65
    for idx,(op,y,n,x) in enumerate(nodes):
        digits = (849<<39) | int(f'{(~x)%2**39:039b}'[::-1],2)
        u=op+16*(255-masks[idx])+(digits<<12)+(y<<68)+(n<<80)
        pages[idx//32] |= u<<(92*(idx%32))
    it=iter(pages)
    src=(OLD/'Image.lean').read_text()
    return re.sub(r'\d{24,}',lambda m:str(next(it)),src).replace('entry : Nat := 2006','entry : Nat := 1996').replace('bootMask : Nat := 171','bootMask : Nat := 161')


def classic(table):
    paths={0:[]}
    todo=deque([0])
    while todo:
        q=todo.popleft()
        for i,u in enumerate(table[2*q:2*q+2]):
            if u//4 not in paths:
                paths[u//4]=paths[q]+[bool(i)]
                todo.append(u//4)
    row = '#['+','.join(str(paths[q]).lower().replace(' ','') for q in range(142))+']'
    src=(OLD/'Classic.lean').read_text().replace('states = 142','states = 141')
    return re.sub(r'(?<=List Bool\) := )#\[.*',lambda m:row,src)


def startup(table):
    q=h=l=r=0
    lines=['import Compose','namespace Boot','set_option maxRecDepth 100000',
           'set_option maxHeartbeats 8000000','private def r0 : Ray := ⟨0,0,0,0⟩']
    def cat(ts):
        n=len(ts)//2
        return ts[0] if not n else f'(cat {cat(ts[:n])} {cat(ts[n:])})'
    ts=[]
    j=0
    for i in range(1,17549):
        u=table[2*q+(r&1)]
        q=u//4
        if u&2:
            h,l,r=h+1,2*l+u%2,r//2
        else:
            h,l,r=h-1,l//2,l%2+2*(u%2+2*(r//2))
        if i%150==0 or i==17548:
            lines.extend([f'def r{i} : Ray := ⟨{q},{h},{l},{r}⟩',
                          f'theorem t{i} : Cut {i-j} r{j} r{i} := ⟨by decide +kernel⟩'])
            ts.append('t'+str(i))
            j=i
    assert (q,h,l,r)==(127,-10,1946902071346348872452778483515348,9891)
    lines += ['theorem entire : Cut 17548 ⟨0,0,0,0⟩ r17548 := '+cat(ts),
              'theorem startup : run 17548 ⟨0,0,0,0⟩ = r17548 := entire.result',
              '#print axioms startup','end Boot','']
    return '\n'.join(lines)


def prepare(out):
    out.mkdir(parents=True,exist_ok=True)
    table=machine()
    nodes,masks,unused=graph()
    def write(name,body):
        p=out/(name+'.lean')
        if not p.exists() or p.read_text()!=body:p.write_text(body)
    for p in OLD.glob('*.lean'):
        if p.stem in ('Literal','Image','Startup','Classic') or p.stem.startswith('Trail'): continue
        s=p.read_text()
        if p.stem in ('Boot','Unary','Local','Route','Progress','Scanner','Trace','Published'):
            s=re.sub(r'\b142\b','141',s)
        write(p.stem,s)
    write('Image',image(nodes,masks))
    write('Startup',startup(table))
    write('Classic',classic(table))
    write('Literal','import Init\nnamespace Probe\ndef table : Nat := '+str(sum(u<<(10*i) for i,u in enumerate(table)))+'\nend Probe\n')
    shutil.copyfile(TABLE,out/'machine.tm')
    for p in (ROOT/'proof').glob('*.lean'): write(p.stem,p.read_text())
    return table


if __name__=='__main__':
    prepare(Path(sys.argv[1]))
