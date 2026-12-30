"""Test the NF controller adaptation for the Fusion family. Run python3 transfer.py."""
from pathlib import Path
from hashlib import sha256
import controller as v
BASE = Path(__file__).resolve().parent.parent / 'machines'
CASES = dict(PA140='PA139', Z2_139='Z2_138', ZF143='ZF142', LT162='LT161',
             SOLO173='SOLO172', Z150='Z149', Z2_141='Z2_140', ZF145='ZF144')
# Shared edits from NFCS142. Directions -1 and 1 mean left and right.
COMMON = {
    (0,1):(1,1,22), (36,1):(0,-1,23), (37,1):(1,-1,92),
    (52,1):(1,1,38), (55,1):(1,-1,58), (57,1):(1,-1,92),
    (66,0):(1,1,49), (75,0):(0,1,0),
    (121,0):(1,-1,15), (121,1):(1,-1,125),
    (123,1):(0,-1,125), (125,1):(0,-1,9)
}
def program(rows):
    g = v.compile_rows(rows)
    assert g.pop(2) == ('-', 'T', (2, 3))
    assert g[0] == ('-', 'S', (1, 2))
    g[0] = ('-', 'S', (1, 3))
    assert g[89040] == ('-', 'O', (89041, 89044))
    assert g[89043] == ('-', 'T', (89044, 89051))
    assert g[89044] == ('-', 'C', (89043, 89046))
    assert g[89046] == ('-', 'B', (89047, 89048))
    assert g.pop(89047) == ('+', 'T', (86000,))
    assert g.pop(86000) == ('+', 'T', (89046,))
    assert g.pop(89048) == g[89043]
    assert 89045 not in g
    g[89040] = ('-', 'O', (89041, 89045))
    g[89045] = ('+', 'T', (89043,))
    g[89046] = ('-', 'B', (89044, 89043))
    return g

def pack(t):
    return ''.join(f"{q} {b} {w} {'L' if d == -1 else 'R'} {p}\n"
                   for (q, b), (w, d, p) in sorted(t.items())).encode('ascii')


def compact(t,n):
    assert all(target!=93 for _,_,target in t.values())
    def rename(q):
        return {n-1:93,n:n-1}.get(q,q)
    return {(rename(q),b):(w,h,rename(r)) for (q,b),(w,h,r) in t.items() if q!=93}


def transfer(old, n):
    sites = {k:(0,-1,121) for k,z in old.items() if z==(0,-1,52)}
    assert sites
    patched = old | COMMON | sites | {(46,1):(1,1,42)}
    return compact(patched,n) | {(5,1):(1,-1,2)}

def check(case):
    folder = BASE/case
    old,n,_=v.read_table((folder/'reference.tm').read_bytes())
    t=transfer(old,n)
    raw=pack(t)
    assert v.read_table(raw)[:2]==(t,n-1)
    assert (folder/'machine.tm').read_bytes()==raw, case
    rows=(folder/'word.txt').read_text().splitlines()
    g=program(rows)
    _, stats = v.closure(t,n-1,g,v.masks(g),address=1622 if case=='SOLO172' else 342)
    print(case, sha256(raw).hexdigest(),stats)

if __name__=='__main__':
    if not __debug__: raise SystemExit("Use python without -O")
    for case in CASES.values():
        check(case)
