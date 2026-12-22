"""Check page 2 against the literal word and replay the blank-tape checkpoint.

Python 3, no imports from the compiler or main verifier. This checks the exact
Z150 instance. The general unbounded argument is in the paper and verify/.
"""
from pathlib import Path
from hashlib import sha256
root = Path(__file__).resolve().parent / 'machine'
def I(x, y): return x+y+'*'
def E(x, y): return I(x,y)+'+'
def app(f, x): return I(x,f)
def pair(x, y): return E(y,x)
def Q(i): return pair('Z',i)
def H(i): return app(i,'Z')
def T(x, y): return app('Z', pair(x,y))
def D(x, y, t): return T(pair(x,t),y)
def store(a,b,c):
    d = Q(c)
    s = T(d,Q(app(c,b)))
    v = T(T(d,a),b)
    return I(T(s,v),pair(T(app(c,D(c,b,app(c,b))),app(b,v)),v))

a,b,c = 'ABC'
ab,ac,cb = app(a,b),app(a,c),app(c,b)
rows = [
    store(a,b,c),
    I(D(c,b,ac),D(c,b,ab)),
    I(pair(cb,ab),app(pair(c,a),b)),
    I(app(ac,b),app(a,cb)),
    I(cb,app(app(c,H(c)),pair(cb,a))),
    E(I(b,c),I(a,D(c,b,a))),
    E(I(c,a),I(app(Q(a),b),pair(c,b))),
    E(I(c,a),E(I(b,a),I(b,c)))
]
word = (root/'word.txt').read_bytes()
assert word == ''.join(rows[i-1]+'\n' for i in [1,3,4,2,5,6,7,8]).encode()
assert len(rows[0]) == 82 and sum(map(len,rows[1:])) == 110
print('Eight matching schemata. Storage 82 + common 110 = 192 symbols.')

raw = (root/'machine.tm').read_bytes()
assert sha256(raw).hexdigest() == 'b3dea23f8f236dba590719c92ae0e58dbba0bf11c9a8ea9ffd03f0b35ef0efa5'
rule = {}
for line in raw.decode().splitlines():
    q,b,w,d,r = line.split()
    key = int(q),int(b)
    assert key not in rule and w in ('0','1') and d in ('R','L') and 0 <= int(r) <= 150
    rule[key] = int(w), (1 if d=='R' else -1), int(r)
assert set(rule) == {(q,b) for q in range(150) for b in range(2)}
assert [k for k in rule if rule[k][2]==150] == [(44,0)]
q = pos = 0
ones = set()
for _ in range(433500):
    write, step, q = rule[q,int(pos in ones)]
    (ones.add if write else ones.discard)(pos)
    pos += step
assert (q,pos,len(ones)) == (127,-10,581)
print('300 transitions. After 433,500 steps state 127, head -10, 581 marked cells.')
