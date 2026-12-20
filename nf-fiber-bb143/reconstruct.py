"""Check the 140-symbol single-witness table from its formula and layout."""
from pathlib import Path
from inspect_layout import check
from hashlib import sha256

def I(a,b): return a+b+'*'
def E(a,b): return I(a,b)+'+'
def H(x): return E('Z',x)
def D(x,y): return I(H(x),y)
A,B,C="ABC"
s,x=C,B
w=E(s,"Z")
sigma=E(C,I(C,B))
guard=D(I(s,I(w,"Z")),I(s,H(I(s,x))))
row=I(I(guard,I(s,x)),I(w,H(I(s,x))))
lens=I(I(D(I(C,sigma),I(B,sigma)),I(A,B)),I(D(C,B),I(A,C)))
word=["Z+B*A*C*BZC*+*AC***","AB*AC*BC**+*+","ZZC*+*A*C*","BC*ZC*+B*A*A**+",lens,"AB*AC*BC***+",row]
assert word==Path("word.txt").read_text().splitlines()
assert len(row)==36 and len(lens)==35 and sum(map(len,word))==140
data=check(Path("layout.txt").read_text(),word,6,False,True)
assert data==Path("machine.tm").read_bytes()
assert len(data.splitlines())==286
print(sha256(data).hexdigest())
assert data==Path('proof/machine.tm').read_bytes()
from inspect_layout import read_table,compile_rows,masks,closure
t,n,_=read_table(data)
g=compile_rows(word)
_,stats=closure(t,n,g,masks(g))
print(stats)
assert stats['instructions']==2051
import re
s=Path('proof/Gate42.lean').read_text()
def extract(c):
 r=re.search('def w'+c+r' : List Letter := \[(.*?)\]',s).group(1)
 return ''.join({'s':'*','i':'+'}.get(t[1],t[1].upper()) for t in r.split(','))
assert word==[extract(c) for c in 'GXKDLFS']
assert 'def word := '+' ++ '.join('w'+c for c in 'GXKDLFS') in s
print("PASS word agrees with Lean definitions, table agrees with Lean input")
