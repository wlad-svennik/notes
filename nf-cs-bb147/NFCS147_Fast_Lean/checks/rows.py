from pathlib import Path
from hashlib import sha256
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'proof'))
import standalone as v
def I(x,y):return (x,y,'*')
def E(x,y):return (I(x,y),'+')
Z='Z';A='A';B='B';C='C'
H=lambda x:E(Z,x)
T=lambda x,y:I(H(x),y)
def L(z):return I(I(T(I(C,z),I(B,z)),I(A,B)),I(T(C,B),I(A,C)))
def CS(w):
 d=I(A,I(w,Z));R=lambda t:I(A,H(t));P=lambda t:I(A,I(I(t,A),Z))
 y=R(P(R(d)))
 return I(I(T(d,y),I(A,C)),I(w,H(C)))
def render(t):return t if type(t)==str else ''.join(map(render,t))
old=(root/'reference/word.txt').read_text().splitlines()
new=(root/'proof/word.txt').read_text().splitlines()
for rows,w,z in [(old,E(A,A),E(C,B)),(new,E(A,Z),E('Z+',I(B,C)))]:
 assert rows[2]==render(L(z))
 assert rows[6]==render(CS(w))
 print(rows[2],rows[6],list(map(len,rows)),sum(map(len,rows)))
assert len(new)==len(old)==7 and all(new[i]==old[i]for i in [0,1,3,4,5])
data=(root/'proof/machine.tm').read_bytes();t,n,k=v.read_table(data)
print(n,sha256(data).hexdigest(),v.startup(t,n),v.algebra(new))
assert v.NF_ROWS[0]==render(L(E('Z+',I(B,C))))
g=v.compile_rows(new);print(v.closure(t,n,g,v.masks(g))[1])
print('gate',v.engine(t),v.data_cases(t,n))

# Regression check both derivation translations using structurally represented codes.
# Collapse I(0,0) to 0, the only nonfree pairing case. Do not enumerate proofs.
from functools import lru_cache
from itertools import product
def app(a,b):
 return 0 if a==b==0 else ('I',a,b)
def odd(a,b):return ('E',a,b)
one=odd(0,0);two=app(0,one)
def children(z):return z[1:] if z != 0 else (0,0)
def evaluate(row,a,b,c):
 values={'A':a,'B':b,'C':c,'Z':0};stack=[]
 for op in row:
  if op=='*':
   y=stack.pop();stack[-1]=app(stack[-1],y)
  elif op=='+':
   y=stack.pop();assert y==0 or y[0]=='I'
   stack.append(odd(*children(y)))
  else:stack.append(values[op])
 assert len(stack)==1
 return stack[0]
def test(direction):
 @lru_cache(None)
 def term(z):
  if z==0:return 0
  k,x,y=z
  if k=='I':return app(term(x),term(y))
  if x==0:return odd(0,term(y))
  if direction:
   return odd(term(x),0) if x==y else odd(one,app(term(y),term(x)))
  if y==0:return odd(term(x),term(x))
  tx,ty=children(term(y))
  return odd(ty,tx)
 def formula(z):
  x,y=children(z)
  if z==0 or z[0]=='I':return app(term(x),term(y))
  return odd(formula(x),formula(y))
 assert formula(0)==0 and formula(two)==two
 inp,out=(old,new) if direction else (new,old)
 S=[0,one,two,odd(two,0),odd(two,two),odd(two,app(one,two)),app(two,0)]
 checks=0
 for a,b,c in product(S,S,S[1:]):
  ta,tb,tc=map(term,(a,b,c))
  assert tc!=0
  for i,row in enumerate(inp):
   if i==6 and a==0:continue
   z=formula(evaluate(row,a,b,c))
   if direction and i==2 and b==c:
    u=app(ta,tc);v=app(tc,odd(tc,0))
    assert u!=0 and v!=0
    left,right=children(z)
    for s,w in [(left,v),(right,tc)]:
     assert evaluate(inp[1],u,w,w)==odd(app(w,w),app(s,u))
     assert s!=0
    assert evaluate(out[5],u,left,right)==odd(app(u,left),odd(app(u,right),z))
   else:assert z==evaluate(out[i],ta,tb,tc)
   checks+=1
 print('Forward' if direction else 'Reverse', checks)
test(True)
test(False)
