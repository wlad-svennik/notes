"""Finite checks for the 132-state binary machine and its arithmetic program."""
from pathlib import Path
from collections import deque,Counter
import json
if not __debug__:raise SystemExit('Assertions required')
D=Path(__file__).resolve().parent
N=132
R,S,L,C,T,B,O,W=range(8)
order=(O,T,R,B,C,L,S,W)
H=1976
G={H:None}
def inc(i,r,n):assert i not in G;G[i]=('+',r,(n,))
def dec(i,r,p,z):assert i not in G;G[i]=('-',r,(p,z))
def move(i,r,d,n):
 dec(i,r,i+1,n);inc(i+1,d,i)
def dup(i,r,d,e,n):
 dec(i,r,i+1,n);inc(i+1,d,i+2);inc(i+2,e,i)
def unpair(i,r,n):
 dec(i,r,i+1,i+6);dec(i+1,L,i+2,i+3);inc(i+2,O,i)
 move(i+3,O,L,i+5);inc(i+5,L,i);move(i+6,O,r,n)
def field(i,r,d,n):
 unpair(i,r,i+8);move(i+8,L,d,n)
def pair(i,d,twice,n):
 inc(i,T,i+1);dec(i+1,L,i+2,i+3);inc(i+2,O,i)
 move(i+3,T,L,i+5);dec(i+5,L,i+1,i+7)
 if twice:dup(i+7,O,d,d,n)
 else:move(i+7,O,d,n)
def push(i,d,n):
 move(i,S,L,i+2);pair(i+2,S,False,i+11 if d!=None else n)
 if d!=None:
  dup(i+11,d,L,T,i+14);move(i+14,L,d,n)
def star(i,n):unpair(i,S,i+8);pair(i+8,T,True,n)
# The hidden bottom uses the same Cantor pair as push.
dec(0,S,1,2);inc(1,O,3002);move(3002,O,S,8);dec(2,T,2,3);inc(3,T,4);dec(4,C,5,10001);inc(5,W,3)
pair(10001,S,False,8)
field(8,W,R,18);field(18,W,B,28);dec(28,R,29,1971);dec(29,R,2000,1909);dec(3000,R,1800,1909);inc(1800,C,30)
# T is the top. Here implication is odd and relation atoms are even.
terms=['ZCCB*+**+BCB*+**AB**ZC*+B*AC***', 'AB*AC*BC***+', 'ZZC*+*A*C*', 'BC*ZC*+B*A*A**+', 'Z+B*A*C*BZC*+*AC***', 'AB*AC*BC**+*+']
assert len(''.join(terms))==100
assert ''.join(terms).count('!')==0
i=30;entries=[]
for row in terms:
 entries.append(i);d=0
 for sym in row:
  if sym in 'ABCZ':
   n=i+(11 if sym=='Z' else 16);push(i,dict(A=R,B=B,C=C,Z=None)[sym],n);d+=1
  elif sym=='!':n=i+10;field(i,W,B,n)
  elif sym=='*':assert d>=2;n=i+18;star(i,n);d-=1
  else:assert sym=='+' and d>=1;n=i+1;inc(i,T,n)
  i=n
 assert d==1
assert i==1497
G={p:(v[0],v[1],tuple(3000 if j==i else j for j in v[2])) if v else v for p,v in G.items()}
push(1909,B,1925);star(1925,1944)
dec(1943,T,1944,1951);dec(1944,C,1943,1946)
dec(1946,B,1947,1948);inc(1947,T,4000);inc(4000,T,1946);dec(1948,T,1944,1951)
dec(1949,C,29,1971);move(1951,B,T,1949)
push(2000,None,2011);push(2011,C,2027);star(2027,2045);inc(2045,T,1800)
# Detect exactly cache 2 by two successful decrements and one failure.
dec(1971,C,1972,1977);dec(1972,C,1973,1977);dec(1973,C,1977,H)
dec(1977,C,1977,1978);unpair(1978,S,1986);move(1986,L,C,0)
assert all(j in G for x in G.values()if x for j in x[2])
def read():
 t={}
 for l in (D/'machine.tm').read_text().splitlines():
  q,b,w,d,z=l.split()
  assert (int(q),int(b)) not in t and d in ('L','R') and w in ('0','1')
  t[int(q),int(b)]=int(w),{'L':-1,'R':1}[d],int(z)
 assert set(t)=={(q,b)for q in range(N)for b in (0,1)}
 assert all(0<=z<=N for w,d,z in t.values())
 assert [k for k,v in t.items() if v[2]==N]==[(44,0)]
 reach={0}
 for i in range(N):
  reach.update(z for (q,b),(_,_,z) in t.items() if q in reach)
 assert reach==set(range(N+1))
 return t
def engine(t):
 durations=[]
 for q in [47,*range(7,25)]:assert t[q,1]==(1,-1,q)
 for q in [6,25,26]:assert t[q,1]==(1,1,q)
 for q in range(7,25):assert t[q,0]==(0,-1,{7:47,16:3}.get(q,q-1))
 for q,j,x,k,h,y in [(47,0,'0',2,-1,'1'),(2,0,'11',47,-1,'01'),
   (6,0,'00',26,2,'00'),(6,0,'01',6,1,'01'),(3,1,'01',6,2,'01'),
   (3,1,'11',5,2,'10'),(2,1,'001',5,3,'010'),(5,1,'01',5,2,'10'),
   (5,1,'001',5,3,'010'),(5,1,'0001',25,3,'0011')]:
  u=list(map(int,x))
  for n in range(1,16):
   assert 0<=j<len(u)
   u[j],mv,q=t[q,u[j]];j+=mv
   if q==k and j==h and u==list(map(int,y)):break
  else:raise AssertionError(x)
  durations.append(n)
 return durations
def word(x):return ''.join('10'[x>>i&1]for i in range(39,-1,-1))+'1000101011'
def masks():
 # Start after the header Z with W absent.
 may={2011:frozenset([S,R,C])};todo=[2011]
 while todo:
  pc=todo.pop()
  if pc==H:continue
  s,r,targets=G[pc];p=may[pc]
  for b,j in enumerate(targets):
   if s=='-' and b==0 and r not in p:continue
   e=p|{r} if s=='+' else (p-{r} if b else p)
   if j not in may or not (e<=may[j]):
    may[j]=may.get(j,frozenset())|e;todo.append(j)
 return may
def simulate(t,cells):
 may=masks();used=set();stats=Counter()
 todo=deque([(127,39,cells,2011,frozenset([S,R,C]))]);seen=set();cover=set();longest=0
 while todo:
  q,j,word,pc,possible=todo.popleft();x=list(map(int,word));assert may[pc]>=possible,(pc,possible)
  # Re-open to the weaker inductive precondition. Retain predecessor
  # postcondition only to justify an interposed dummy zero.
  stats['phases']+=1;events=0
  while True:
   initial=q,j,tuple(x);arms=[]
   while q!=N and j!=-1:
    assert 0<=j<50 and events<2000,(q,j,pc,word)
    arms.append((q,x[j]));used.add((q,x[j]));x[j],d,q=t[q,x[j]];j+=d;events+=1
   probes.append((initial,(q,j,tuple(x)),set(arms)))
   if q==N:
    assert pc==H;stats['halt']+=1;break
   assert x[0]==1 and (8<=q<=15 or 17<=q<=24),(q,pc)
   k='+' if q<=15 else '-';slot=q-(8 if k=='+' else 17);r=order[slot]
   stats['gates']+=1
   if pc==H or G[pc][:2]!=(k,r):
    assert (pc!=H or r==R) and k=='-' and r not in possible,(pc,q,k,r,possible)
    assert r in (L,O) or (r==C and pc in (1946,1986)),(r,pc);stats["dummy"]+=1;stats["dummy"+"RSLCTBOW"[r]]+=1;q=26;j=0;continue
   key=pc,tuple(x)
   if key in seen:break
   seen.add(key);cover.add(pc)
   for b,target in enumerate(G[pc][2]):
    if k=='-' and b==0 and r not in may[pc]:continue
    p=may[pc]|{r} if k=='+' else (may[pc]-{r} if b else may[pc])
    stats["return"+str(25+b)]+=1
    todo.append((25+b,0,tuple(x),target,p))
   break
  longest=max(longest,events)
  assert events>0
 assert stats['halt']==1 and set(may)==cover|{H},(stats,len(cover),len(may))
 return dict(tokens=len(seen),covered=len(cover),arithmetic=len(G)-1,longest=longest,**stats),used


import sys
from itertools import product
from hashlib import sha256
from collections import defaultdict
probes=[]
def setup():
 h=sha256((D/'machine.tm').read_bytes()).hexdigest()
 assert h=='cf49ff23ec42526ffe76bb779047ddd160eb9d2e1b48f455630613cfe8a8fe2d'
 print('NF',N,h)
 return read()
def run(v,k,q,h,s,end=None):
 s=set(s)
 for i in range(k+1):
  if q==N or i==k or end and end(i,q,h,s):return i,q,h,s
  w,a,q=v[q,int(h in s)]
  if w:s.add(h)
  else:s.discard(h)
  h+=a
def pack(xs):
 return ''.join('1'*(x+1)+'0'for x in xs)
def tape(a,file,p,ext='001'):
 z='1'*p+'00'+pack(file)
 window=word(a)+ext
 return {i-len(z)for i,b in enumerate(z[::-1]+window)if b=='1'}

def boot(v):
 mark=set();h=49;q=0;used=set()
 for i in range(431118):
  key=q,int(h in mark);used.add(key)
  w,m,q=v[key];(mark.add if w else mark.discard)(h);h+=m
  if q==N:return False
 if not ((q,h)==(127,39)and mark==tape(598,[0,0,9,0,30,0,49],443)):return False
 return used
def sample():return probes
def phase(v,p):
 (q,j,x),goal,_=p;x=list(x)
 for i in range(400):
  if q==N or j==-1:return (q,j,tuple(x))==goal
  if not 0<=j<50:return False
  x[j],m,q=v[q,x[j]];j+=m
 return False
def valid_engine(v):
 try:engine(v)
 except (AssertionError,KeyError):return False
 return True
def mutate():
 ps=sample();by=defaultdict(list)
 for p in ps:
  for a in p[-1]:by[a].append(p)
 assert all(phase(t,p) for p in ps)
 base=boot(t);assert boot(t)
 counts=Counter();ok=[]
 for k,(w,m,q)in t.items():
  for name,r in [('bit',(1-w,m,q)),('dir',(w,-m,q)),('next',(w,m,(q+1)%(N+1)))]:
   v=t|{k:r}
   if not valid_engine(v):z='engine'
   elif k in base and not boot(v):z='startup'
   elif not all(phase(v,p)for p in by[k]):z='controller'
   elif run(v,4000,24,-1,tape(36,[0]*6+[2],1),lambda i,q,h,m:(q,h)==(25,1))[1:]!=(25,1,tape(36,[0]*6+[1,0],1)):z='install'
   else:z='other';ok.append((k,name))
   counts[z]+=1
 print('probes',len(ps),'mutations',sum(counts.values()),counts,'surviving',ok[:30])
 assert sum(counts.values())==6*N and not ok
def material():
 # Pretend q24 has just been issued at the left of the control window.
 # Stop at the first q25 just past the cap, with all intervening data inspected.
 n=0
 for a,p,s,j in product([36,34,7],[0,1,3,11],[1,2,5,18,129],range(10)):
  vs=[(j*(k+1)+k*k)%7 if j else 0 for k in range(6)]
  inp=tape(a,vs+[s],p);out=tape(a,vs+[s-1,0],p)
  ticks,q,h,m=run(t,4000,24,-1,inp,lambda i,q,h,m:(q,h)==(25,1))
  assert (q,h,m)==(25,1,out),(q,h,p,s,j)
  n+=1
 # If S were zero the attempted split would produce no compulsory S one.
 z=[0]*7
 assert run(t,4000,24,-1,tape(36,z,0),lambda i,q,h,m:(q,h)==(25,1))[3]!=tape(36,z+[0],0)
 print('borrow',n,'positive files plus invalid S=0 control')
def algebra():
 def P(a,b):return (a+b)*(a+b+1)//2+b
 def I(a,b):return 2*P(b,a)
 def rows(a,b,c):
  g=dict(A=a,B=b,C=c,Z=0)
  for token in terms:
   s=[]
   for op in token:
    if op in g:s.append(g[op])
    elif op=='+':s[-1]+=1
    else:v=s.pop();s[-1]=I(s[-1],v)
   r,=s;yield r
 assert P(5,P(1,P(1,0)))==49 and P(6,P(2,0))==48
 full=[I(0,30)+1]+[v for a in range(9,-1,-1)for v in rows(a,0,40-a)]
 assert len(full)==61 and min(full)>=4
 data=[v+1 for v in full[-3::-1]]+[6]
 assert len(data)==60 and 2 not in data
 print('header',full[0],'raw minimum',min(full),'last G',full[-2],'post-MODE nips',len(data),'last observed',data[-1])
 assert P(4,P(0,P(0,1)))==50
 # At S=46 the borrow produces a hidden 9. At 44 it exposes 2.
 assert P(9,0)==45 and P(1,P(2,P(1,0)))==43
 for a,b in product(range(51),range(1,85)):
  assert P(a,b)-1==P(a+1,b-1)

def ordinary():
 count=Counter()
 for a,p,j,i,sign in product([36,598],[0,1,13],range(8),range(8),[1,-1]):
  v=[(j*(k+1)+k*k)%7 if j else 0 for k in range(8)]
  w=v[:];ok=sign==1 or v[i]>0
  if ok:w[i]+=sign
  z=25 if ok else 26
  e=run(t,4000,(8 if sign==1 else 17)+i,-1,tape(a,v,p),lambda k,q,h,m:h==0 and q in (25,26))
  assert e[1:]==(z,0,tape(a,w,p+ok)),(a,p,j,i,sign)
  count[sign if ok else 0]+=1
 print('ordinary files',dict(count))
if __name__=='__main__':
 t=setup();cold=boot(t);assert cold
 print('boot',431118,127,-10,598,len(cold))
 assert engine(t)==[1,1,2,3,3,7,2,5,4,4]
 algebra();ordinary();material()
 stats,hot=simulate(t,word(598));print(stats,len(hot),len(probes))
 assert stats==dict(tokens=1517,covered=1517,arithmetic=1517,longest=333,phases=2232,gates=2255,dummy=24,halt=1,return25=1517,return26=714,dummyL=6,dummyO=16,dummyC=2)
 if '--mutate'in sys.argv:mutate()
