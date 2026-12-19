from pathlib import Path
from check import *
def rowlist(name='words'):
 rows=[[] for i in range(6)]
 for s in open(name):
  i,k,x,w=s.split()
  rows[int(i)].append((int(k),w))
 return rows

from boot import simulate
from collections import defaultdict
def readprog(tag,db):
 return [s for i,j in (z.split('.') for z in tag.strip(',').split(',')) if (s:=db[int(i)][int(j)][1])!="-" ]
raw=Path('machine.tm').read_bytes()
reference=read_table(raw)[0]
oldset=sorted(set(range(70,111))-{75,76,92,93})
def encode(t):
 return ''.join(f"{q} {b} {a} {'R' if s==1 else 'L'} {r}\n" for (q,b),(a,s,r) in sorted(t.items())).encode()
def build(line,db):
 tag,tree,*p=line.split()
 rows=readprog(tag,db)
 assert ''.join(rows)==tree.replace('(','').replace(')','')
 cost,entry,head,reset,comp,*vals=map(int,p)
 assert cost==len(vals)//2+(comp<0)
 size=93+cost
 keep=oldset[:min(37,cost)]+list(range(130,size))
 shift=dict(zip(range(size,130),oldset[cost:]))
 shift[130]=size
 rawlab=[69,69,61,60,62,52]+keep
 def mv(y):return shift.get(y,y)
 t={(mv(q),b):(a,s,mv(r)) for (q,b),(a,s,r) in reference.items() if q not in oldset}
 for i,v in enumerate(vals):
  q=rawlab[6+i//2];b=i%2
  if b and v==5:t[q,b]=0,-1,9
  else:t[q,b]=b,1 if v<0 else -1,rawlab[abs(v)]
 t[mv(117),0]=0,-1,rawlab[entry]
 t[63,1]=1,-1,rawlab[head]
 t[61,1]=1,1,rawlab[reset]
 if comp>=0:t[mv(120),1]=1,1,rawlab[comp]
 else:
  v=keep[-1]
  t[40,0]=0,-1,v
  t[v,0]=0,-1,mv(120)
  t[v,1]=1,-1,69
  t[mv(120),1]=1,-1,62
 assert len(t)==2*size
 return t,rows
def boot(t,n):
 target={i-49 for i in tape(598,[0,0,9,0,30,0,49],443)}
 for i,q,h,b,a,s,r,marks in simulate(t,n,600000):
  if q==127 and h==-10 and marks==target:return i
 raise ValueError('boot failed')
