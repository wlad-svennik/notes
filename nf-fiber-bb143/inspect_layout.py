from pathlib import Path
from walk import *
def encode(t):
 return ''.join(f"{q} {b} {a} {'R' if s==1 else 'L'} {r}\n" for (q,b),(a,s,r) in sorted(t.items())).encode()
def build(line,rows,width=6,patch=False):
 t,k,_=read_table(Path('reference144.tm').read_bytes())
 tag,tree,*p=line.split()
 assert ''.join(rows)==tree.replace('(','').replace(')','')
 cost,entry,head,reset,comp,*vals=map(int,p)
 assert cost==len(vals)//2+(comp<0)
 size=93+cost
 keep=sorted(set(range(70,112))-{75,76,92,93})+list(range(131,size))
 rawlab=[69,69,61,60,62,52,68,42][:width]+keep
 t={e:val for e,val in t.items() if e[0] not in keep and e[0]<size};t[44,0]=0,-1,size
 for i,v in enumerate(vals):
  q=rawlab[width+i//2];b=i%2
  if b and v==5:t[q,b]=0,-1,9
  else:t[q,b]=b,1 if v<0 else -1,rawlab[abs(v)]
 t[117,0]=0,-1,rawlab[entry];t[63,1]=1,-1,rawlab[head];t[61,1]=1,1,rawlab[reset]
 if comp>=0:t[120,1]=1,1,rawlab[comp];t[40,0]=0,-1,120
 else:
  v=keep[-1];t[40,0]=0,-1,v;t[v,0]=0,-1,120;t[v,1]=1,-1,69;t[120,1]=1,-1,62
 if patch:t.update({(67,0):(1,-1,10),(67,1):(0,-1,66),(66,1):(1,1,58)})
 assert len(t)==2*size
 return t,rows

def check(line,rows,width,alt,patch):
 t,_=build(line,rows,width,patch)
 r=encode(t)
 _,n,_=read_table(r)
 g=compile_rows(rows)
 _,stats=closure(t,n,g,masks(g),342 if alt else 598)
 ticks=boot(t,n,alt)
 engine(t)
 data_cases(t,n)
 print('PASS',n,'states',sum(map(len,rows)),'symbols',stats['instructions'],'instructions',ticks,'startup',width,alt,patch)
 return r
