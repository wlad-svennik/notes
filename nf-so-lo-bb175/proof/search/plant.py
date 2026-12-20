from pathlib import Path
import sys
def cost(x,y):
 return abs(len(x)-len(y))+sum(i!=j for i,j in zip(x,y))
def materialize(src,dest):
 a=Path(src).name.split('_')[0]
 opts=lambda code:[l.split()for l in Path(code).read_text().splitlines()]
 old=opts(a);new=opts(dest);assert len(old)==len(new)
 lines=Path(src).read_text().splitlines()
 emitted=set()
 for l in lines[:-6:-1]:
  t,g,*rest=l.split()
  seq=[]
  for ent in t.strip(',').split(','):
   i,j=map(int,ent.split('.'));x=old[i][j]
   seq.append(f'{i}.'+str(min(range(len(new[i])),key=lambda k:cost(x,new[i][k]))))
  out=','.join(seq)+', '+g
  if out not in emitted:print(out);emitted.add(out)
if __name__=='__main__':materialize(*sys.argv[1:])
