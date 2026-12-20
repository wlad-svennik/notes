from better import *
from opp import opp
from plant import cost
def witness(n):
 d=better(1+(n%8)*2)
 U=o
 D=lambda i,j,t:app(U,pair(pair(j,i),t))
 W=lambda b:[pair(z,E(b,z)),pair(z,b+'+'),app(b+'+',z),pair(z,E(z,b)),pair(z,E(b,b)),app(E(b,z),z),app(E(z,b),z),app(E(b,b),z)][n%8]
 v=app(b,pair(c,app(W(b),c)))
 e=app(b,pair(c,a))
 del d['J']
 d['M']=names([w for i,j in [(v,e),(e,v)] for t in (e,v) for w in eq(v,D(i,j,t))])
 if n>=8:
  for x,y,t in permutations((a,b,c)):
   if y!=c:continue
   x=x+'+'
   v=app(y,pair(x,app(W(y),x)))
   e=app(y,pair(x,t))
   d['M'] +=[w for i,j in [(v,e),(e,v)] for t in (e,v) for w in eq(v,D(i,j,t))]
 return d
def sow(n,d):
 old=opp(12)
 new=d
 for line in Path('runs/j12_37804.out').read_text().splitlines()[-3:]:
  tags,br,*_=line.split()
  seq=[]
  for t in tags.strip(',').split(','):
   i,j=map(int,t.split('.'))
   k=list(old)[i]
   if k=='J':continue
   w=old[k][j]
   j1=min(range(len(new[k])),key=lambda h:cost(w,new[k][h]))
   if k=='M':j1=0
   seq.append((list(new).index(k),j1))
  yield ''.join(str(i)+'.'+str(j)+','for i,j in seq)+' '+br
if __name__=='__main__':
 for n in range(16):
  d=witness(n)
  write(d,f'w{n}')
  Path(f'w{n}.init').write_text('\n'.join(sow(n,d))+'\n')
