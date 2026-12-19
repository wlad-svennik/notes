"""Resolve the last relay choice on the recorded 87-state seed decoder."""
from itertools import product
import math
import enumerate_models as E
from bound import *

from best import check
def parse(p):
    t=next(p)
    if t!='(':return t
    a,b=parse(p),parse(p)
    assert next(p)==')'
    return a,b
def propose(alias,incoming,edges):
    forks={x:i for i,x in enumerate((x for x in incoming if x not in alias or incoming[x]=={1}),6)}
    m=dict(forks)
    for x in alias:
        if x not in m:m[x]=forks[alias[x]]
    m.update({v:i for i,v in enumerate("ABCZ*+")})
    n=len(forks)
    opts=[]
    for x in forks:
        for b in (1,0):
            if x not in alias or x[b]==alias[x][b]:opts.append([m[x[b]]])
            else:opts.append(sorted(set(-m[r] for r in edges[x,alias[x]][b])))
    roots=(parse(iter(word)),parse(iter('((Z(C*))+)' )))
    tests=[]
    def visit(x,p):
        if type(x)==str:return
        for k in (0,1):
            h=p+(1-k,)
            tests.append((m[x],h,len(p),len(h),m[x[k]]))
            visit(x[k],h)
    for i,x in enumerate(roots):visit(x,(i,))
    resets=[m[x] for x in incoming if x[1]=='*' and x[0]!='C' and child(x[0],0)=='Z']
    comps=[m[x] for x in incoming if child(x[0],0)=='*' and child(x[1],0)==('B','*')]
    print(n,math.prod(map(len,opts)),resets,comps)
    def valid(q,p,j,end,target):
        for i in range(60):
            if j==end:return q==target
            if j<0 or j>end:return False
            if q==2 and p[j]==1:q=reset;j-=1
            elif q<6:return False
            else:
                t=vals[2*(q-6)+p[j]];q=abs(t);j+=1 if t>=0 else -1
        return False
    for reset in resets:
      for vals in product(*opts):
        if not valid(reset,(0,),0,1,4) or not valid(reset,(1,1),0,2,3):continue
        for comp in comps:
            if not valid(comp,(0,1,1),0,3,1) or not valid(comp,(0,1,0),0,3,4) or not valid(comp,(1,1),0,2,4):continue
            if not all(valid(*e) for e in tests):continue
            line=" ".join(map(str,(tag,word,n,m[roots[0]],m[roots[1]],reset,comp,*vals)))
            enc,N,rows,keys=check(line,int(mode))
            assert line==Path('best.layout').read_text().splitlines()[1]
            assert enc==Path('best.tm').read_bytes()
            print('Matched saved table at',N,'working states.')
            raise SystemExit
if __name__=='__main__':
    mode,layout=Path('unpacked.layout').read_text().splitlines()
    tag,word,cost,*_=layout.split()
    E.solver(word,int(cost),verbose=False,callback=propose)
    raise ValueError("No solution found")
