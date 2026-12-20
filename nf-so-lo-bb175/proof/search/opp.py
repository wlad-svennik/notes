from gen import *
from compact import compact
def opp(n):
 d=compact(n%80)
 ap=(app if (n&1)==0 else I)
 pr=(pair if (n&2)==0 else E)
 U=o;r=z
 D=lambda x,y,t:ap(U,pr(pr(x,y),t))
 R=lambda s,t:ap(r,pr(t,s))
 H=lambda x:R(o,x)
 S=lambda c:pr(z,I(c,z) if not n&8 else I(z,c))
 L=lambda b:[pr(z,x) for x in [E(b,o),E(o,b),E(z,b),E(b,z),E(b,b)]]
 d['D']=names([w for s in (a,ap(U,a))for v in (o,s)for w in eq(ap(U,pr(R(s,R(v,o)),pr(c,b))),c)])
 d['S']=eq(R(H(S(c)),c),H(c))
 y,x=R(H(c),c),H(c)
 d['E']=names(eq(D(y,x,b),y)+eq(D(x,y,b),y))
 y=R(a,c)
 d['E']+=names([E(h,e)for h in eq(H(c),a)for e in eq(D(y,a,b),y)+eq(D(a,y,b),y)])
 d['L']=names([w for l in L(b) for w in eq(R(H(c),l),R(H(c),ap(b,H(c))))])
 d['L']+=names([E(h,e)for h in eq(H(a),c)for l in L(b)for e in eq(R(c,l),R(c,ap(b,c)))])
 d['R']=names([w for s,u,v in [(a,c,ap(b,c)),(c,ap(a,c),ap(b,c)),(a,c,ap(U,b)),(ap(a,c),c,ap(b,c)),(c,ap(U,a),ap(U,b))] for w in eq(R(s,pr(u,v)),pr(R(s,u),R(s,v)))])
 return d
if __name__=='__main__':
 for i in range(80):write(opp(i),f'j{i}')
