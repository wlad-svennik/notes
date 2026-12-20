from gen import *
def compact(n):
 d={}
 U=o; r=z
 ap=(app if (n&1)==0 else I)
 pr=(pair if (n&2)==0 else E)
 D=lambda x,y,t:ap(U,pr(pr(x,y),t))
 R=lambda s,t:ap(r,pr(s,t))
 H=lambda x:R(o,x)
 lift=lambda x:ap(U,x)
 W=lambda b,c:pr(z,I(b,c) if not n&8 else I(c,b))
 S=lambda c:pr(z,I(c,z) if not n&8 else I(z,c))
 L=lambda b:[pr(z,x)for x in [E(b,o),E(o,b)]]
 Q=lambda b:pr(z,b+'+' if not n&4 else [E(b,z),E(z,b),E(b,b),E(b,o),E(o,b)][n//16%5])
 d['D']=names([w for s in (a,lift(a))for w in eq(ap(U,pr(R(s,o),pr(c,b))),c)])
 d['G']=names([E(I(c,a),E(I(b,a),I(b,c))),E(I(b,a),E(I(c,a),I(b,c)))])
 d['F']=names(eq(pr(ap(c,b),ap(a,b)),ap(pr(c,a),b)))
 d['K']=names(eq(ap(a,ap(c,b)),ap(ap(a,c),b)))
 d['T']=names([E(I(b,c),I(a,D(c,b,a)))])
 q=ap(Q(b),c)
 e=ap(b,pr(c,a))
 d['J']=names(eq(q,ap(b,pr(c,W(b,c)))))
 d['M']=names([w for i,j in [(q,e),(e,q)]for t in (q,e) for w in eq(D(i,j,t),q)])
 d['R']=names([w for s,u,v in [(c,lift(a),b),(c,ap(a,c),b),(ap(a,c),c,b),(lift(a),c,b)] for w in eq(R(s,pr(u,v)),pr(R(s,u),R(s,v)))])
 d['S']=eq(R(H(S(c)),c),H(c))
 d['L']=names([w for l in L(b) for w in eq(R(H(c),l),R(H(c),ap(b,H(c))))])
 y,x=R(H(c),c),H(c)
 d['E']=names(eq(D(y,x,b),y)+eq(D(x,y,b),y))
 d['P']=names([E(t,v) for t in [I(c,a),I(a,c)] for v in eq(ap(ap(a+'+',z),b),pr(c,b))])
 if n&4:
  d['P']+=names([E(t,v) for t in [I(c,a),I(a,c)]for k in (I(a,o),I(o,a))for v in eq(ap(pr(z,k),b),pr(c,b))])
 d['B']=eq(D(c,a,ap(b,c)),D(a,c,ap(b,a)))+eq(D(a,c,ap(b,c)),D(c,a,ap(b,a)))
 return d
if __name__=='__main__':
 for i in range(80):write(compact(i),f'k{i}')
