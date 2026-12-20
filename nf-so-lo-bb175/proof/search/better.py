from opp import *
def better(n):
 d=opp(4 if n%2==0 else 12)
 U=o;r=z
 D=lambda x,y,t:app(U,pair(pair(x,y),t))
 R=lambda s,t:app(r,pair(t,s))
 H=lambda x:R(o,x)
 sc=[a,app(U,a)]
 d['D']=names([w for s in sc for u,v in [(s,s),(s,o),(o,s)] for w in eq(app(U,pair(R(u,R(v,o)),pair(c,b))),c)])
 # positive map c and arbitrary b, so every pair and index can be substituted
 extra=[(b,app(U,a),c),(b,app(a,c),c),(c,app(a,c),app(U,b)),(c,app(U,b),app(a,c)),(app(b,c),app(a,c),c)]
 d['R']+=names([w for s,x,y in extra for w in eq(R(s,pair(x,y)),pair(R(s,x),R(s,y)))])
 Q=lambda b:[pair(z,E(b,z)),pair(z,b+'+'),app(b+'+',z),pair(z,E(z,b)),pair(z,E(b,b)),app(E(b,z),z),app(E(z,b),z),app(E(b,b),z)][n//2%8]
 W=lambda b,c:pair(z,I(b,c) if not n%2 else I(c,b))
 q=app(Q(b),c);e=app(b,pair(c,a))
 d['J']=names(eq(q,app(b,pair(c,W(b,c)))))
 d['M']=names([w for i,j in [(q,e),(e,q)] for t in (q,e) for w in eq(D(i,j,t),q)])
 candidates=[app(a+'+',z),pair(z,a+'+'),pair(z,I(o,a)),pair(z,I(a,o)),app(I(o,a),z),app(I(a,o),z)]
 # q and K must be disjoint as maps; when q uses the entire slot remove conflicts
 mode=n//2%8
 if mode in (0,3,4):possible=[0,2,3]
 if mode==1:possible=[0,4,5]
 if mode==2:possible=[1,2,3]
 if mode in (5,6,7):possible=[1,4,5]
 d['P']=names([E(t,v) for i in possible for t in [I(c,a),I(a,c)] for v in eq(app(candidates[i],b),pair(c,b))])
 return d
if __name__=='__main__':
 for i in range(16):write(better(i),f'p{i}')
