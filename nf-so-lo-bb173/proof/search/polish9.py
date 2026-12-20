from short import *
from plant import cost
def choices(k):
 d=short(9)
 def add(key,w):d[key]=list(dict.fromkeys(d[key]+w))
 def R(s,t):return app(z,pair(t,s))
 def H(t):return R(o,t)
 def D(i,j,t):return app(o,pair(pair(j,i),t))
 def S(t):return [I(z,t),I(t,z),I(t,o),I(o,t),I(t,t)]
 def L(t):return [E(o,t),E(t,o),E(z,t),E(t,z),E(t,t)]
 def slot(t):return pair(z,t)
 def stor(t):
  if k==0:return L(t)
  if k==1:return S(t)[2:4]
  if k==2:return [I(t,o)]
  if k==3:return [I(o,t)]
  if k==4:return [E(t,z)]
  if k==5:return [E(z,t)]
 def sample(t):
  return [S(t),L(t),[I(t,z)],[I(z,t)],[E(t,o)],[E(o,t)]][k]
 d['L']=[];d['S']=[]
 for x in [c,a+'+',b+'+']:
  add('S',[j for f in sample(x)for j in eq(H(x),R(H(slot(f)),x))])
 for x,y in [(c,a),(c,b),(a+'+',c),(b+'+',c)]:
  h=H(x)
  add('L',[v for t in stor(y)for v in eq(R(h,slot(t)),R(h,app(y,h)))])
  w=R(h,x)
  add('E',eq(w,D(w,h,y))+eq(w,D(h,w,y)))
 for x,y,t in permutations([a,b,c]):
  u=x if x==c else x+'+'
  add('D',eq(app(o,pair(R(y,o),pair(u,t))),u))
  add('P',[v for j in eq(u,y)for l in eq(pair(u,t),app(app(y+'+',z),t)) for v in [E(j,l)]])
  add('F',eq(pair(app(u,t),app(y,t)),app(pair(u,y),t)))
  add('K',eq(app(app(t,u),y),app(t,app(u,y))))
  add('T',[E(I(y,u),I(t,D(y,u,t)))])
 return d
