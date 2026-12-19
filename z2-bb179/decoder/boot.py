from check import *
def simulate(t,n,steps=435000):
 q=h=0;ones=set();mx=0
 for i in range(steps):
  if q>=n:return
  b=int(h in ones);a,s,r=t[q,b]
  yield i,q,h,b,a,s,r,ones
  if a:ones.add(h)
  else:ones.discard(h)
  q=r;h+=s
if __name__=='__main__':
 t,n,_=read_table(Path('machine.tm').read_bytes());m=-1;vis=Counter()
 for i,q,h,b,a,s,r,w in simulate(t,n,432108):
  if h>m or h>=-9 and a!=b and i<150000:
   m=max(h,m)
   if vis[h]<9:print(i,h,q,str(b)+'>'+str(a),s,r,''.join(str(int(j in w)) for j in range(-10,6)))
   vis[h]+=1
 print('vis',vis)
