from witness import *
def short(n):
 d=witness(n%16)
 R=lambda s,t:app(z,pair(t,s))
 H=lambda x:R(o,x)
 # Projection at the image of a marker.
 d['D']=names([w for s in (a,app(o,a)) for w in eq(app(o,pair(R(s,o),pair(c,b))),c)])
 if n>=16:
  # one base R and a different hand-guarded B, placing the extra guard on S
  D=lambda i,j,t:app(o,pair(pair(j,i),t))
  d['B']=names([v for t in [a+'+'] for v in eq(D(t,c,app(b,t)),D(c,t,app(b,c)))+eq(D(c,t,app(b,t)),D(t,c,app(b,c)))])
  final=d.pop('S');d['S']=final
 return d
if __name__=='__main__':
 for n in range(16):
  d=short(n)
  write(d,f'y{n}')
  Path(f'y{n}.init').write_text('\n'.join(sow(n,d))+'\n')
