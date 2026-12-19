from pathlib import Path
import itertools
def mul(*a):return a[0]+''.join(t+'*' for t in a[1:])
def p(x,y):return mul(x,y)+'+'
z='Z';o=z+'+';a,b,c='ABC'
def choices(mode=0):
 D=V=o; H=z
 L,R=p(z,mul(z,o)),p(z,mul(o,o))
 if mode&1:L=p(z,o)
 if mode&2:L,R=R,L
 if mode&4:R,L=p(z,mul(z,o)),p(z,o)
 def q(x):return p(z,p(x,o if mode&5 else z))
 def code(x):return q(x)
 def k(x):return p(z,mul(x,z))
 def w(x,t):return p(z,mul(t,x) if mode&8 else mul(x,t))
 def d(x,y,t):return mul(D,p(p(x,y),t))
 def h(x):return mul(H,x)
 rows=[]
 def add(key,x,y,kind=1,perm=False):
  # 0 oriented,1 reversible, 2 conditional oriented, 3 conditional reversible
  alts=[]
  for t in ([x+y+'*']+([y+x+'*'] if kind%2==1 else [])) if kind<2 else ([p(x,y)]+([p(x,y[:-1][len(y[:-1])//2:]+y[:-1][:len(y[:-1])//2]+'*')] if kind==3 else [])):
   for abc in itertools.permutations('ABC') if perm else ('ABC','BAC'):
    alts.append(t.translate(str.maketrans('ABC',''.join(abc))))
  rows.append((key,list(dict.fromkeys(alts))))
 add('K',mul(k(c),a),c)
 add('X',mul(c,a),p(mul(c,b),mul(a,b)),2)
 add('right',mul(a,c),mul(mul(b,a),mul(b,c)),2)
 add('assoc',mul(a,b,c),mul(a,mul(b,c)))
 add('second',mul(a,b),mul(p(c,a),p(c,b)),2)
 add('leftproj',mul(L,p(c,a)),c)
 add('rightproj',mul(R,p(c,a)),a,0)
 add('fork',mul(p(c,a),b),p(mul(c,b),mul(a,b)))
 add('diag',d(c,c,a),a)
 add('collapse',d(c,a,mul(b,c)),d(c,a,mul(b,a)))
 add('off',d(c,a,z),z)
 add('witness',mul(q(a),c),h(mul(a,p(c,w(a,c)))))
 add('forall',d(mul(q(a),c),z,mul(a,p(c,b))),z)
 add('project',h(p(c,a)),p(h(c),h(a)))
 add('code',mul(V,p(code(a),h(c))),mul(a,h(c)))
 add('miss',mul(D,p(h(o),a)),z,1,True)
 add('first',mul(c,a),mul(p(c,b),p(a,b)),2)
 rows[-1][1].pop()
 return rows
if __name__=='__main__':
 for i in range(8):
  rows=choices(i)
  Path(f'choice{i}').write_text(''.join(' '.join(r)+'\n' for k,r in rows))
