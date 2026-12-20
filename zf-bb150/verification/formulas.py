from pathlib import Path
def I(x,y):return x+y+'*'
def E(x,y):return I(x,y)+'+'
def ap(f,x):return I(x,f)
def pair(x,y):return E(y,x)
def Q(x):return pair('Z',x)
def U(x):return ap('Z+',x)
def H(x):return ap(x,'Z')
def T(x,y):return ap('Z',pair(x,y))
def D(x,y,t):return T(pair(x,t),y)
a,b,c,z='ABCZ'
d=Q(c); v=T(d,b); s=T(Q(H(c)),Q(a))
word=[
 I(ap(ap(z,pair(c,a)),v),T(d,pair(s,b))),
 E(I(c,a),E(I(b,a),I(b,c))),
 I(pair(ap(c,b),ap(a,b)),ap(pair(c,a),b)),
 I(ap(a,ap(c,b)),ap(ap(a,c),b)),
 E(I(b,c),I(a,D(c,b,a))),
 I(ap(ap(c,H(c)),ap(c,b)),ap(c,b)),
 I(U(pair(c,b)),c),
 I(D(c,b,ap(a,b)),D(c,b,ap(a,c))),
 E(I(c,a),I(ap(Q(a),b),pair(c,b)))
]
if __name__=='__main__':
 import sys
 data=Path(sys.argv[1]).read_text().splitlines()
 assert data==word
 print(*word,sep='\n')
 print(list(map(len,word)),sum(map(len,word)))
