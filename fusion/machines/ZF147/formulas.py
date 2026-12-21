"""Spell all eight numerical rows independently of the selected decoder."""
def I(x,y):return x+y+'*'
def E(x,y):return I(x,y)+'+'
def ap(f,x):return I(x,f)
def pair(x,y):return E(y,x)
def Q(x):return pair('Z',x)
def H(x):return ap(x,'Z')
def T(x,y):return ap('Z',pair(x,y))
def D(x,y,t):return T(pair(x,t),y)
a,b,c='ABC'
d=Q(c)
v=T(d,a)
s=T(Q(H(c)),Q(b))
word=[
 I(T(d,pair(a,s)),ap(ap('Z',pair(c,b)),v)),
 I(D(c,b,ap(a,c)),D(c,b,ap(a,b))),
 I(pair(ap(c,b),ap(a,b)),ap(pair(c,a),b)),
 I(ap(ap(a,c),b),ap(a,ap(c,b))),
 I(ap(c,b),ap(ap(c,H(c)),pair(ap(c,b),a))),
 E(I(b,c),I(a,D(c,b,a))),
 E(I(c,a),I(ap(Q(a),b),pair(c,b))),
 E(I(c,a),E(I(b,a),I(b,c)))
]
