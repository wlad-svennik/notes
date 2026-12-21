"""Spell the eight mathematical rows independently of the saved wiring."""
def I(x,y):return x+y+'*'
def E(x,y):return I(x,y)+'+'
def ap(f,x):return I(x,f)
def pair(x,y):return E(x,y)
def Q(x):return pair('Z',x)
def H(x):return ap(x,'Z')
def T(x,y):return ap('Z',pair(x,y))
def D(x,y,t):return T(pair(t,x),y)
a,b,c='ABC'
word=[
 E(I(c,a),E(I(b,a),I(b,c))),
 I(ap(c,T(c,a)),T(Q(c),T(c,a))),
 I(D(b,c,ap(a,b)),D(b,c,ap(a,c))),
 I(pair(ap(c,b),ap(a,b)),ap(pair(c,a),b)),
 E(I(b,c),I(a,D(b,c,a))),
 I(ap(ap(a,c),b),ap(a,ap(c,b))),
 I(ap(c,b),ap(ap(c,H(c)),pair(a,ap(c,b)))),
 E(I(b,c),I(ap(Q(c),a),pair(a,b)))
]
