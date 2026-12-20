"""Translate the twelve displayed rules. Input names are natural numbers."""
def I(x,y):
    return x+y+'*'
def E(x,y):
    return I(x,y)+'+'
def app(f,x):
    return I(x,f)
def pair(x,y):
    return E(y,x)
a,b,c,z='ABCZ'
one=z+'+'
def R(s,x):
    return app(z,pair(x,s))
def H(x):
    return R(one,x)
def D(i,j,t):
    return app(one,pair(pair(j,i),t))
def Q(x):
    return pair(z,x+'+')
def K(x):
    return app(x+'+',z)
def L(x):
    return pair(z,I(x,one))
def T(x):
    return pair(z,E(z,x))
h=H(c)
v=R(h,c)
q=app(b,pair(c,app(Q(b),c)))
e=app(b,pair(c,a))
rules={
    'L':I(R(h,app(a,h)),R(h,L(a))),
    'D':I(app(one,pair(R(b,one),pair(c,a))),c),
    'M':I(q,D(q,e,e)),
    'S':I(h,R(H(T(c)),c)),
    'G':E(I(c,a),E(I(b,a),I(b,c))),
    'R':I(pair(R(b,c),R(b,app(a,c))),R(b,pair(c,app(a,c)))),
    'T':E(I(b,c),I(a,D(b,c,a))),
    'K':I(app(app(a,c),b),app(a,app(c,b))),
    'P':E(I(b,c),I(app(K(b),a),pair(c,a))),
    'E':I(v,D(v,h,b)),
    'F':I(app(pair(c,a),b),pair(app(c,b),app(a,b))),
    'B':I(D(a,c,app(b,a)),D(c,a,app(b,c))),
}
if __name__=='__main__':
    print(*rules.values(),sep='\n')
