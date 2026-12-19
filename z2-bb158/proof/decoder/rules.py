"""Render the ten schemata in the order checked by Gate42.lean."""
def I(x, y):
    return x + y + "*"

def E(x, y):
    return I(x, y) + "+"

# Only terms have their operands reversed. Atoms and implications do not.
def app(f, x):
    return I(x, f)

def pair(x, y):
    return E(y, x)

a, b, c, zero = "ABCZ"
one = zero + "+"
eq, implies = I, E

def H(x):
    return app(one, x)

def K(x):
    return app(x, zero)

def Q(f):
    return pair(zero, f + "+")

def W(f, x):
    return pair(zero, app(f, x))

def R(f):
    return pair(zero, E(f, zero))

def D(x, y, t):
    return app(zero, pair(pair(x, y), t))

# c > 0 throughout. The last row requires a > 0 as well.
rules = {
    "L": eq(app(zero,pair(R(a),H(pair(c,b)))),app(a,H(c))),
    "J": eq(H(app(a,pair(c,W(a,c)))),app(Q(a),c)),
    "H": implies(eq(c,b),eq(a,D(c,b,a))),
    "F": eq(pair(app(c,a),app(b,a)),app(pair(c,b),a)),
    "B": eq(D(c,b,app(a,c)),D(c,b,app(a,b))),
    "K": eq(app(b,app(c,a)),app(app(b,c),a)),
    "G": implies(eq(c,a),implies(eq(c,b),eq(a,b))),
    "D": eq(app(zero,pair("Z++",pair(c,b))),c),
    "M": eq(D(app(Q(a),c),"Z++",app(a,pair(c,b))),zero),
    "P": implies(eq(c,a),eq(app(K(c),b),pair(a,b))),
}
if __name__ == "__main__":
    print(*rules.values(), sep="\n")
