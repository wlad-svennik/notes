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
L = pair(zero, one)
eq, implies = I, E

def H(x):
    return app(one, x)

def K(x):
    return app(x, zero)

def Q(f):
    return pair(zero, f + "++")

def W(f, x):
    return pair(zero, app(f, x))

def R(f):
    return pair(zero, I(zero, f))

def D(x, y, t):
    return app(zero, pair(pair(x, y), t))

# c > 0 throughout. The last row requires a > 0 as well.
rules = {
    "L": eq(app(c, H(b)), app(zero, pair(R(c), H(pair(c,b))))),
    "H": implies(eq(b,c), eq(D(c,b,a), a)),
    "B": eq(D(c,b,app(a,b)), D(c,b,app(a,c))),
    "M": eq(D(app(Q(a),c),H(zero),app(a,pair(c,b))), zero),
    "J": eq(H(app(a,pair(c,W(a,c)))), app(Q(a),c)),
    "G": implies(eq(c,b), implies(eq(c,a), eq(b,a))),
    "F": eq(pair(app(c,b),app(a,b)), app(pair(c,a),b)),
    "K": eq(app(app(a,c),b),app(a,app(c,b))),
    "D": eq(c, app(L, pair(c,a))),
    "P": implies(eq(c,a), eq(pair(a,b),app(K(c),b))),
}

if __name__ == "__main__":
    print(*rules.values(), sep="\n")
