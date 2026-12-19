"""Render the twelve schemata in the order checked by Gate42.lean."""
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
one = zero + "+"  # E(0,0) = I(0,0)+1 = 0+1
L = pair(zero, app(zero, one))
eq, implies = I, E

def H(x):
    return app(zero, x)

def K(x):
    return pair(zero, app(x, x))

def Q(f):
    return pair(zero, pair(zero, f))

def W(f, x):
    return pair(zero, app(f, x))

def D(x, y, t):
    return app(one, pair(pair(x, y), t))

# c > 0 throughout. The last row requires a > 0 as well.
rules = {
    "L": eq(app(one, pair(Q(c), H(b))), app(c, H(b))),
    "A": eq(H(pair(c,b)), pair(H(c), H(b))),
    "C": implies(eq(b,c), eq(app(a,c), app(a,b))),
    "B": eq(D(c,b,app(a,c)), D(c,b,app(a,b))),
    "M": eq(D(app(Q(a),c),zero,app(a,pair(c,b))), zero),
    "J": eq(H(app(a,pair(c,W(a,c)))), app(Q(a),c)),
    "K": eq(app(b,app(a,c)), app(app(b,a),c)),
    "F": eq(pair(app(c,b),app(a,b)), app(pair(c,a),b)),
    "H": eq(D(c,c,b), b),
    "D": eq(c, app(L, pair(c,a))),
    "G": implies(eq(c,b), implies(eq(c,a), eq(b,a))),
    "P": implies(eq(c,a), eq(pair(a,b),app(K(c),b))),
}

if __name__ == "__main__":
    print(*rules.values(), sep="\n")
