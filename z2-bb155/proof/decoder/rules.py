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
    return pair(zero, I(f, x))

def R(f):
    return pair(zero, E(zero, f))

def D(x, y, t):
    return app(zero, pair(pair(x, y), t))

# c > 0 throughout. The last row requires a > 0 as well.
rules = {
    "J": eq(app(Q(b), c), H(app(b, pair(c, W(b, c))))),
    "D": eq(app(zero, pair(one, pair(c, b))), c),
    "L": eq(app(app(a, one), c), app(zero, pair(R(a), H(pair(c, b))))),
    "B": eq(D(c, b, app(a, c)), D(c, b, app(a, b))),
    "G": implies(eq(c, a), implies(eq(b, a), eq(b, c))),
    "F": eq(pair(app(c, b), app(a, b)), app(pair(c, a), b)),
    "K": eq(app(a, app(c, b)), app(app(a, c), b)),
    "H": implies(eq(b, c), eq(a, D(c, b, a))),
    "M": eq(zero, D(app(Q(b), c), "Z++", app(b, pair(c, a)))),
    "P": implies(eq(c, a), eq(app(K(a), b), pair(c, b))),
}
if __name__ == "__main__":
    print(*rules.values(), sep="\n")
