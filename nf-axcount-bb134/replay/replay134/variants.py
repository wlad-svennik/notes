"""Generate the ordered variant dictionary used in the AxCount search.

Strings use postfix application (*) and successor (+). A flag of 1 lets
the optimiser try a row in the final slot. All flags and substitutions
are search heuristics. Logical validity is checked separately in Lean.
"""
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def app(f, *args):
    for x in args:
        f += x + "*"
    return f


def arrow(x, y):
    return app(x, y) + "+"


def tag(x):
    return arrow("Z", x)


def orientations(x, y):
    return app(x, y), app(y, x)


def witnesses(c, b):
    p, q, u = app(b, c), app(c, b), app(tag(c), b)
    for x, y in [
        (c, b), (c, p), (c, q), (p, p), (q, q), (p, q), (q, p), (q, c),
        (p, c), (p, "Z"), (q, "Z"), (p, b), (q, b), (c, tag(b)), (c, b+"+"),
        (c, app("Z", b)), (c, tag(q)), (c, tag(p)), (p, tag(p)), (q, tag(q)),
        (q, "Z+"), (p, "Z+"), (u, "Z"), (u, u), (u, b), (u, c), (u, p),
        (p, u), (c, u), (u, q), (q, u), (tag(c), b), (tag(p), c), (tag(q), c),
        (tag(c), p), (tag(c), q),
    ]:
        yield arrow(x, y)


def generate():
    base = (ROOT / "BBOptimiser/data/axcount.txt").read_text("ascii").splitlines()
    groups = [{text: 0} for text in base]
    L, F, U, K, D, G, X = groups
    c = "C"
    h = tag(c)

    def add(group, rows, last=False):
        for text in rows:
            group[text] = int(bool(last or group.get(text)))

    def lens(a, b, w):
        for x, y in [(b, c), (c, b)]:
            add(L, orientations(app(tag(app(c, w)), app(b, w), app(a, x)),
                                app(h, b, app(a, y))))

    for a, b in ["AB", "BA"]:
        add(K, orientations(app("Z", h, a), c), a == "A")
        for action in orientations(app(h, b, a), a):
            for cond in orientations(b, c):
                add(D, [arrow(cond, action)])
        for g in ["Z+Z+*", "Z+Z*"]:
            add(G, orientations(app(g, b, a, c), app(b, h, app(a, c))), b == "A")
        for w in witnesses(c, b):
            lens(a, b, w)
    for x, y, z in permutations("ABC"):
        if "C" in (y, z):
            for cond in orientations(x, y):
                for pair in orientations(app(x, z), app(y, z)):
                    add(F, [arrow(cond, pair)], {y, z} == {"C", "A"})
    for a, z in ["AC", "CA"]:
        left, right, goal = app(a, "B"), app(a, z), app("B", z)
        add(X, [arrow(left, arrow(right, goal)), arrow(right, arrow(left, goal))], True)
    for b in "AB":
        add(U, orientations(app("Z+", app("Z+", b), "Z"), app("Z+", b)))
    for a, b in ["AB", "BA"]:
        for w in [arrow(app(h, b), a), arrow(app(b, c), a), arrow(app(c, b), a),
                  arrow(c, app(a, b)), arrow(c, app(b, a)), arrow(app(a, c), b),
                  arrow(app(a, b), app(a, c)), arrow(app(a, c), app(a, b))]:
            lens(a, b, w)

    # Add equivalent encodings of zero and witnesses depending on the context.
    for a, b in ["AB", "BA"]:
        for z in ["ZZ*", "ZZZ**", "ZZ*Z*"]:
            add(K, orientations(app(z, h, a), c))
            add(U, orientations(app("Z+", app("Z+", b), z), app("Z+", b)))
            add(G, orientations(app("Z+", z, b, a, c), app(b, h, app(a, c))))
        for f in [c, h, app(c, b), app(b, c), app(h, b)]:
            for t in [a, b, app(a, b), app(a, c), app(b, a), app(c, a),
                      app(b, c), app(c, b), app(h, b)]:
                if b in f + t:
                    w = arrow(f, t)
                    add(L, orientations(app(tag(app(c, w)), app(b, w), app(a, c)),
                                        app(h, b, app(a, b))))

    # The final pass leaves existing tail flags unchanged and appends new rows.
    for a, b in ["AB", "BA"]:
        for y in [a, c, app(a, b), app(b, c), app(c, b), app(a, c),
                  app(h, b, a), app(h, c, a), app(h, a, b), app(h, b, b), app(h, b, c),
                  app("Z", h, a), app("Z", h, b), app(a, b, c), app(a, c, b)]:
            for text in orientations(app("Z+", app("Z+", y), "Z"), app("Z+", y)):
                U.setdefault(text, int(c in y))
        for y in [app(b, a), app(a, b), app(b, c), app(a, c), app(h, c, a),
                  app(h, c, b), app(h, b, a)]:
            for text in orientations(app("Z", h, y), c):
                K.setdefault(text, 1)
        for x, y in [(app(b, c), a), (b, app(a, c)), (app(b, c), app(a, c)),
                     (app(h, c, b), a), (b, app(h, c, a))]:
            for g in ["Z+Z+*", "Z+Z*"]:
                for text in orientations(app(g, x, y, c), app(x, h, app(y, c))):
                    G.setdefault(text, 1)

    lines = [str(len(groups))]
    for group in groups:
        entries = " ".join(f"{text} {flag}" for text, flag in group.items())
        lines.append(f"{len(group)} {entries}")
    return ("\n".join(lines) + "\n").encode("ascii")


if __name__ == "__main__":
    sys.stdout.buffer.write(generate())
