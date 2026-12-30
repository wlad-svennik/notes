"""Check a necessary condition for Horn detachment of the detector.

Finite classes distinguish 0, 1, positive even codes and other odd codes.
Positive even codes are further split by their rightmost leaf. The check
models the proof rows and the initial zero. It omits boot and arithmetic.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path


def parse(row):
    stack = []
    for token in row:
        if token in "ABCZ":
            stack.append(token)
        elif token == "*":
            right = stack.pop()
            stack.append(("*", stack.pop(), right))
        elif token == "Q":
            # Optional unary abbreviation used in other experiments.
            stack.append(("*", "Z", stack.pop()))
        elif token == "+":
            stack.append(("+", stack.pop()))
        else:
            raise ValueError(f"Unknown letter {token!r}")
    result, = stack
    return result


def kind(expr, env):
    # 0, 1 = those literals, 2 = positive even ending at 0,
    # 3 = odd above 1, 4 = positive even ending at an odd leaf.
    if isinstance(expr, str):
        return env[expr]
    if expr[0] == "+":
        child = kind(expr[1], env)
        if child in (1, 3):
            raise ValueError("The projection requires an even operand for successor")
        return 1 if child == 0 else 3
    left, right = kind(expr[1], env), kind(expr[2], env)
    if left == right == 0:
        return 0
    return 4 if right in (1, 3, 4) else 2


def clause(expr, env):
    def atom(node):
        if node[0] != "*":
            raise ValueError("Expected an equality atom")
        return kind(node[1], env), kind(node[2], env)

    premises = set()
    while expr[0] == "+":
        implication = expr[1]
        if implication[0] != "*":
            raise ValueError("Expected an implication")
        premises.add(atom(implication[1]))
        expr = implication[2]
    return frozenset(premises), atom(expr)


def closure(rows, header=True):
    edges = set()
    for index, expr in enumerate(map(parse, rows)):
        for a, b, c in product(range(5), range(5), range(1, 5)):
            if a == 0 and index == len(rows) - 1:
                continue  # the last row is omitted when A is zero
            rule = clause(expr, dict(A=a, B=b, C=c, Z=0))
            # Even without promotion, allow direct detection in the cache.
            if header or expr[0] == "+" or rule[1] == (0, 1):
                edges.add(rule)
    known = {(0, 0)}
    while True:
        more = {result for required, result in edges if required <= known}
        if more <= known:
            return known
        known.update(more)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+", help="word files or single textual layouts")
    for path in parser.parse_args().files:
        raw = path.read_text("ascii")
        rows = raw.split()[0].rstrip(",").split(",") if "," in raw else raw.splitlines()
        for header in (True, False):
            known = closure(rows, header)
            result = "inconclusive" if (0, 1) in known else "blocked"
            print(path, "header" if header else "no-header", result, sorted(known))
