"""Finite tests of the proof-building indices and cursor argument of Bridge.md.

Work at command level. Continue after recording a hit. Evaluate generated rows
lazily so that a sweep never has to expand irrelevant enormous integers.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt
from pathlib import Path

from crosscheck import parse_row, evaluate

ROWS = Path('word.txt').read_text(encoding='ascii').splitlines()
M = len(ROWS)


def p(x, y):
    return (x + y) * (x + y + 1) // 2 + y


def unpack(z):
    diagonal = (isqrt(8*z+1) - 1)//2
    y = z - diagonal*(diagonal+1)//2
    x = diagonal-y
    assert 0 <= min(x, y) and p(x, y) == z
    return x, y


def E(x, y):
    return 2*p(y, x)+1


@dataclass(frozen=True)
class Instance:
    row: int
    a: int
    b: int
    c: int

    def read(self, cap=None):
        # Saturation at 3 is exact when the only question is equality to 2,
        # since all constructors dominate both arguments.
        values = dict(A=self.a, B=self.b, C=self.c, Z=0)
        stack = []
        for symbol in ROWS[self.row-1]:
            if symbol == '*':
                y, x = stack.pop(), stack.pop()
                result = 2*p(y, x)
            elif symbol == '+':
                result = stack.pop()+1
            else:
                result = values[symbol]
            stack.append(result if cap is None else min(cap, result))
        assert len(stack) == 1
        return stack[0]


def number(x, cap=None):
    return x.read(cap) if isinstance(x, Instance) else x


class Commands:
    def __init__(self):
        self.top, self.cache, self.parameter = 5, 3, 6
        self.stack = [41, 43]
        self.hits = 0

    def pop(self):
        self.cache = self.stack.pop(0)

    def observe(self):
        self.hits += int(number(self.cache, 3) == 2)
        self.pop()

    def mode(self, d):
        b = self.parameter + d
        self.top = b if number(self.cache) == E(self.top, b) else 0
        self.parameter = 0
        self.pop()

    def axiom(self, d, k):
        b, h = self.parameter+d, number(self.cache)
        produced = [Instance(r, k-i, b, h+i+1)
                    for i in range(k+1) for r in range(1, M+1)]
        assert produced.pop().a == 0
        assert all(x.row < M or x.a > 0 for x in produced)
        self.cache = produced.pop()
        self.stack = produced[::-1] + [E(0, h), self.top] + self.stack
        self.parameter = self.top = 0

    def sweep(self):
        self.axiom(0, 0)
        for _ in range(M-1):
            self.observe()

    def clear(self):
        self.sweep()
        self.sweep()
        self.mode(0)

    def build_row(self, r, a, b, c):
        self.clear()
        self.axiom(b, a+c-1)
        n, i = M*(a+c), M*(c-1)+r
        assert 1 <= i < n
        for _ in range(n-1-i):
            self.observe()
        assert self.cache == Instance(r, a, b, c)
        x = number(self.cache)
        self.sweep()
        self.mode(x)
        for _ in range(i+1):
            self.observe()

    def check(self, x):
        assert (self.top, self.cache, self.parameter, self.stack) == (x, 0, 0, [5, 41, 43])


def builders():
    count = 0
    for r, a, b, c in product(range(1, M+1), range(2), range(2), (1, 2)):
        if r == M and a == 0:
            continue
        machine = Commands()
        machine.build_row(r, a, b, c)
        expected = evaluate(parse_row(ROWS[r-1]), dict(A=a, B=b, C=c, Z=0))
        machine.check(expected)
        count += 1
    for x, y in product((0, 2, 4), (0, 2, 7)):
        machine = Commands()
        machine.clear()
        machine.check(0)
        # Model the postconditions of the two subproofs abstractly.
        for value in (E(x, y), x):
            machine.stack.insert(0, machine.top)
            machine.top = value
        machine.observe()
        machine.mode(y)
        machine.check(y)
        machine.sweep()
        machine.observe()
        assert machine.cache == y
        hits = machine.hits
        machine.observe()
        assert machine.hits-hits == int(y == 2)
    return count


def residue(cursor):
    depth = 0
    while cursor:
        tag, rest = unpack(cursor)
        _, tail = unpack(rest)
        assert 4*tail <= cursor
        if tag >= 2:
            depth += M*(tag-1)
        elif depth:
            depth -= 1
        else:
            return tail
        cursor = tail
    return 0


def epochs():
    cursor, n = 2, 2
    for k in range(3, 16):
        q = p(k+3, p(0, k))
        while n < q:
            n += 1
            cursor = n + residue(cursor)
            assert n <= cursor <= 2*n
        assert cursor == q
        tag, rest = unpack(cursor)
        assert (tag, unpack(rest)) == (k+3, (0, k))
    return n-1


if __name__ == '__main__':
    print('Admissible row builder tests', builders(), 'epoch cursors tested', epochs())
