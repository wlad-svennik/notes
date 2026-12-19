"""Controller and startup replay for the pure NF table and its variants.
Adapted from wlad-svennik/notes nf-axcount-bb138/proof/standalone.py
with the original six pure NF rows and the NF130 startup checkpoint.
This is a finite checker, separate from the Lean correctness theorem.
"""
import argparse
import hashlib
import json
import re
from collections import Counter, deque
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

EXPECTED_ROWS = [
    "ZCBC*BC**+**+BBC*BC**+**AB**ZC*+B*AC***",
    "AB*AC*BC***+",
    "ZZC*+*A*C*",
    "BC*ZC*+B*A*A**+",
    "Z+B*A*C*BZC*+*AC***",
    "AB*AC*BC**+*+"
]
SLOTS = "OTRBCLSW"
ENTRY = 89111
HALT = 89076
INITIAL = frozenset("SRC")


def read_table(contents):
    lines = contents.decode("ascii").splitlines()
    size = len(lines) // 2
    assert 127 < size < 65536 and len(lines) == size * 2
    table = {}
    packed = 0
    canonical = []
    for index, line in enumerate(lines):
        state, bit = divmod(index, 2)
        src, symbol, write, move, target = line.split()
        write, target = int(write), int(target)
        assert write in (0, 1) and move in ("L", "R") and 0 <= target <= size
        canonical.append(f"{state} {bit} {write} {move} {target}\n")
        table[state, bit] = write, (1 if move == "R" else -1), target
        packed += (write + 2 * (move == "R") + 4 * target) << (18 * index)
    assert "".join(canonical).encode("ascii") == contents, "Noncanonical table or row order"
    assert [key for key in table if table[key][2] == size] == [(44, 0)]
    assert table[44, 0] == (0, -1, size)
    todo, seen = [0], set()
    while todo:
        q = todo.pop()
        if q not in seen and q != size:
            seen.add(q)
            todo.extend(table[q, bit][2] for bit in (0, 1))
    assert seen == set(range(size)), "Unreachable working state in the transition graph"
    return table, size, packed


def compile_rows(rows):
    """Produce the arithmetic control graph from the word, without Lean data.

    +r has one successor. -r has two successors, positive then zero.
    The emitter starts at 30. Observer labels were moved above 89000.
    """
    assert rows
    graph = {HALT: None}

    def emit(pc, op, r, *dst):
        assert pc not in graph, pc
        graph[pc] = op, r, dst

    def inc(pc, r, to):
        emit(pc, "+", r, to)

    def dec(pc, r, yes, no):
        emit(pc, "-", r, yes, no)

    def move(i, r, d, to):
        dec(i, r, i + 1, to)
        inc(i + 1, d, i)

    def dup(i, r, d, e, to):
        dec(i, r, i + 1, to)
        inc(i + 1, d, i + 2)
        inc(i + 2, e, i)

    def unpair(i, r, to):
        dec(i, r, i + 1, i + 6)
        dec(i + 1, "L", i + 2, i + 3)
        inc(i + 2, "O", i)
        move(i + 3, "O", "L", i + 5)
        inc(i + 5, "L", i)
        move(i + 6, "O", r, to)

    def field(i, r, d, to):
        unpair(i, r, i + 8)
        move(i + 8, "L", d, to)

    def pair(i, d, twice, to):
        inc(i, "T", i + 1)
        dec(i + 1, "L", i + 2, i + 3)
        inc(i + 2, "O", i)
        move(i + 3, "T", "L", i + 5)
        dec(i + 5, "L", i + 1, i + 7)
        if twice:
            dup(i + 7, "O", d, d, to)
        else:
            move(i + 7, "O", d, to)

    def push(i, d, to):
        move(i, "S", "L", i + 2)
        pair(i + 2, "S", False, i + 11 if d else to)
        if d:
            dup(i + 11, d, "L", "T", i + 14)
            move(i + 14, "L", d, to)

    def star(i, to):
        unpair(i, "S", i + 8)
        pair(i + 8, "T", True, to)

    dec(0, "S", 1, 2)
    inc(1, "O", 85002)
    move(85002, "O", "S", 8)
    dec(2, "T", 2, 3)
    inc(3, "T", 4)
    dec(4, "C", 5, 810001)
    inc(5, "W", 3)
    pair(810001, "S", False, 8)
    field(8, "W", "R", 18)
    field(18, "W", "B", 28)
    dec(28, "R", 29, 89071)
    dec(29, "R", 89100, 89009)
    dec(85000, "R", 89800, 89009)
    inc(89800, "C", 30)

    i = 30
    for row in rows:
        depth = 0
        for token in row:
            if token in "ABCZ":
                next_i = i + (11 if token == "Z" else 16)
                push(i, {"A": "R", "B": "B", "C": "C", "Z": None}[token], next_i)
                depth += 1
            elif token == "*":
                assert depth >= 2
                next_i = i + 18
                star(i, next_i)
                depth -= 1
            else:
                assert token == "+" and depth >= 1
                next_i = i + 1
                inc(i, "T", next_i)
            i = next_i
        assert depth == 1
    assert i < 85000
    for pc, instr in graph.items():
        if instr:
            op, r, dst = instr
            graph[pc] = op, r, tuple(85000 if d == i else d for d in dst)

    push(89009, "B", 89025)
    star(89025, 89044)
    dec(89043, "T", 89044, 89051)
    dec(89044, "C", 89043, 89046)
    dec(89046, "B", 89047, 89048)
    inc(89047, "T", 86000)
    inc(86000, "T", 89046)
    dec(89048, "T", 89044, 89051)
    dec(89049, "C", 29, 89071)
    move(89051, "B", "T", 89049)
    push(89100, None, ENTRY)
    push(ENTRY, "C", 89127)
    star(89127, 89145)
    inc(89145, "T", 89800)
    dec(89071, "C", 89072, 89077)
    dec(89072, "C", 89073, 89077)
    dec(89073, "C", 89077, HALT)
    dec(89077, "C", 89077, 89078)
    unpair(89078, "S", 89086)
    move(89086, "L", "C", 0)
    assert all(d in graph for inst in graph.values() if inst for d in inst[2])
    return graph


def outgoing(instr, possible):
    op, r, dst = instr
    if op == "+":
        yield 25, dst[0], possible | {r}
    else:
        if r in possible:
            yield 25, dst[0], possible
        yield 26, dst[1], possible - {r}


def masks(graph):
    """Least fixed point of possibly nonzero registers, by program position."""
    allowed = {ENTRY: INITIAL}
    todo = [ENTRY]
    while todo:
        pc = todo.pop()
        if pc == HALT:
            continue
        for _, target, after in outgoing(graph[pc], allowed[pc]):
            if target not in allowed or not after <= allowed[target]:
                allowed[target] = allowed.get(target, frozenset()) | after
                todo.append(target)
    assert set(allowed) == set(graph)
    return allowed


def window(address):
    return tuple(1 - (address >> b & 1) for b in range(39, -1, -1)) + tuple(map(int, "1000101011"))


def closure(table, size, graph, allowed):
    """Explore every enabled controller return with concrete 50-cell windows."""
    todo = deque([(127, 39, window(598), ENTRY, INITIAL)])
    digits, stats = {}, Counter()
    while todo:
        q, j, cells, pc, possible = todo.popleft()
        assert possible <= allowed[pc]
        stats["phases"] += 1
        x = list(cells)
        events = 0
        while True:
            while q != size and j != -1:
                assert 0 <= j < 50 and events < 2000, (q, j, pc)
                x[j], shift, q = table[q, x[j]]
                j += shift
                events += 1
            if q == size:
                assert pc == HALT
                stats["halt_routes"] += 1
                break
            assert x[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24), (q, pc)
            op, slot = ("+", q - 8) if q <= 15 else ("-", q - 17)
            r = SLOTS[slot]
            stats["gates"] += 1
            if pc == HALT or graph[pc][:2] != (op, r):
                # Extra zero-decrements are safe only on a known empty slot.
                assert op == "-" and r not in possible and slot < 7, (pc, q, r, possible)
                stats["dummy_" + r] += 1
                q, j = 26, 0
                continue
            value = sum(bit << index for index, bit in enumerate(x[1:]))
            if pc in digits:
                assert digits[pc] == value, ("ambiguous control word", pc)
                break
            digits[pc] = value
            for ret, target, after in outgoing(graph[pc], allowed[pc]):
                stats["return_" + str(ret)] += 1
                todo.append((ret, 0, tuple(x), target, after))
            break
        assert events > 0
        stats["longest_phase"] = max(stats["longest_phase"], events)
    assert set(digits) | {HALT} == set(graph)
    assert stats["halt_routes"] == 1
    stats["instructions"] = len(digits)
    assert stats["phases"] == 1 + stats["return_25"] + stats["return_26"]
    return digits, dict(stats)


def tape(address, registers, pad):
    file_bits = "".join("1" * (value + 1) + "0" for value in registers)
    prefix = "1" * pad + "00" + file_bits
    suffix = "".join(map(str, window(address))) + "001"
    return {i - len(prefix) for i, bit in enumerate(prefix[::-1] + suffix) if bit == "1"}


def run(table, size, steps, q, head, marks, stop=None):
    marks = set(marks)
    for i in range(steps + 1):
        if q == size or i == steps or (stop is not None and (q, head) in stop):
            return q, head, marks
        write, shift, q = table[q, int(head in marks)]
        if write:
            marks.add(head)
        else:
            marks.discard(head)
        head += shift


def startup(table, size):
    steps = 432108
    state, head, marks = run(table, size, steps, 0, 0, set())
    target = tape(598, [0, 0, 9, 0, 30, 0, 49], 443)
    assert (state, head, marks) == (127, -10, {i - 49 for i in target})
    return dict(steps=steps, state=state, head=head, address=598, ones=len(marks))


def engine(table):
    for q in [47, *range(7, 25)]:
        assert table[q, 1] == (1, -1, q)
    for q in [6, 25, 26]:
        assert table[q, 1] == (1, 1, q)
    for q in range(7, 25):
        assert table[q, 0] == (0, -1, {7: 47, 16: 3}.get(q, q - 1))
    short = [
        (47, 0, "0", 2, -1, "1", 1),
        (2, 0, "11", 47, -1, "01", 1),
        (6, 0, "00", 26, 2, "00", 2),
        (6, 0, "01", 6, 1, "01", 3),
        (3, 1, "01", 6, 2, "01", 3),
        (3, 1, "11", 5, 2, "10", 7),
        (2, 1, "001", 5, 3, "010", 2),
        (5, 1, "01", 5, 2, "10", 5),
        (5, 1, "001", 5, 3, "010", 4),
        (5, 1, "0001", 25, 3, "0011", 4),
        (25, 0, "01", 25, 2, "01", 2),
        (25, 0, "001", 25, 3, "001", 9),
        (3, 0, "001", 25, 2, "010", 4),
    ]
    for q, j, before, target, head, after, ticks in short:
        x = list(map(int, before))
        for _ in range(ticks):
            assert 0 <= j < len(x)
            x[j], shift, q = table[q, x[j]]
            j += shift
        assert (q, j, x) == (target, head, list(map(int, after)))
    return len(short)


def data_cases(table, size):
    ordinary, install = 0, 0
    for a, p, j, i, sign in product([36, 598], [0, 1, 13], range(8), range(8), (1, -1)):
        values = [(j * (k + 1) + k * k) % 7 if j else 0 for k in range(8)]
        target = values.copy()
        ok = sign == 1 or values[i] > 0
        if ok:
            target[i] += sign
        q = (8 if sign == 1 else 17) + i
        final = run(table, size, 4000, q, -1, tape(a, values, p), {(25, 0), (26, 0)})
        assert final == (25 if ok else 26, 0, tape(a, target, p + ok))
        ordinary += 1
    for a, p, s, j in product([36, 34, 7], [0, 1, 3, 11], [1, 2, 5, 18, 129], range(10)):
        values = [(j * (k + 1) + k * k) % 7 if j else 0 for k in range(6)]
        final = run(table, size, 4000, 24, -1, tape(a, values + [s], p), {(25, 1)})
        assert final == (25, 1, tape(a, values + [s - 1, 0], p))
        install += 1
    # The borrow is only legal for a nonempty S.
    bad = run(table, size, 4000, 24, -1, tape(36, [0] * 7, 0), {(25, 1)})
    assert bad != (25, 1, tape(36, [0] * 8, 0))
    return dict(ordinary=ordinary, install=install, invalid_borrow=1)



def check(path,rows=EXPECTED_ROWS):
    t,n,_=read_table(Path(path).read_bytes())
    print(path, n, hashlib.sha256(Path(path).read_bytes()).hexdigest())
    print('boot',startup(t,n))
    g=compile_rows(rows)
    d,stats=closure(t,n,g,masks(g))
    print('controller', stats)
    print('data',engine(t),data_cases(t,n))
    return d
if __name__=='__main__':
    import sys
    check(sys.argv[1] if len(sys.argv)>1 else 'machine.tm')
