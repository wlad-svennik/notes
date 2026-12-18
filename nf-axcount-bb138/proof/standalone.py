#!/usr/bin/env python3
"""Finite cross-check of a blank NF+AxCount table and its postfix rows.

Python 3.9+ with no dependencies. Place this file beside machine.tm and
word.txt, or supply the containing directory. Lean source cross-checks run
automatically when the corresponding files are in that directory.

Adapted from the NF132 verify.py arithmetic program and test vectors
at elliotglazer/busy-beaver, research-notes/nf132-20261210. This script
does not prove the first-order interpretation. The 138-state package includes verified Lean sources and a separate mathematical argument.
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
    "ZC*+B*AZ+B*B***ZCZC*+B*A*+**+BZC*+B*A*+**AC***",
    "AB*AC*BC***+",
    "ZZC*+*A*C*",
    "BC*ZC*+B*A*A**+",
    "Z++B*A*C*BZC*+*AC***",
    "AB*AC*BC**+*+",
    "Z+Z+B**C*Z+B**"
]
SLOTS = "OTRBCLSW"
ENTRY = 9111
HALT = 9076
INITIAL = frozenset("SRC")


def read_table(contents):
    lines = contents.decode("ascii").splitlines()
    size = len(lines) // 2
    assert 127 < size < 256 and len(lines) == size * 2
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
        packed += (write + 2 * (move == "R") + 4 * target) << (10 * index)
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
    The emitter starts at 30. Observer labels were moved above 9000.
    """
    assert rows == EXPECTED_ROWS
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
    inc(1, "O", 5002)
    move(5002, "O", "S", 8)
    dec(2, "T", 2, 3)
    inc(3, "T", 4)
    dec(4, "C", 5, 10001)
    inc(5, "W", 3)
    pair(10001, "S", False, 8)
    field(8, "W", "R", 18)
    field(18, "W", "B", 28)
    dec(28, "R", 29, 9071)
    dec(29, "R", 9100, 9009)
    dec(5000, "R", 9800, 9009)
    inc(9800, "C", 30)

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
    assert i < 5000
    for pc, instr in graph.items():
        if instr:
            op, r, dst = instr
            graph[pc] = op, r, tuple(5000 if d == i else d for d in dst)

    push(9009, "B", 9025)
    star(9025, 9044)
    dec(9043, "T", 9044, 9051)
    dec(9044, "C", 9043, 9046)
    dec(9046, "B", 9047, 9048)
    inc(9047, "T", 6000)
    inc(6000, "T", 9046)
    dec(9048, "T", 9044, 9051)
    dec(9049, "C", 29, 9071)
    move(9051, "B", "T", 9049)
    push(9100, None, ENTRY)
    push(ENTRY, "C", 9127)
    star(9127, 9145)
    inc(9145, "T", 9800)
    dec(9071, "C", 9072, 9077)
    dec(9072, "C", 9073, 9077)
    dec(9073, "C", 9077, HALT)
    dec(9077, "C", 9077, 9078)
    unpair(9078, "S", 9086)
    move(9086, "L", "C", 0)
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
    steps = 434088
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


def algebra(rows):
    def pair(a, b):
        return (a + b) * (a + b + 1) // 2 + b

    def app(a, b):
        return 2 * pair(b, a)

    def evaluate(row, a, b, c):
        env = dict(A=a, B=b, C=c, Z=0)
        stack = []
        for op in row:
            if op == "*":
                y = stack.pop()
                stack[-1] = app(stack[-1], y)
            elif op == "+":
                stack[-1] += 1
            else:
                stack.append(env[op])
        value, = stack
        return value

    assert pair(5, pair(1, pair(1, 0))) == 49 and pair(6, pair(2, 0)) == 48
    header = app(0, 30) + 1
    full = [header] + [evaluate(row, a, 0, 40 - a) for a in range(9, -1, -1) for row in rows]
    assert len(full) == 1 + 10 * len(rows) and min(full) >= 4
    observed = [v + 1 for v in full[-3::-1]] + [6]
    assert len(observed) == 10 * len(rows) and 2 not in observed
    assert pair(4, pair(0, pair(0, 1))) == 50
    assert pair(9, 0) == 45 and pair(1, pair(2, pair(1, 0))) == 43
    for a, b in product(range(51), range(1, 85)):
        assert pair(a, b) - 1 == pair(a + 1, b - 1)
    return dict(header=header, raw_minimum=min(full), observed=len(observed), last=observed[-1])


def image_check(text, graph, allowed, digits):
    """Recover the packed graph and compare it up to a permutation of PCs."""
    body = text.split("def page (i : Nat) : Nat :=", 1)[1].split("def read", 1)[0]
    # Read the balanced if-tree of 32-instruction pages, checking its splits.
    tokens = re.findall(r"[a-z]+|[0-9]+|[()<]", body)
    it = iter(tokens)
    end = len(graph) - 1
    total = (end + 31) // 32

    def decode(lo, hi):
        if hi == lo + 1:
            page = int(next(it))
            assert page >> (92 * min(32, end - 32 * lo)) == 0
            return [page]
        assert [next(it) for _ in range(4)] == ["(", "if", "i", "<"]
        middle = int(next(it))
        assert lo < middle < hi and next(it) == "then"
        left = decode(lo, middle)
        assert next(it) == "else"
        right = decode(middle, hi)
        assert next(it) == ")"
        return left + right

    pages = decode(0, total)
    assert next(it, None) is None
    assert f"def program : Graph := ⟨read,{end}⟩" in text
    entry = int(re.search(r"def entry : Nat := (\d+)", text).group(1))
    assert "def bootMask : Nat := 171" in text
    ids = {}
    todo = [(ENTRY, entry)]
    while todo:
        pc, j = todo.pop()
        if pc in ids:
            assert ids[pc] == j
            continue
        ids[pc] = j
        if pc == HALT:
            assert j == end
            continue
        assert j < end
        value = (pages[j // 32] >> (92 * (j % 32))) & ((1 << 92) - 1)
        op, register, dst = graph[pc]
        zero = sum(1 << b for b, r in enumerate(SLOTS) if r not in allowed[pc])
        expected = (op == "+") + 2 * SLOTS.index(register) + (zero << 4) + (digits[pc] << 12)
        assert value % (1 << 68) == expected, ("image mismatch", pc, j)
        yes, no = (value >> 68) & 4095, value >> 80
        todo.extend([(dst[0], yes), (dst[-1], no)])
    assert set(ids) == set(graph) and set(ids.values()) == set(range(end + 1))


def lean_data(directory, size, packed, rows, graph, allowed, digits):
    checked = []
    for name in ("Literal", "Published", "Gate42", "Image"):
        path = directory / (name + ".lean")
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        if name == "Literal":
            assert int(re.search(r"def table : Nat := (\d+)", text).group(1)) == packed
        elif name == "Published":
            assert f"machine = ({size},Probe.table) := rfl" in text
        elif name == "Gate42":
            alphabet = dict(z="Z", a="A", b="B", c="C", s="*", i="+")
            words = {}
            for label, letters in re.findall(r"def (w\w+) : List Letter := \[([^]]+)\]", text):
                words[label] = "".join(alphabet[x.strip()[1:]] for x in letters.split(","))
            order = re.search(r"def word := (.+)", text).group(1).split(" ++ ")
            assert [words[k] for k in order] == rows
        else:
            image_check(text, graph, allowed, digits)
        checked.append(path.name)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    root = args.directory
    machine = (root / "machine.tm").read_bytes()
    words = (root / "word.txt").read_bytes()
    rows = words.decode("ascii").splitlines()
    table, size, packed = read_table(machine)
    graph = compile_rows(rows)
    allowed = masks(graph)
    digits, controller = closure(table, size, graph, allowed)
    report = {
        "working_states": size, "graph_reachable": size, "halt_state": size,
        "machine_sha256": hashlib.sha256(machine).hexdigest(),
        "word_sha256": hashlib.sha256(words).hexdigest(),
        "letters": sum(map(len, rows)), "row_lengths": list(map(len, rows)),
        "startup": startup(table, size), "controller": controller,
        "short_paths": engine(table), "test_cases": data_cases(table, size),
        "algebra": algebra(rows),
        "lean_data_checked": lean_data(root, size, packed, rows, graph, allowed, digits),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
