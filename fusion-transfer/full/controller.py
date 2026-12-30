"""Computes candidate addresses and register support masks for Lean.
Adapted from wlad-svennik/notes nf-axcount-bb138/proof/standalone.py
and the NF130 blank-tape startup checkpoint.
"""
from collections import Counter, deque

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SLOTS = "OTRBCLSW"
ENTRY = 89111
HALT = 89076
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


def closure(table, size, graph, allowed, observe=None, address=342):
    """Explore every enabled controller return with concrete 50-cell windows."""
    todo = deque([(127, 39, window(address), ENTRY, INITIAL)])
    digits, stats = {}, Counter()
    while todo:
        q, j, cells, pc, possible = todo.popleft()
        assert possible <= allowed[pc]
        stats["phases"] += 1
        x = list(cells)
        events = 0
        while True:
            if observe is not None:
                start = observe[0](q, j, x)
            while q != size and j != -1:
                assert 0 <= j < 50 and events < 2000, (q, j, pc)
                x[j], shift, q = table[q, x[j]]
                j += shift
                events += 1
            if observe is not None:
                observe[1](start, observe[0](q, j, x))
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
