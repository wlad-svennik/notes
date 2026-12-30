"""Finite cross-check of a binary table against an NF-family postfix program.

Adapted from R. Gutin's nf-fiber-bb143/walk.py in wlad-svennik/notes and
Pure_NF_130/proof/standalone.py. Arithmetic graph and test vectors descend
from elliotglazer/busy-beaver, research-notes/nf132-20261210.

The controller uses the revised transitions and arithmetic graph from
NFTransfer/Base/check.py. These are finite checks only. The parent Lean
proof establishes the equivalence for the exact transition file.
"""
from collections import Counter, deque
from itertools import product

if not __debug__:
    raise SystemExit("Verification requires Python assertions.")

SLOTS = "OTRBCLSW"
ENTRY = 9111
HALT = 9076
INITIAL = frozenset("SRC")


def read_table(contents):
    lines = contents.decode("ascii").splitlines()
    size = len(lines) // 2
    assert 47 < size < 256 and len(lines) == size * 2, "Bad table length"
    table = {}
    packed = 0
    canonical = []
    for index, line in enumerate(lines):
        state, bit = divmod(index, 2)
        src, symbol, write, move, target = line.split()
        write, target = int(write), int(target)
        assert write in (0, 1) and move in ("L", "R") and 0 <= target <= size, (
            "Invalid transition", state, bit)
        canonical.append(f"{state} {bit} {write} {move} {target}\n")
        table[state, bit] = write, (1 if move == "R" else -1), target
        packed += (write + 2 * (move == "R") + 4 * target) << (10 * index)
    assert "".join(canonical).encode("ascii") == contents, "Noncanonical table or row order"
    terminals = [key for key in table if table[key][2] == size]
    assert terminals == [(44, 0)], ("Wrong halt edges", terminals)
    assert table[44, 0] == (0, -1, size), "Changed halt action"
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


def closure(table, size, graph, allowed, address=598, entry_state=127):
    """Explore every enabled controller return with concrete 50-cell windows."""
    assert 0 <= entry_state < size, "Invalid entry state"
    todo = deque([(entry_state, 39, window(address), ENTRY, INITIAL)])
    digits, stats = {}, Counter()
    while todo:
        q, j, cells, pc, possible = todo.popleft()
        assert possible <= allowed[pc]
        stats["phases"] += 1
        x = list(cells)
        events = 0
        while True:
            while q != size and j != -1:
                assert 0 <= j < 50, ("Controller left the window", q, j, pc)
                assert events < 2000, ("Controller phase too long", q, j, pc)
                x[j], shift, q = table[q, x[j]]
                j += shift
                events += 1
            if q == size:
                assert pc == HALT, ("Unexpected halt at instruction", pc)
                stats["halt_routes"] += 1
                break
            assert x[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24), ("Invalid gate", q, pc)
            op, slot = ("+", q - 8) if q <= 15 else ("-", q - 17)
            r = SLOTS[slot]
            stats["gates"] += 1
            if pc == HALT or graph[pc][:2] != (op, r):
                # Extra zero-decrements are safe only on a known empty slot.
                assert op == "-" and r not in possible and slot < 7, (
                    "Unexpected operation", pc, q, op, r, sorted(possible))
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


def boot(table, size, entry_state=127):
    """Run from blank to the exact seven-register seed frame."""
    frame = {i - 49 for i in tape(598, [0, 0, 9, 0, 30, 0, 49], 443)}
    q = head = 0
    ones = set()
    for step in range(600001):
        if q == entry_state and head == -10 and ones == frame:
            return step
        if q == size or step == 600000:
            break
        write, shift, q = table[q, int(head in ones)]
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += shift
    raise ValueError("No exact boot frame within 600000 transitions")


def startup_word(rows):
    """Check the finite arithmetic side condition from Start133 and Ready133.

    After the seven-register boot, generation prepends ten batches to a
    saved stack. Installing W borrows one unit from the stack, so each
    retained item is seen incremented. Check the observed list directly
    without building the enormous nested pairing of the entire stack.
    """
    def pair(a, b):
        return (a + b) * (a + b + 1) // 2 + b

    def evaluate(row, a):
        env = dict(A=a, B=0, C=40-a, Z=0)
        stack = []
        for symbol in row:
            if symbol == "*":
                right = stack.pop()
                stack[-1] = 2 * pair(right, stack[-1])
            elif symbol == "+":
                stack[-1] += 1
            else:
                stack.append(env[symbol])
        value, = stack
        return value

    assert pair(5, pair(1, pair(1, 0))) == 49 and pair(6, pair(2, 0)) == 48
    header = 2 * pair(30, 0) + 1
    full = [header] + [evaluate(row, a) for a in range(9, -1, -1) for row in rows]
    # The last value is in T, the previous one is popped into the head.
    observed = [value + 1 for value in reversed(full[:-2])] + [6]
    assert len(observed) == 10 * len(rows) and 2 not in observed, "Unsafe startup word"
    return len(observed)


def program(rows):
    """Apply the shared 92-state controller changes to the arithmetic graph."""
    g = compile_rows(rows)
    assert g.pop(2) == ('-', 'T', (2, 3))
    assert g[0] == ('-', 'S', (1, 2))
    g[0] = ('-', 'S', (1, 3))
    assert g[9040] == ('-', 'O', (9041, 9044))
    assert g[9043] == ('-', 'T', (9044, 9051))
    assert g[9044] == ('-', 'C', (9043, 9046))
    assert g[9046] == ('-', 'B', (9047, 9048))
    assert g.pop(9047) == ('+', 'T', (6000,))
    assert g.pop(6000) == ('+', 'T', (9046,))
    assert g.pop(9048) == g[9043]
    assert 9045 not in g
    g[9040] = ('-', 'O', (9041, 9045))
    g[9045] = ('+', 'T', (9043,))
    g[9046] = ('-', 'B', (9044, 9043))
    return g


def pack(t):
    return ''.join(f"{q} {b} {w} {'L' if d == -1 else 'R'} {p}\n"
                   for (q, b), (w, d, p) in sorted(t.items())).encode('ascii')
