"""Compile an NF + AxCount decoder into a binary machine.

Adapted from BBOptimiser/layouts.py and NFTransfer/Base/check.py.
All paths are relative to this file. See SOURCES.md.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path

import verify

DATA = Path(__file__).resolve().parent / "BBOptimiser" / "data"
LEAVES = (69, 69, 61, 60, 62, 52)  # A, B, C, Z, star, plus
# Shared controller from NFTransfer, including the revised startup shortcut.
# Each triple gives the written bit, direction (-1 left, +1 right), and target.
COMMON = {
    (0, 1): (1, 1, 22), (36, 1): (0, -1, 23), (37, 1): (1, -1, 92),
    (52, 1): (1, 1, 38), (55, 1): (1, -1, 58), (57, 1): (1, -1, 92),
    (66, 0): (1, 1, 49), (75, 0): (0, 1, 0),
    (121, 0): (1, -1, 15), (121, 1): (1, -1, 125),
    (123, 1): (0, -1, 125), (125, 1): (0, -1, 9),
    (5, 1): (1, -1, 2),
}


def decode(line):
    tag, tree, *numbers = line.split()
    rows = tag.rstrip(",").split(",")
    assert len(rows) == 7
    cursor = 0

    def node(depth):
        nonlocal cursor
        assert cursor < len(tree) and depth <= 20
        token = tree[cursor]
        cursor += 1
        if token == "(":
            left, right = node(depth + 1), node(depth + 1)
            assert tree[cursor] == ")"
            cursor += 1
            return left + right
        assert token in "ABCZ*+"
        return token

    assert node(0) == "".join(rows) and cursor == len(tree)
    cost, root, head, reset, compare, *edges = map(int, numbers)
    # A negative compare field reserves one additional state.
    assert 38 <= cost <= 43 and len(edges) == 2 * (cost - int(compare < 0))
    limit = 6 + len(edges) // 2
    assert all(6 <= q < limit for q in (root, head, reset))
    assert compare == -1 or 6 <= compare < limit
    assert all(abs(q) < limit for q in edges)
    return rows, cost, root, head, reset, compare, edges


def assemble(line):
    rows, cost, root, head, reset, compare, edges = decode(line)
    source = (DATA / "axcount.tm").read_bytes()
    assert sha256(source).hexdigest() == "05322e5fe68f9d76c7db730903b9fc697b7c7095563be4130dc537b3c0e11bd9"
    old, previous_size, _ = verify.read_table(source)
    assert previous_size == 136
    old.update(COMMON)
    size = 92 + cost
    controller = (set(range(130)) - set(range(70, 111))) | {75, 76, 92}
    slots = sorted(set(range(size)) - controller)
    assert len(controller) == 92 and len(slots) == cost
    table = {(q, b): (w, d, size if t == previous_size else t)
             for (q, b), (w, d, t) in old.items() if q in controller}

    target = list(LEAVES) + slots
    table[117, 0] = (0, -1, target[root])
    table[63, 1] = (1, -1, target[head])
    table[61, 1] = (1, 1, target[reset])
    if compare >= 0:
        table[40, 0] = (0, -1, 120)
        table[120, 1] = (1, 1, target[compare])
    else:
        # Fallback comparator for other layouts from the same search.
        q = slots[-1]
        table[40, 0] = (0, -1, q)
        table[q, 0] = (0, -1, 120)
        table[q, 1] = (1, -1, 69)
        table[120, 1] = (1, -1, 62)

    plus = []
    for i, value in enumerate(edges):
        q, b = slots[i // 2], i % 2
        if value == 5 and b:
            table[q, b] = (0, -1, 9)
        elif value == 5:
            plus.append((q, b))
        else:
            table[q, b] = (b, 1 if value < 0 else -1, target[abs(value)])

    graph = verify.program(rows)
    masks = verify.masks(graph)
    # Resolve each zero-input successor by checking its actual callers.
    for choices in product((0, 1), repeat=len(plus)):
        for arc, choice in zip(plus, choices):
            table[arc] = (0, -1, 125) if choice else (1, 1, 53)
        try:
            _, stats = verify.closure(table, size, graph, masks)
            raw = verify.pack(table)
            rebuilt, n, _ = verify.read_table(raw)
            assert n == size and rebuilt == table
        except (AssertionError, KeyError):
            continue
        stats["states"] = size
        stats["successors"] = dict(zip(plus, choices))
        return raw, rows, stats
    raise ValueError("No successor assignment passes controller closure")
