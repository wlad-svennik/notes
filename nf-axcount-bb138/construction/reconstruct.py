#!/usr/bin/env python3
"""Build a 138-state blank NF+AxCount machine from NF131.tm and grammar.txt.

Adapted from the NFCS148 constructor for the seven-row counting program.

Run with Python 3.9 or newer. The output table is built before machine.tm
is opened. Use the optional positional argument to write a fresh copy.
"""
import argparse
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / "proof"
SOURCE = "638d3092dc6c8b0f244e7a9da0cb236d8f4b26f6f8e09b187aab692bfbed38db"
WORD = "af6b8de242637a65b91bc2ee689142c94a9d5e63db315d63328e88586191e936"
RESULT = "424aea7979e6a7f486dce6462011095a13db30d083f1963823646a4a9f52e822"
OLD = sorted(set(range(70, 112)) - {75, 76, 92, 93})
# Distinct logical terminals. NF131 uses state 69 for both A and B.
TERMINAL = {"A": -76, "B": -69, "C": -61, "Z": -60, "*": -62, "+": -52}


def parse_grammar(text, word):
    """Regenerate the numbered nodes and all paths, then check the joins."""
    tree, counts, interface, *data = text.splitlines()
    n, k, root = map(int, counts.split())
    header, reserved, reset, start = map(int, interface.split())
    assert (n - k, reserved) == (45, -1) and len(data) == n + k
    assert 0 <= reset < n and 0 <= start < n
    nodes, ids = [], {}

    def parse(expression, prefix):
        stream = iter(expression)
        leaves = []

        def read(path):
            token = next(stream)
            if token in TERMINAL:
                if token in "AB":
                    assert path[-1] == ("0" if token == "A" else "1")
                leaves.append((path, token))
                return TERMINAL[token]
            assert token == "("
            left, right = read(path + "1"), read(path + "0")
            assert next(stream) == ")"
            # The stored side is 0 on entry from a left (1) branch.
            node = (1 - int(path[-1]), left, right)
            if node not in ids:
                ids[node] = len(nodes)
                nodes.append(node)
            return ids[node]

        node = read(prefix)
        assert next(stream, None) is None
        return node, leaves

    root_id, program = parse(tree, "0")
    header_id, auxiliary = parse("((Z(C*))+)", "1")
    assert (root_id, header_id) == (root, header)
    assert nodes == [tuple(map(int, row.split())) for row in data[:n]]
    assert sha256(word).hexdigest() == WORD
    rows = word.decode("ascii").splitlines()
    assert list(map(len, rows)) == [46, 12, 10, 15, 20, 13, 14]
    assert "".join(rows) == "".join(token for path, token in program)

    joins = []
    used = set()
    for row in data[n:]:
        a, b, left, right = map(int, row.split())
        assert 0 <= a < n and 0 <= b < n
        assert (nodes[a][0], nodes[b][0]) == (0, 1)
        assert not used.intersection((a, b))
        used.update((a, b))
        for i, relay in enumerate((left, right), 1):
            assert -1 <= relay < n
            if relay == -1:
                assert nodes[a][i] == nodes[b][i]
        joins.append((a, b, left, right))
    return nodes, joins, (root, header, reset, start), program, auxiliary


def physical(terminal):
    assert terminal in TERMINAL.values()
    return 69 if terminal == TERMINAL["A"] else -terminal


def construct(base, nodes, joins, entries):
    assert sha256(base).hexdigest() == SOURCE
    table = {}
    for line in base.decode("ascii").splitlines():
        q, bit, write, move, target = line.split()
        if int(q) not in OLD:
            table[int(q), int(bit)] = int(write), move, int(target)
    assert len(table) == 2 * (131 - len(OLD))
    alias = {b: a for a, b, left, right in joins}
    routes = {a: (left, right) for a, b, left, right in joins}
    kept = [i for i in range(len(nodes)) if i not in alias]
    size = 131 - len(OLD) + len(kept)
    slots = OLD + list(range(131, size))
    assert len(slots) == len(kept) == 45 and size == 138
    label = dict(zip(kept, slots))

    def tag(i):
        return physical(i) if i < 0 else label[alias.get(i, i)]

    for node, q in label.items():
        for bit in (1, 0):
            relay = routes.get(node, (-1, -1))[1 - bit]
            if relay == -1:
                table[q, bit] = bit, "L", tag(nodes[node][2 - bit])
            else:
                table[q, bit] = bit, "R", tag(relay)

    root, header, reset, start = entries
    table[117, 0] = 0, "L", tag(root)
    table[63, 1] = 1, "L", tag(header)
    table[61, 1] = 1, "R", tag(reset)
    table[120, 1] = 1, "R", tag(start)
    table[44, 0] = 0, "L", size
    return table, size


def check_paths(table, program, auxiliary):
    # A left move advances the index because the bits are in reading order.
    def follow(q, bits, i, target, end):
        seen = set()
        while (q, i) != (target, end):
            assert 0 <= i < len(bits), (q, i, bits)
            assert (q, i) not in seen, ("relay loop", q, i, bits)
            seen.add((q, i))
            bit = int(bits[i])
            write, move, q = table[q, bit]
            assert write == bit
            i += 1 if move == "L" else -1

    for q, leaves in [(117, program), (63, auxiliary)]:
        for path, token in leaves:
            if token == "+":
                assert path.endswith("0")
            follow(q, path, 0, physical(TERMINAL[token]), len(path))
    follow(61, "01", 1, 62, 1)
    follow(61, "11", 1, 60, 2)
    follow(120, "0010011", 5, 69, 7)
    follow(120, "0010010", 5, 62, 7)
    # The startup path also passes through the reset entry 61 on 1.
    follow(120, "0001111", 5, 61, 6)
    follow(120, "0001111", 5, 60, 7)


def check_table(table, size):
    assert set(table) == {(q, bit) for q in range(size) for bit in (0, 1)}
    assert [k for k, v in table.items() if v[2] == size] == [(44, 0)]
    assert all(w in (0, 1) and d in ("L", "R") and 0 <= p <= size
               for w, d, p in table.values())
    todo, seen = [0], set()
    while todo:
        q = todo.pop()
        if q in seen or q == size:
            continue
        seen.add(q)
        todo.extend(table[q, bit][2] for bit in (0, 1))
    assert seen == set(range(size))
    return "".join(f"{q} {b} {w} {d} {p}\n"
                   for (q, b), (w, d, p) in sorted(table.items())).encode("ascii")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", help="write a verified new file")
    parser.add_argument("--word", type=Path, default=PROOF / "word.txt")
    parser.add_argument("--machine", type=Path, default=PROOF / "machine.tm")
    parser.add_argument("--base", type=Path, default=HERE / "NF131.tm")
    parser.add_argument("--grammar", type=Path, default=HERE / "grammar.txt")
    args = parser.parse_args()
    grammar = args.grammar.read_text(encoding="ascii")
    nodes, joins, entries, program, auxiliary = parse_grammar(grammar, args.word.read_bytes())
    table, size = construct(args.base.read_bytes(), nodes, joins, entries)
    check_paths(table, program, auxiliary)
    result = check_table(table, size)
    digest = sha256(result).hexdigest()
    assert digest == RESULT
    assert result == args.machine.read_bytes()
    if args.output:
        with args.output.open("xb") as f:
            f.write(result)
    print(f"NF131 - {len(OLD)} + {len(nodes)} - {len(joins)} = {size} working states")
    print(f"Checked {len(program)} program leaves and {len(auxiliary) + 5} auxiliary paths.")
    print("Reconstruction matches machine.tm byte for byte.")
    print("SHA-256", digest)


if __name__ == "__main__":
    main()
