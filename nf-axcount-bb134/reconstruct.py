"""Rebuild the 134-state machine from its predecessor and a decoder layout.

Run with Python 3.11+. All paths are relative to this script.
The independent Lean proof reads the released file directly.
"""
from hashlib import sha256
from pathlib import Path
from controller import read_table, program, masks, closure, boot, data_cases, startup_word

ROOT = Path(__file__).resolve().parent
OLD = "70fa59a811cf45846712f32e20d1b293b067f101850f9c5e0aeda5e23ebd6f47"
NEW = "aecc2dc9e7d4bddfad9a2c591910fe7a171128ba46ebb2f8e86ed2e49ae3d840"


def reconstruct():
    old = (ROOT / "reference135.tm").read_bytes()
    assert sha256(old).hexdigest() == OLD
    base, states, _ = read_table(old)
    assert states == 135 and base[5, 1] == (1, -1, 2)
    tag, tree, *raw = (ROOT / "decoder.layout").read_text().split()
    rows = tag.rstrip(",").split(",")
    assert tree.replace("(", "").replace(")", "") == "".join(rows)
    assert (ROOT / "word.txt").read_bytes() == ("\n".join(rows) + "\n").encode()
    cost, root, header, reset, compare, *edges = map(int, raw)
    assert cost == 42 and len(edges) == 2 * cost
    # Retain all 92 common states and assign the decoder to the open labels.
    fixed = set(range(70)) | {75, 76, 92} | set(range(111, 130))
    size = len(fixed) + cost
    slots = sorted(set(range(size)) - fixed)
    table = {(q, b): (w, h, size if r == states else r)
             for (q, b), (w, h, r) in base.items() if q in fixed}
    # Entries for A, B, C, Z, *, +. The preceding tape bit distinguishes A and B.
    labels = [69, 69, 61, 60, 62, 52] + slots
    table[117, 0] = 0, -1, labels[root]
    table[63, 1] = 1, -1, labels[header]
    table[61, 1] = 1, 1, labels[reset]
    # Share an existing fork with the B* comparison prelude.
    assert compare >= 6
    table[40, 0] = 0, -1, 120
    table[120, 1] = 1, 1, labels[compare]
    special = []
    for i, child in enumerate(edges):
        q, b = slots[i // 2], i % 2
        if child == 5:
            if b:
                action = 0, -1, 9
            else:
                special.append(q)
                action = (0, -1, 125) if q == 86 else (1, 1, 53)
        else:
            action = b, 1 if child < 0 else -1, labels[abs(child)]
        table[q, b] = action
    assert special == [72, 86, 96]
    return rows, "".join(f"{q} {b} {w} {'R' if h == 1 else 'L'} {r}\n"
                         for (q, b), (w, h, r) in sorted(table.items())).encode()


if __name__ == "__main__":
    rows, blob = reconstruct()
    assert blob == (ROOT / "machine.tm").read_bytes() == (ROOT / "proof/machine.tm").read_bytes()
    assert sha256(blob).hexdigest() == NEW
    t, n, _ = read_table(blob)
    assert n == 134
    assert boot(t, n) == 385830
    assert startup_word(rows) == 70
    g = program(rows)
    _, counts = closure(t, n, g, masks(g))
    assert counts["instructions"] == 1883
    print("Identical 134-state table", NEW)
    print("Controller", counts)
    print("Unary register test cases", data_cases(t, n))
