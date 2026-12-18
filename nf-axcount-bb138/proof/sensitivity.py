#!/usr/bin/env python3
"""Optional one-entry sensitivity test for the NF+AxCount checker.

Run beside standalone.py, machine.tm and word.txt. For each state and read
symbol, separately flip the write bit, reverse direction, and increment
the target state modulo N+1. This is a fault-injection test, not an
exhaustive search over possible tables or a lower bound on state count.
"""
from collections import Counter
from pathlib import Path

from standalone import compile_rows, masks, closure, read_table, engine, startup, data_cases


def main():
    root = Path(__file__).resolve().parent
    table, size, _ = read_table((root / "machine.tm").read_bytes())
    rows = (root / "word.txt").read_text(encoding="ascii").splitlines()
    graph = compile_rows(rows)
    allowed = masks(graph)
    expected, _ = closure(table, size, graph, allowed)
    engine(table)
    startup(table, size)
    data_cases(table, size)
    rejected = Counter()
    for key, (w, d, q) in table.items():
        tests = [
            ("write", (1 - w, d, q)),
            ("direction", (w, -d, q)),
            ("target", (w, d, (q + 1) % (size + 1))),
        ]
        for name, change in tests:
            changed = table | {key: change}
            try:
                stage = "unique terminal transition"
                assert changed[44, 0] == (0, -1, size)
                assert sum(value[2] == size for value in changed.values()) == 1
                stage = "engine"
                engine(changed)
                stage = "controller"
                digits, _ = closure(changed, size, graph, allowed)
                assert digits == expected
                stage = "startup"
                startup(changed, size)
                stage = "data cases"
                data_cases(changed, size)
            except (AssertionError, KeyError):
                rejected[stage] += 1
            else:
                raise AssertionError(("survived", key, name))
    assert sum(rejected.values()) == 6 * size
    print("Mutations rejected", sum(rejected.values()))
    print("First detected by", dict(rejected))


if __name__ == "__main__":
    main()
