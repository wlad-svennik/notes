"""Build the exact table from a saved tree, then independently check it."""
import hashlib
from pathlib import Path
from assemble import build, encode
from check import (read_table, compile_rows, masks, closure,
                   engine, data_cases, startup)

from rules import rules
from layout_trace import inspect

# Three edits to the pairing loop of the NF130 template.
PATCH = {(67, 0): (1, -1, 10), (67, 1): (0, -1, 66), (66, 1): (1, 1, 58)}

def main():
    options = [list(enumerate(r.split())) for r in Path("options.txt").read_text().splitlines()]
    layout = Path("selected.layout").read_text()
    tags = [tuple(map(int, t.split("."))) for t in layout.split()[0].strip(",").split(",")]
    assert sorted(i for i, j in tags) == list(range(len(options)))
    assert tags[-1][0] == len(options)-1
    assert all(0 <= j < len(options[i]) for i,j in tags)
    table, rows = build(layout, options)
    assert rows == list(rules.values()) and sum(map(len, rows)) == 292
    table.update(PATCH)
    encoded = encode(table)
    assert ("\n".join(rows)+"\n").encode() == Path("../source/word.txt").read_bytes()
    assert encoded == Path("../source/machine.tm").read_bytes()
    t, size, _ = read_table(encoded)
    assert t == table and size == 175
    print("Exact word and table match,", size, "states,", len(t), "transitions.")
    print("SHA-256", hashlib.sha256(encoded).hexdigest())
    print("Startup", startup(t, size))
    print("Register tests", engine(t), data_cases(t, size))
    graph = compile_rows(rows)
    _, stats = closure(t, size, graph, masks(graph))
    print("Controller", stats)
    assert int(layout.split()[2]) == 82 and int(layout.split()[6]) == -1
    assert inspect("selected") == 82
    print("Replay passed.")

if __name__ == "__main__":
    main()
