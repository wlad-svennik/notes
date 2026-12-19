"""Recheck only the physical layout of the rejected trial. No table is published."""
from pathlib import Path
import os
import sys

here = Path(__file__).resolve().parent
os.chdir(here.parent / "decoder")
sys.path.insert(0, str(Path.cwd()))
from assemble import build, encode
from check import read_table, startup, compile_rows, masks, closure
from replay import PATCH
from rules import a, b, c, zero, one, app, eq, pair, H, W, D, R, rules

options = [list(enumerate(r.split())) for r in (here / "rejected.options").read_text().splitlines()]
table, rows = build((here / "rejected.layout").read_text(), options)
# The trial reuses the graph tag for Q. Compare the actual program
# with the main one after changing those three schemata and the order.
expected = dict(rules)
expected["D"] = eq(c, app(R(one), pair(c,a)))
expected["J"] = eq(H(app(a,pair(c,W(a,c)))), app(R(a),c))
expected["M"] = eq(D(app(R(a),c),H(zero),app(a,pair(c,b))), zero)
assert rows == [expected[k] for k in "LHBMGFDKJP"]
table.update(PATCH)
t, size, _ = read_table(encode(table))
assert t == table and size == 159
print("Rejected trial. Physical layout only,", size, "states.")
print(*rows, sep="\n")
print("Startup", startup(t, size))
graph = compile_rows(rows)
_, stats = closure(t, size, graph, masks(graph))
print("Controller", stats)
