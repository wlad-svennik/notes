"""Recheck the predecessor and compare exact row lengths and controller costs."""
from pathlib import Path
from check import read_table, compile_rows, closure, masks
from crosscheck import load, boot

def audit(machine, program):
    blob = Path(machine).read_bytes()
    rows = Path(program).read_text().splitlines()
    table, n, _ = read_table(blob)
    steps = boot(load(blob), 500000)
    graph = compile_rows(rows)
    _, counts = closure(table, n, graph, masks(graph))
    print(n, "states", len(rows), "rows", sum(map(len, rows)), "symbols",
          counts['instructions'], "instructions", counts['phases'], "paths")
    return rows, (n, sum(map(len, rows)), counts['instructions'], counts['phases'], steps)

old, a = audit('ZF_Fusion_157.tm', 'word157.txt')
new, b = audit('machine.tm', 'word.txt')
print("Startup counts", a[-1], b[-1])
assert a == (157, 183, 2477, 3637, 434494)
assert b == (150, 158, 2207, 3242, 432506)
assert len(new) == len(old) == 9
for i, j in enumerate((7, 1, 2, 3, 4, 5, 6, 0, 8)):
    if new[i] != old[j]:
        print('Old row', j+1, 'to new row', i+1, 'symbols', len(old[j]), 'to', len(new[i]))
    else:
        assert i in [1,2,3,4,6,7]
assert [len(old[j])-len(new[i]) for i,j in enumerate((7,1,2,3,4,5,6,0,8))] == [13,0,0,0,0,13,0,0,-1]
