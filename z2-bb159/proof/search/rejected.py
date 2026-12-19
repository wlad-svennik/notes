"""A 158-state controller that never finishes initialization."""
from pathlib import Path
import sys
base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base / 'decoder'))
from check import read_table, compile_rows, masks, closure, data_cases, engine
import os
os.chdir(base / "decoder")
from assemble import encode

t, n, _ = read_table((base / 'source/machine.tm').read_bytes())
assert n == 159
del t[158,0], t[158,1]
t[40,0] = 0,-1,120
t[120,1] = 1,-1,133
t[127,0] = 1,-1,69
t[44,0] = 0,-1,158
t, n, _ = read_table(encode(t))
assert n == 158
graph = compile_rows((base / 'source/word.txt').read_text().split())
_, stats = closure(t, n, graph, masks(graph))
print('Initialized controller', stats)
print('Register tests',engine(t),data_cases(t,n))

def advance(q, h, marks, count, boundary=None):
    for _ in range(count):
        if boundary is not None:
            assert h <= boundary  # Nothing to the right can affect this block.
        a, d, q = t[q, int(h in marks)]
        (marks.add if a else marks.discard)(h)
        h += d
    return q, h, marks

q,h,m = advance(0,0,set(),49)
assert q == 127 and h == -13 and min(m) > h
print('After 49 steps, state 127 at -13 with every cell at or left of the head blank.')
q,h,m = advance(127,0,set(),22,boundary=0)
assert q == 127 and h == -10 and min(m) > h
print('After 22 more steps, the same invariant holds ten cells to the left.')
print('No cell right of the starting head position is read in the block.')
print('The trial never leaves this repeating sequence to begin the proof search.')
