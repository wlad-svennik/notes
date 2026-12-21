"""Record the Fusion 148 controller suffixes checked in pairs.cpp."""
from pathlib import Path
from check import read_table, compile_rows, masks, closure
table, size, _ = read_table(Path('machine.tm').read_bytes())
graph = compile_rows(Path('word.txt').read_text().split())
assert size == 148
def snapshot(q,j,bits):
    return q,j,''.join(map(str,bits))
routes = []
def record(before,after):
    q,j,word = before
    cells = list(map(int,word))
    while 0 <= j < 50 and q != size and (q,j) != (127,39):
        cells[j],shift,q = table[q,cells[j]]
        j += shift
    assert q != size and 0 <= j < 50
    routes.append((q,j,''.join(map(str,cells)),*after,0))
_,stats = closure(table,size,graph,masks(graph),(snapshot,record))
assert len(routes)==3168
with open('traces','w') as f:
    for route in routes:
        print(*route,file=f)
print(len(routes), 'checked controller routes after the dispatch scan')
