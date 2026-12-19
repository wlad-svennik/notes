"""Emit a finite register graph for flexible control-digit searches."""
from pathlib import Path
import sys
base = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'decoder'))
from check import ENTRY,HALT,SLOTS,compile_rows,masks,window,INITIAL,read_table
source=base/'source'
data=(source/'machine.tm').read_bytes()
_,n,_=read_table(data)
assert n==159
rows=(source/'word.txt').read_text().split()
graph=compile_rows(rows); upper=masks(graph)
key=dict(zip(graph,range(len(graph))))
def mask(t):return sum(1<<SLOTS.index(j) for j in t)
def digits(code):return sum(bit<<i for i,bit in enumerate(window(code)))
if sys.argv[1:] == ["--comparison"]:
    assert b"40 0 0 L 158\n" in data and b"120 1 1 L 62\n" in data
    data = data.replace(b"40 0 0 L 158\n", b"40 0 0 L 120\n").replace(
        b"120 1 1 L 62\n", b"120 1 1 R 158\n")
if sys.argv[1:] == ["--trial"]:
    data = b"".join(data.splitlines(keepends=True)[:-2])
    for old,new in [(b"40 0 0 L 158",b"40 0 0 L 120"), (b"120 1 1 L 62",b"120 1 1 L 133"),
                    (b"127 0 1 L 120",b"127 0 1 L 69"), (b"44 0 0 L 159",b"44 0 0 L 158")]:
        assert old + b"\n" in data
        data=data.replace(old+b"\n",new+b"\n")
    _,n,_=read_table(data)
    assert n==158
print(data.decode(), end="")
print(len(key),key[ENTRY],key[HALT],mask(INITIAL),digits(598))
for pc,ins in graph.items():
    if pc==HALT:
        print(n,0,-1,-1)
    else:
        op,r,to=ins
        q=SLOTS.index(r)+(8 if op=='+' else 17)
        print(q,mask(upper[pc]),key[to[0]],key[to[1]] if len(to)>1 else -1)
