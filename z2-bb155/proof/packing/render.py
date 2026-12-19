"""Reproduce the finite data for the Lean checker from the selected layout."""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
decoder = here.parent / 'decoder'
sys.path.insert(0, str(decoder))
from split_bound import verify
from bound import vertices, child, show
layout = decoder / 'selected.layout'
tree = layout.read_text().split()[1]
nodes = vertices(tree)
idx = {x:i for i,x in enumerate([*'ABCZ*+', *nodes])}
def label(x):
    return idx.get(x, len(idx))
def literal(xs):
    return '[' + ','.join(map(str,xs)) + ']'
def generate(pairs,allowed):
    header = (('Z',('C','*')),'+')
    root, = [x for x in nodes if show(x)==tree]
    slots = [[idx[x] for x,bs in nodes.items() if b in bs] for b in (1,0)]
    data = [(label(child(x,0)),label(child(x,1))) for x in idx]
    print("def children : Array (Nat × Nat) := #"+literal(data))
    print("def root : Nat :=",idx[root])
    print("def header : Nat :=",idx[header])
    print("def left : List Nat :=",literal(slots[0]))
    print("def right : List Nat :=",literal(slots[1]))
    print("def packing : List (Nat × Nat) :=",literal((idx[x],idx[y]) for x,y in pairs))
    print("def closedPairs : List (Nat × Nat) :=",literal((idx[x],idx[y]) for x,y in allowed))
    print("def cover : List Nat :=",literal(idx[x] for x,y in pairs))
if __name__ == '__main__':
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        pairs=verify(layout)
    generate(*pairs)
