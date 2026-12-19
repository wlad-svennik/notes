"""Check the decoder bound while allowing mixed-entry forks to split.

Run beside bound.py and selected.layout with assertions enabled. A slot is
a pair (incoming bit, subtree). Every slot has one physical state. A state
can hold two slots only for opposite bits and compatible children. Unlike
the ordinary bound this allows two different states to implement the same
subtree when entered from different sides. The underlying tree, the relay
criterion, and the comparison rule are still fixed.
"""
from pathlib import Path
from bound import child, direct_comparison, show, vertices

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def verify(filename):
    tag, tree, *s = Path(filename).read_text().split()
    cost, root, head, reset, comparison, *trans = map(int, s)
    assert comparison < 0 and not direct_comparison(tree)
    assert len(trans) == 2*(cost-1)
    incoming = vertices(tree)
    left = [x for x in incoming if 1 in incoming[x]]
    right = [y for y in incoming if 0 in incoming[y]]
    def compatible(x, y, k):
        return x[k] == y[k] or any(
            a != x and b != y and child(a,k) == x[k] and child(b,k) == y[k]
            for a,b in incoming)
    edges = [(x,y) for x in left for y in right if
             compatible(x,y,0) and compatible(x,y,1)]
    # For this layout, the nonisolated vertices on the left form a
    # minimum cover. The saved assignment below witnesses its sharpness.
    cover = {(1,x) for x,y in edges}
    assert all((1,x) in cover or (0,y) in cover for x,y in edges)
    floor = len(left)+len(right)-len(cover)
    assert floor == cost-1

    slots, states = {}, {}
    def follow(q, path, j):
        for _ in range(60):
            if j == len(path):
                return q
            assert 0 <= j < len(path)
            bit = int(path[j])
            if q == 2 and bit:
                q, j = reset, j-1
            else:
                assert 6 <= q < 6+floor
                target = trans[2*(q-6)+bit]
                q, j = abs(target), j+(-1 if target < 0 else 1)
        raise ValueError(path)
    def trace(stream, q, path):
        c = next(stream)
        if c != '(':
            assert 'ABCZ*+'[q] == c
            return c
        assert 6 <= q < 6+floor
        x = tuple(trace(stream,follow(q,path+b,len(path)),path+b) for b in '10')
        assert next(stream) == ')'
        bit = int(path[-1])
        assert slots.setdefault((bit,x),q) == q
        assert states.setdefault(q,{}).setdefault(bit,x) == x
        return x
    for expr, q, path in [(tree, root, '0'), ('((Z(C*))+)', head, '1')]:
        assert show(trace(iter(expr),q,path)) == expr
    assert follow(reset,'0',0) == 4 and follow(reset,'11',0) == 3
    assert set(slots) == {(b,x) for x,bits in incoming.items() for b in bits}
    assert len(states) == floor
    pairs = [(z[1],z[0]) for z in states.values() if len(z) == 2]
    assert all(pair in edges for pair in pairs)
    assert len(pairs) == len(cover)
    print(f'{len(left)} left slots, {len(right)} right slots, {len(edges)} eligible pairs')
    print(f'{len(pairs)} disjoint pairs in the layout, {len(cover)} vertices covering every edge')
    print(f'{floor} tree states plus 1 comparison state gives {cost} decoder states.')
    print('Cover on side 1', *sorted(show(x) for _,x in cover))

    return pairs

if __name__ == '__main__':
    verify(Path(__file__).with_name('selected.layout'))
