"""Check the physical wiring and the ordinary and recursive sharing criteria."""
from pathlib import Path
from bound import child, show, vertices

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def verify(filename):
    tag, tree, *s = Path(filename).read_text().split()
    cost, root, head, reset, comparison, *trans = map(int, s)
    assert comparison >= 0
    assert len(trans) == 2*(cost)
    incoming = vertices(tree)
    left = [x for x in incoming if 1 in incoming[x]]
    right = [y for y in incoming if 0 in incoming[y]]
    def compatible(x, y, k):
        return x[k] == y[k] or any(
            a != x and b != y and child(a,k) == x[k] and child(b,k) == y[k]
            for a,b in incoming)
    edges = [(x,y) for x in left for y in right if
             compatible(x,y,0) and compatible(x,y,1)]
    # A shared relay can provide children from different interpretations.
    # Allow either orientation and overapproximate by forgetting caller history.
    allowed=set(edges)
    while True:
        aux=set(incoming)
        for x,y in allowed:
            aux.update([(x[0],y[1]),(y[0],x[1])])
        def branch(x,y,k):
            return x[k] == y[k] or any(
                a != x and b != y and child(a,k)==x[k] and child(b,k)==y[k]
                for a,b in aux)
        more={(x,y) for x in left for y in right if branch(x,y,0) and branch(x,y,1)}
        assert allowed <= more
        if more==allowed: break
        allowed=more
    # For this layout, the nonisolated vertices on the left form a
    # minimum cover. The saved assignment below witnesses its sharpness.
    cover = {(1,x) for x,y in allowed}
    assert all((1,x) in cover or (0,y) in cover for x,y in allowed)
    floor = len(left)+len(right)-len(cover)
    assert floor == cost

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
    assert follow(reset,'0000',3) == 4 and follow(reset,'11',0) == 3
    assert set(slots) == {(b,x) for x,bits in incoming.items() for b in bits}
    assert len(states) == floor
    pairs = [(z[1],z[0]) for z in states.values() if len(z) == 2]
    assert all(pair in edges for pair in pairs)
    assert len(pairs) == len(cover)
    print(f'{len(left)} left slots, {len(right)} right slots, {len(edges)} direct pairs, {len(allowed)} with recursive relays')
    print(f'{len(pairs)} disjoint pairs in the layout, {len(cover)} vertices covering every edge')
    print(f'{floor} decoder states including comparison and reset.')
    print('Cover on side 1', *sorted(show(x) for _,x in cover))

    return pairs, sorted(allowed,key=lambda e:(show(e[0]),show(e[1])))

if __name__ == '__main__':
    verify(Path(__file__).with_name('selected.layout'))
