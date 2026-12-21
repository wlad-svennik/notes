"""Check the physical wiring and the ordinary and recursive sharing criteria."""
from pathlib import Path
from bound import child, show, vertices

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def verify(filename):
    tag, tree, *s = Path(filename).read_text().split()
    cost, root, head, reset, comparison, *trans = map(int, s)
    assert comparison == -1
    cost -= int(comparison < 0) # a separate state implements comparison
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
    # Alternating paths from unmatched left vertices give a minimum cover.
    adj = {x:[y for a,y in allowed if x==a] for x in left}
    mt = {}
    def augment(x, seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in mt or augment(mt[y], seen):
                mt[y]=x
                return True
        return False
    for x in left:
        augment(x, set())
    reach = set(left)-set(mt.values())
    while True:
        touched = {y for x in reach for y in adj[x]}
        newly = {mt[y] for y in touched}-reach
        if not newly: break
        reach |= newly
    cover = {(1,x) for x in left if x not in reach} | {(0,y) for y in touched}
    assert len(cover)==len(mt)
    print("Slots, maximum matching, table cost", len(left),len(right),len(mt),cost)
    assert all((1,x) in cover or (0,y) in cover for x,y in allowed)
    floor = len(left)+len(right)-len(cover)
    assert floor <= cost
    print("Relaxed bound on decoder states",floor)
    floor = cost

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
    for expr, q, path in [(tree, root, '10010'), ('(Z(C(*+)))', head, '10101')]:
        assert show(trace(iter(expr),q,path)) == expr
    assert follow(reset,'0000',3) == 4 and follow(reset,'11',0) == 3
    assert set(slots) == {(b,x) for x,bits in incoming.items() for b in bits}
    assert len(states) == floor
    pairs = [(z[1],z[0]) for z in states.values() if len(z) == 2]
    assert all(pair in allowed for pair in pairs)
    print(len(set(pairs)-set(edges)), "pairs using recursive relays")
    assert len(pairs) <= len(cover)
    print(f'{len(left)} left slots, {len(right)} right slots, {len(edges)} direct pairs, {len(allowed)} with recursive relays')
    print(f'{len(pairs)} disjoint pairs in the layout, {len(cover)} vertices covering every edge')
    print(f'{floor} decoder states including reset, plus one comparison state.')
    print('Cover', *sorted(str(k)+'/'+show(x) for k,x in cover))

    return pairs, sorted(allowed,key=lambda e:(show(e[0]),show(e[1])))

if __name__ == '__main__':
    verify(Path(__file__).with_name('selected.layout'))
