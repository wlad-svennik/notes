"""Check the actual two-way routes. No upper bound on possible matches is assumed."""
from collections import Counter
from pathlib import Path
from bound import vertices, show

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

def verify(filename):
    tag, tree, *values = Path(filename).read_text().split()
    cost, root, head, reset, comparison, *wires = map(int, values)
    assert comparison == -1
    size = cost - 1
    assert len(wires) == 2*size
    slots, states, histories = {}, {}, {}
    lengths = Counter()
    def follow(start, path, j, record=False):
        i, q, low = j, start, j
        trace = []
        for _ in range(100):
            if j == len(path):
                if record:
                    lengths[i-low] += 1
                    histories.setdefault((start, int(path[i])), []).append((path, q, i-low, trace))
                return q
            assert 0 <= j < len(path)
            low = min(low, j)
            bit = int(path[j])
            trace.append((q, bit, j-i))
            if q == 2 and bit:
                q,j = reset,j-1
            else:
                assert 6 <= q < 6 + size
                target = wires[2*(q-6)+bit]
                q,j = abs(target),j+(-1 if target < 0 else 1)
        raise ValueError('Route did not terminate on ' + path)

    def visit(stream, q, path):
        c = next(stream)
        if c != '(':
            assert 0 <= q < 6 and 'ABCZ*+'[q] == c
            return c
        assert 6 <= q < 6 + size
        sub = tuple(visit(stream,follow(q,path+b,len(path),True),path+b) for b in '10')
        assert next(stream) == ')'
        last = int(path[-1])
        assert slots.setdefault((last,sub),q) == q
        assert states.setdefault(q,{}).setdefault(last,sub) == sub
        return sub

    for expr, state, path in [(tree, root, '10010'), ('(Z(C(*+)))', head, '10101')]:
        assert show(visit(iter(expr),state,path)) == expr
    assert follow(reset,'0000',3) == 4 and follow(reset,'11',0) == 3
    assert set(slots) == {(b,t) for t,bits in vertices(tree).items() for b in bits}
    assert len(states) == size
    old = Counter(bit for bit,sub in slots)
    pairs = [q for q,z in states.items() if len(z)==2]
    assert old[0]+old[1]-len(pairs)==size
    print(old[1], 'left slots,',old[0], 'right slots,',len(pairs),'shared states')
    print('Maximum lookback and branch counts', sorted(lengths.items()))
    for (q,b),paths in sorted(histories.items()):
        if max(row[2] for row in paths) >= 2:
            print('Lookback on', q, b, sorted(set((word[-4:],out) for word,out,_,_ in paths)))
    print(size,'decoder states including reset, plus one comparison state.')
    return histories,states
if __name__ == '__main__':
    verify(Path('selected.layout'))
