"""Count program and header branches of the selected 342-header Fusion layout."""
from collections import Counter, defaultdict
from pathlib import Path
import sys


def measure(layout):
    _, tree, *numbers = Path(layout).read_text().split()
    count, entry, header, reset, comparison, *values = map(int, numbers)
    edges = dict(enumerate(zip(values[::2], values[1::2]), start=6))
    assert len(values) == 2 * len(edges)
    assert count == len(edges) + int(comparison < 0)
    positions = defaultdict(set)
    distances = Counter()

    def visit(term, start, state, history, depth, arrival):
        if term[start] != '(':
            assert 0 <= state < 6 and 'ABCZ*+'[state] == term[start]
            return start + 1
        end = start + 1
        for bit in (1, 0):
            word = history | (bit << depth)
            current = state
            pos = earliest = depth
            for _ in range(64):
                if pos == depth + 1:
                    break
                assert pos >= 0
                symbol = (word >> pos) & 1
                if current == 2 and symbol:
                    target = -reset
                else:
                    target = edges[current][symbol]
                current = abs(target)
                pos += -1 if target < 0 else 1
                earliest = min(earliest, pos)
            assert pos == depth + 1
            distances[depth - earliest] += 1
            end = visit(term, end, current, word, pos, bit)
        assert term[end] == ')'
        positions[term[start:end + 1], arrival].add(state)
        return end + 1

    assert visit(tree, 0, entry, 9, 5, 0) == len(tree)
    header_tree = '(Z((C*)+))'
    assert visit(header_tree, 0, header, 21, 5, 1) == len(header_tree)
    assert all(len(labels) == 1 for labels in positions.values())
    assert set.union(*positions.values()) == set(edges)
    print('Distinct forks', len({t for t, bit in positions}))
    print('Distinct fork and arrival-bit pairs', len(positions))
    print('Decoder states', len(edges))
    print('Additional comparison states', int(comparison < 0))
    print('Expanded branches', sum(distances.values()))
    for d, n in sorted(distances.items()):
        print(f'Branches looking back {d} positions', n)


if __name__ == '__main__':
    measure(sys.argv[1] if len(sys.argv) > 1 else 'machine/layout.txt')
