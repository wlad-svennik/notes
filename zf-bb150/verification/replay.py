"""Exact forward assembly and closure check for the 158-letter ZF program."""
from hashlib import sha256
from pathlib import Path

from assemble import build, encode
from check import (closure, compile_rows, data_cases, engine, masks,
                   read_table, startup)
from formulas import word


def main():
    db = [list(enumerate(line.split()))
          for line in Path('search/expswap').read_text().splitlines()]
    layout = Path('selected.layout').read_text()
    table, rows = build(layout, db)
    # Same Turing-machine interface for the operand and cursor as in Fusion 157.
    table.update({(67, 0): (1, -1, 10), (67, 1): (0, -1, 66),
                  (66, 1): (1, 1, 58)})
    raw = Path('machine.tm').read_bytes()
    assert encode(table) == raw
    assert rows == word
    assert ('\n'.join(rows) + '\n').encode('ascii') == Path('word.txt').read_bytes()
    assert list(map(len, rows)) == [42, 13, 15, 11, 16, 13, 9, 23, 16]
    assert sum(map(len, rows)) == 158
    table, size, _ = read_table(raw)
    assert size == 150 and len(table) == 300
    print('Literal table', sha256(raw).hexdigest())
    print('States', size, 'halt transition', (44, 0), table[44, 0])
    print('Startup', startup(table, size))
    print('Local rewrites', engine(table))
    print('Register tests', data_cases(table, size))
    graph = compile_rows(rows)
    digits, stats = closure(table, size, graph, masks(graph))
    assert stats == dict(phases=3242, gates=3278, return_25=2207, return_26=1034,
                         longest_phase=351, dummy_L=32, dummy_C=2, dummy_O=3,
                         halt_routes=1, instructions=2207)
    print('Controller', stats)
    assert len(digits) == 2207
    print('Both literal inputs regenerated and checked.')


if __name__ == '__main__':
    main()
