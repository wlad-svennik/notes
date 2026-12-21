"""Exact forward assembly and closure check for the 133-letter PA program."""
from hashlib import sha256
from pathlib import Path

from assemble import build, encode
from check import (closure, compile_rows, data_cases, engine, masks,
                   read_table, startup)
from rows import word


def main():
    db = [list(enumerate(line.split()))
          for line in Path('choices2').read_text().splitlines()]
    layout = Path('selected.layout').read_text()
    table, rows = build(layout, db)
    # Same Turing-machine interface for the operand and cursor as in Fusion 157.
    table.update({(67, 0): (1, -1, 10), (67, 1): (0, -1, 66),
                  (66, 1): (1, 1, 58)})
    raw = Path('machine.tm').read_bytes()
    assert encode(table) == raw
    assert rows == word
    assert ('\n'.join(rows) + '\n').encode('ascii') == Path('word.txt').read_bytes()
    assert list(map(len, rows)) == [15, 11, 16, 23, 16, 23, 13, 16]
    assert sum(map(len, rows)) == 133
    table, size, _ = read_table(raw)
    assert size == 144 and len(table) == 288
    print('Literal table', sha256(raw).hexdigest())
    print('States', size, 'halt transition', (44, 0), table[44, 0])
    print('Startup', startup(table, size))
    print('Local rewrites', engine(table))
    print('Register tests', data_cases(table, size))
    graph = compile_rows(rows)
    digits, stats = closure(table, size, graph, masks(graph))
    assert stats["instructions"] == 1928 and stats["phases"] == 2833
    print('Controller', stats)
    assert len(digits) == 1928
    print('Both literal inputs regenerated and checked.')


if __name__ == '__main__':
    main()
