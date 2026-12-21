#!/usr/bin/env python3
"""Deliberately break in-memory copies of a machine and its eight rows."""
import sys
from pathlib import Path

import crosscheck as c


def reject(label, procedure, *args):
    try:
        procedure(*args)
    except ValueError as e:
        print(f'{label} rejected ({e})')
        return
    raise RuntimeError(f'false acceptance of {label}')


def main(machine, word, reference):
    table = c.load(Path(machine).read_bytes())
    rows = Path(word).read_text(encoding='ascii').splitlines()
    original = Path(reference).read_bytes()
    c.check_engine(table, original)
    c.boot(table, 600000)
    c.check_prelude(rows)
    c.explore(table, rows)

    def flipped(q, b):
        copy = table[:]
        w, move, dest = copy[2*q+b]
        copy[2*q+b] = (1-w, move, dest)
        return copy

    reject('engine write at 6/1', c.check_engine, flipped(6, 1), original)
    reject('immediate halt at 0/0', c.boot, [table[88]] + table[1:], 600000)
    reject('controller write at 117/0', c.explore, flipped(117, 0), rows)
    reject('missing last-row guard', c.check_prelude,
           rows[:-1] + [rows[-1].replace('C', 'A')])
    reject('non-atomic premise', c.check_prelude, ['AA*+'] + rows[1:])
    reject('shifted 2 in first batch', c.check_prelude, ['ZZ*ZZ**+'] + rows[1:])
    reject('different instruction stream', c.explore, table, ['ZZ*'] + rows[1:])


if __name__ == '__main__':
    main(*sys.argv[1:])
