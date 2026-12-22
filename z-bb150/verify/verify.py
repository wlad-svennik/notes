#!/usr/bin/env python3
"""Reconstruct a Zermelo candidate and compare two independent controller checks."""
import argparse
import json
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

import assemble
import check
import crosscheck as other
from formulas import PROGRAMS, match, reference, describe, admissible_guard

HERE = Path(__file__).resolve().parent
FUSION = {(67, 0): (1, -1, 10), (67, 1): (0, -1, 66), (66, 1): (1, 1, 58)}
TEMPLATE_HASH = 'e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584'


def parse_layout(line, db):
    """Check the permutation and the binary parse, even unused metadata."""
    tag, tree, *fields = line.split()
    assert re.fullmatch(r'(?:[0-9]+[.][0-9]+,)+', tag), 'invalid permutation tag'
    permutation = [tuple(map(int, cell.split('.'))) for cell in tag[:-1].split(',')]
    assert sorted(i for i, j in permutation) == list(range(len(db))), 'bad permutation'
    assert permutation[-1][0] in (0,6,7), 'unsupported final schema'
    words = []
    for i, j in permutation:
        assert 0 <= j < len(db[i]), 'row index out of bounds'
        option = db[i][j]
        assert len(option) == 2 and isinstance(option[1], str)
        words.append(option[1])
    # This is the decoder's *binary parse of the letters*, not a formula tree.
    stack, leaves = [], []
    for token in tree:
        if token == '(':
            stack.append(0)
            continue
        if token == ')':
            assert stack.pop() == 2, 'decoder tree is not binary'
        else:
            assert token in 'ABCZ*+', 'unknown leaf'
            leaves.append(token)
        if stack:
            stack[-1] += 1
        else:
            assert len(leaves) == sum(map(len, words)), 'extra tree root'
    assert not stack and ''.join(leaves) == ''.join(words), 'decoder parse mismatch'
    cost, entry, head, reset, comparison, *values = map(int, fields)
    assert comparison >= -1 and len(values) == 2 * (cost - (comparison < 0))
    assert min(entry, head, reset) >= 0
    assert max(entry, head, reset, comparison, *map(abs, values)) < 6+cost
    return permutation, words, cost


def reconstruct(folder, raw, program, source):
    assert sha256(assemble.raw).hexdigest() == TEMPLATE_HASH
    db = json.loads((folder/'db.json').read_bytes())
    layout = (folder/'layout.txt').read_text(encoding='ascii').splitlines()
    assert len(layout) == 1 and isinstance(db, list) and len(db) == 8
    order, expected, cost = parse_layout(layout[0], db)
    table, words = assemble.build(layout[0], db)
    assert expected == words
    assert cost + 93 == len(table)//2
    if assemble.encode(table) == raw:
        address = 598
    else:
        table.update(FUSION)
        assert assemble.encode(table) == raw, 'table differs from both assemblies'
        address = 342
    payload = ('\n'.join(words)+'\n').encode('ascii')
    assert payload == (folder/'word.txt').read_bytes(), 'selected words differ from word.txt'
    source_order = [word for _, word in sorted(zip(order, words))]
    last = order[-1][0] + 1
    if program == 'auto':
        candidates = [key for key in PROGRAMS if match(key, source_order, db, last) is not None]
        assert len(candidates) == 1, 'unknown or ambiguous formulas, select the program explicitly'
        program = candidates[0]
    changes = match(program, source_order, db, last)
    assert changes is not None, 'independent formula expansion mismatch'
    reference_rows = list(reference(program))
    print('Verified formula expansion', program)
    print('Schema 1', describe(program))
    print('Schema numbers with A and B exchanged',
          [i for i,c in enumerate(changes, 1) if c.letters == 'BAC'])
    print('Schema numbers with A and C exchanged',
          [i for i,c in enumerate(changes, 1) if c.letters == 'CBA'])
    print('Schema numbers with the conclusion reversed',
          [i for i,c in enumerate(changes, 1) if c.reversed])
    print('Spelling of 1 changed to Q(0)', changes[0].q_zero)
    print('Checked database options', sum(map(len, db)))
    if source is not None:
        assert reference_rows == source.read_text(encoding='ascii').split(), 'source mismatch'
    print('Physical row order', [i + 1 for i, j in order])
    print('Extra guard on schema', last, 'requires', admissible_guard(changes,last), '> 0 in original notation')
    print('Lengths', list(map(len, words)), 'total', sum(map(len, words)))
    print('Word SHA-256', sha256(payload).hexdigest())
    print('Assembly', 93, 'retained +', cost, 'additional =', 93+cost, 'states')
    return address, words


def prelude(rows, start):
    """An iterative evaluator independent of the formula-tree interpreter."""
    head = start * (start+1) + 1
    values = []
    for a in range(9, -1, -1):
        env = dict(A=a, B=0, C=start+10-a, Z=0)
        for row in rows:
            stack = []
            for token in row:
                if token == '*':
                    y, x = stack.pop(), stack.pop()
                    stack.append((x+y)*(x+y+1) + 2*x)
                elif token == '+':
                    stack[-1] += 1
                else:
                    stack.append(env[token])
            assert len(stack) == 1
            values.append(stack[0])
    assert values[-1] >= start+10
    assert values[-2] > 0
    # Pop the discarded result and the first cache. The borrow propagates
    # through every other value and the header. The tail 49 becomes [6,2].
    shifted = [x+1 for x in reversed(values[:-2])] + [head+1, 6]
    assert 2 not in shifted and len(shifted) == 10 * len(rows)
    assert other.check_prelude(rows, start) == (len(shifted), values[-2].bit_length())
    print('Header value', head, 'startup outputs', len(values),
          'minimum retained row value', min(values[:-2]))
    print('Maximum output width', max(x.bit_length() for x in values),
          'cache width', values[-2].bit_length(), 'bits')
    print('Checked', len(shifted), 'shifted observations before epoch 2')


def compare_graphs(graph, digits, routes, audit):
    """Bijection of the two instruction graphs including all outgoing windows."""
    forward, backward = {}, {}
    todo = [(check.ENTRY, audit['entry'])]
    while todo:
        pc, node = todo.pop()
        if pc in forward:
            assert forward[pc] is node
            continue
        assert node not in backward
        forward[pc] = node
        backward[node] = pc
        if pc == check.HALT:
            assert node is audit['halt'] and node.name == 'halt'
            continue
        op, slot, dest = graph[pc]
        assert op + slot == node.name and len(dest) == 1 + (node.zero is not None)
        # check.closure omits cell zero (always one), little-endian.
        # The symbolic verifier retains all fifty cells, big-endian.
        encoded = '1' + format(digits[pc], '049b')[::-1]
        assert len(encoded) == 50 and int(encoded, 2) == audit['addresses'][node], pc
        todo.append((dest[0], node.yes))
        if node.zero:
            todo.append((dest[1], node.zero))
    assert set(forward) == set(graph)
    assert set(backward) == set(audit['addresses']) | {audit['halt']}
    assert forward[8] is audit['request']
    print('Matching instruction windows', len(digits), 'distinct', len(set(digits.values())))
    symbolic_routes = {(None if source is None else backward[source], q): signature
                       for (source,q), signature in audit['branches'].items()}
    assert routes == symbolic_routes, 'phase lengths or ordered extra tests disagree'
    print('Pointwise route matches', len(routes))


def replay(folder, program='auto', source=None, tests=True):
    raw = (folder/'machine.tm').read_bytes()
    address, rows = reconstruct(folder, raw, program, source)
    table, size, _ = check.read_table(raw)
    binary = other.load(raw)
    assert [table[q,b] for q in range(size) for b in (0,1)] == binary
    assert len(table) == 2*size
    reference = HERE/'ZF_Fusion_157.tm'
    unchanged = other.check_engine(binary, reference.read_bytes())
    print('Table SHA-256', sha256(raw).hexdigest())
    print(len(table), 'transitions, sole halt edge from 44 on 0 into', size)
    print(unchanged, 'matching engine transitions and', check.engine(table), 'local rewrites')
    print('Register cases', check.data_cases(table, size, address))
    addr, start, pad = other.header(binary)
    assert addr == address
    steps = other.boot(binary, 600000)
    print('Blank tape', check.startup(table, size, steps, address))
    print('Initial C', start, 'padding', pad)
    prelude(rows, start)
    graph = check.compile_rows(rows)
    routes = {}
    digits, stats = check.closure(table, size, graph, check.masks(graph), addr=address, routes=routes)
    text = ''.join(rows)
    n, z, star, succ = (sum(text.count(letter) for letter in group)
                        for group in ('ABC', 'Z', '*', '+'))
    assert n+z+star+succ == len(text)
    sites = 138 + 15*n + 10*z + 17*star + succ
    tests_count = 71 + 7*n + 5*z + 8*star
    assert stats['return_25'] == stats['instructions'] == sites
    assert stats['return_26'] == tests_count
    assert stats['phases'] == 1 + sites + tests_count
    print('Control graph', stats)
    audit = {}
    sites, supports, paths, longest, skips = other.explore(binary, rows, audit)
    assert sites == stats['instructions'] and paths == stats['phases']
    assert longest == stats['longest_phase']
    assert skips == {k[-1]: v for k, v in stats.items() if k.startswith('dummy_')}
    assert stats['gates'] == paths - 1 + sum(skips.values())
    print('Independent replay', supports, 'instruction/support pairs,', paths,
          'paths, maximum', longest, 'controller steps')
    compare_graphs(graph, digits, routes, audit)
    if tests:
        sys.stdout.flush()
        for script, args in [('formula_tests.py', []),
                             ('command_tests.py', []),
                             ('enumeration_tests.py', []),
                             ('negative.py', ['machine.tm', 'word.txt', reference])]:
            subprocess.run([sys.executable, '-B', HERE/script, *args], cwd=folder, check=True)
    print('PASS. Finite table, controller, launch and program checks.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('folder', type=Path, help='folder with machine.tm, word.txt, db.json and layout.txt')
    cli.add_argument('--program', default='auto',
                     help='default requires a known formula expansion')
    cli.add_argument('--source', type=Path, help='also check the original, unpermuted words')
    cli.add_argument('--skip-tests', action='store_true', help='skip supplementary command and fault tests')
    args = cli.parse_args()
    replay(args.folder, args.program, args.source, not args.skip_tests)
