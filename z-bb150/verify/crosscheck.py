#!/usr/bin/env python3
"""Second finite check of a Zermelo transition table, standard Python 3.

This script has no project imports. The logical instruction specification follows
R. Gutin's ZF Fusion 157 sources, notably Port133, Launch, Start133, Ready133,
Install and the Micro arithmetic blocks. It keeps symbolic continuations instead
of assigning instruction numbers. The physical controller is read directly from
the candidate table. These are finite checks, not a proof of the model theory.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

REFERENCE = '9ce6fbbb2ac12689c63f83067193b2b5bd2395538af4ce9d2ca0375c2fcaa08b'
SLOTS = 'OTRBCLSW'
def header(table):
    # Each candidate must implement one of these exact three-transition variants.
    actual = tuple(table[133:136])
    if actual == ((1, 1, 58), (1, -1, 10), (0, -1, 66)):
        return 342, 31, 444
    require(actual == ((0, -1, 9), (0, -1, 66), (0, -1, 17)),
            'unrecognized header wiring')
    return 598, 30, 443


def initial_window(table):
    return ((2**40 - 1 - header(table)[0]) << 10) | 0b1000101011


# Bit 49 is the leftmost bit. The head is on the last address bit at entry.
WIDTH = 50
HIGH = 1 << (WIDTH - 1)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(data):
    lines = data.splitlines(keepends=True)
    n, odd = divmod(len(lines), 2)
    require(not odd and 127 < n <= 255, 'wrong number of transition rows')
    table = []
    for idx, line in enumerate(lines):
        q, b = divmod(idx, 2)
        src, symbol, w, direction, dest = line.decode('ascii').split()
        w, dest = int(w), int(dest)
        require(w in (0, 1) and direction in ('L', 'R') and 0 <= dest <= n,
                f'invalid transition at {idx}')
        require(f'{q} {b} {w} {direction} {dest}\n'.encode() == line,
                f'noncanonical transition at {idx}')
        table.append((w, 1 if direction == 'R' else -1, dest))
    require([idx for idx, t in enumerate(table) if t[2] == n] == [88] and
            table[88] == (0, -1, n), 'expected the unique halt edge from 44 on 0')
    reached, work = {0}, [0]
    while work:
        q = work.pop()
        for bit in (0, 1):
            t = table[2*q+bit][2]
            if t < n and t not in reached:
                reached.add(t)
                work.append(t)
    require(len(reached) == n, 'unreachable state in the transition graph')
    return table


def check_engine(table, reference):
    require(sha256(reference).hexdigest() == REFERENCE, 'wrong ZF Fusion 157 reference')
    old = load(reference)
    # Selector chains, local increment/decrement routines and delimiter passes
    # used by the seven- and eight-slot proofs (including W installation).
    states = [*range(2, 33), 45, 47]
    for q in states:
        require(table[2*q:2*q+2] == old[2*q:2*q+2], f'changed engine state {q}')
    return 2 * len(states)


def boot(table, budget):
    # The low bit of the right ray lies under the head. The low bit of the
    # left ray is its left neighbour. Both rays have infinitely many high zeros.
    _, c0, pad = header(table)
    registers = ''.join('1' * (v + 1) + '0' for v in (0, 0, 9, 0, c0, 0, 49))
    stored = '1' * pad + '00' + registers
    tape = stored[::-1] + f'{initial_window(table):050b}' + '001'
    pivot = len(stored) + 39
    target = int(tape[:pivot], 2), int(tape[pivot:][::-1], 2)
    q = head = left = right = 0
    for steps in range(budget+1):
        if q == 127 and head == -10 and (left, right) == target:
            return steps
        if steps == budget:
            break
        require(q != len(table)//2, 'premature halt during startup')
        w, move, q = table[2*q + (right & 1)]
        head += move
        if move == 1:
            left, right = 2*left + w, right >> 1
        else:
            left, right = left >> 1, 4*(right >> 1) + 2*w + (left & 1)
    raise ValueError('startup did not reach the full seven-register checkpoint')


# A small labelled control-flow language. Each Op is a distinct instruction
# occurrence. A loop is defined by tying a reference to its own entry.
class Op:
    def __init__(self, name=None, yes=None, zero=None):
        self.name, self.yes, self.zero = name, yes, zero

    def define(self, name, yes, zero=None):
        require(self.name is None, 'label already defined')
        self.__init__(name, yes, zero)
        return self


def transfer(src, destinations, then):
    """Consume src, incrementing each listed destination once per unit."""
    loop = Op()
    body = loop
    for target in reversed(destinations):
        body = Op('+' + target, body)
    return loop.define('-' + src, body, then)


def pack(destinations, then):
    # Start with L and T. Accumulate the triangular count in O and
    # distribute it once to S or twice to T.
    advance, count = Op(), Op()
    advance.define('+T', count)
    done = transfer('O', destinations, then)
    carry = transfer('T', 'L', Op('-L', count, done))
    count.define('-L', Op('+O', advance), carry)
    return advance


def unpack(source, then):
    loop = Op()
    roll = transfer('O', 'L', Op('+L', loop))
    body = Op('-L', Op('+O', loop), roll)
    return loop.define('-' + source, body, transfer('O', source, then))


def letter(token, then):
    if token == '+':
        return Op('+T', then)
    if token == '*':
        return unpack('S', pack('TT', then))
    if token != 'Z':
        r = {'A': 'R', 'B': 'B', 'C': 'C'}[token]
        then = transfer(r, 'LT', transfer('L', r, then))
    return transfer('S', 'L', pack('S', then))


def program(rows):
    restart, test, select, compare, repeat, generate = (Op() for _ in range(6))
    halt = Op('halt')

    # Observe C=2. Otherwise discard C, pop the stack and test whether
    # another cursor has to be loaded.
    clear = Op()
    clear.define('-C', clear, unpack('S', transfer('L', 'C', restart)))
    observe = Op('-C', Op('-C', Op('-C', clear, halt), clear), clear)
    resume = transfer('B', 'T', Op('-C', select, observe))

    # Compare C to I(T,B)+1 by consuming one C and one T at a time.
    # When C is empty, add 2*B to T while draining B.
    twice = transfer('B', 'TT', Op('-T', compare, resume))
    compare.define('-C', Op('-T', compare, resume), twice)
    mode = letter('B', letter('*', compare))

    # Compile the body backwards by prepending one symbol at a time.
    repeat.define('-R', generate, mode)
    body = repeat
    for token in ''.join(rows)[::-1]:
        body = letter(token, body)
    generate.define('+C', body)
    entry = letter('C', letter('*', letter('+', generate)))
    select.define('-R', letter('Z', entry), mode)
    request = Op('-R', select, observe)
    for slot in 'BR':
        request = unpack('W', transfer('L', slot, request))

    # Enter the W reader after either restoring a live S or refilling it.
    reload_c = Op()
    reload_c.define('+T', Op('-C', Op('+W', reload_c), pack('S', request)))
    test.define('-T', test, reload_c)
    restart.define('-S', Op('+O', transfer('O', 'S', request)), test)

    reachable, todo = set(), [entry]
    while todo:
        op = todo.pop()
        if op in reachable:
            continue
        require(op.name, 'unbound symbolic instruction')
        reachable.add(op)
        if op != halt:
            require(op.yes and bool(op.zero) == op.name.startswith('-'), 'invalid instruction')
            todo.append(op.yes)
            if op.zero:
                todo.append(op.zero)
    require(request.name == '-W' and halt in reachable, 'bad request or halt')
    return entry, request, halt, reachable


def mask(letters):
    return sum(1 << SLOTS.index(c) for c in set(letters))


def explore(table, rows, audit=None):
    entry, request, halt, reachable = program(rows)
    end = len(table)//2

    @lru_cache(None)
    def route(q, pos, bits, wanted):
        # Position zero is the rightmost cell. Leave the bounded window
        # at its left edge only with a register selector or at halt.
        skip, steps = [], 0
        while steps < 2000:
            if q == end:
                require(wanted == 'halt', 'unexpected physical halt')
                return bits, tuple(skip), steps
            if pos == WIDTH:
                require(bits & HIGH, 'missing delimiter at the register boundary')
                if 8 <= q <= 15:
                    op = '+' + SLOTS[q-8]
                elif 17 <= q <= 24:
                    op = '-' + SLOTS[q-17]
                else:
                    raise ValueError(f'bad register selector {q}')
                if op == wanted:
                    return bits, tuple(skip), steps
                # Accept extra tests of a zero register among O,...,S.
                # The caller checks emptiness for *every* arriving support.
                require(17 <= q <= 23, f'expected {wanted}, saw {op}')
                skip.append(op[1])
                q, pos = 26, WIDTH-1
            require(0 <= pos < WIDTH, 'controller escaped its window')
            b = (bits >> pos) & 1
            w, move, q = table[2*q+b]
            bits ^= (b ^ w) << pos
            pos -= move
            steps += 1
        raise ValueError('controller route exceeded its step budget')

    # A support lists precisely the nonempty slots. Decrementing a nonempty
    # slot may empty it or leave it nonempty. Preserve both possibilities,
    # without joining different supports at the same program location.
    todo = [(None, entry, mask('RCS'), 127, 10, initial_window(table))]
    addresses, visited, branches = {}, set(), {}
    while todo:
        source, pc, support, q, pos, bits = todo.pop()
        output, skipped, steps = route(q, pos, bits, pc.name)
        require(not (support & mask(skipped)), 'unsafe extra decrement')
        branches[source, q] = (skipped, steps)
        if pc == halt:
            continue
        require(addresses.setdefault(pc, output) == output,
                'two control words for one instruction')
        if (pc, support) in visited:
            continue
        visited.add((pc, support))
        flag = mask(pc.name[1])
        if pc.name[0] == '+':
            todo.append((pc, pc.yes, support | flag, 25, WIDTH-1, output))
        elif support & flag:
            todo.append((pc, pc.yes, support, 25, WIDTH-1, output))
            todo.append((pc, pc.yes, support ^ flag, 25, WIDTH-1, output))
        else:
            todo.append((pc, pc.zero, support, 26, WIDTH-1, output))

    require(set(addresses) | {halt} == reachable, 'missed live instructions')
    # Different logical instructions can share physical control data.
    # We demand consistency in the logical-to-physical direction, and visit
    # every positive return as well as every decrement's zero return.
    for pc in addresses:
        require((pc, 25) in branches, 'missed success return')
        if pc.zero:
            require((pc, 26) in branches, 'missed zero return')
    require((request, mask('SCW')) in visited, 'missing W-installation successor check')
    if audit is not None:
        audit.update(entry=entry, request=request, halt=halt, addresses=addresses, branches=branches)
    zeros = Counter(slot for skipped, _ in branches.values() for slot in skipped)
    return (len(addresses), len(visited), len(branches),
            max(length for _, length in branches.values()), dict(sorted(zeros.items())))


def pair(x, y):
    return (x+y)*(x+y+1)//2 + y


def parse_row(row):
    """Build an expression and check the Horn grammar of its outer layers."""
    stack = []
    for symbol in row:
        if symbol in 'ABCZ':
            stack.append(symbol)
        elif symbol == '+':
            require(stack, 'increment underflow')
            stack[-1] = ('+', stack[-1])
        elif symbol == '*':
            require(len(stack) >= 2, 'binary underflow')
            y, x = stack.pop(), stack.pop()
            stack.append(('*', x, y))
        else:
            raise ValueError('unknown word token')
    require(len(stack) == 1, 'invalid row depth')
    term = stack[0]
    # Horn ::= I(x,y) | E(I(x,y),Horn), where E is successor of I.
    while term[0] == '+':
        term = term[1]
        require(term[0] == '*' and term[1][0] == '*', 'non-atomic premise')
        term = term[2]
    require(term[0] == '*', 'non-atomic conclusion')
    return stack[0]


def evaluate(term, values):
    if term[0] == '+':
        return 1 + evaluate(term[1], values)
    if term[0] == '*':
        return 2 * pair(evaluate(term[2], values), evaluate(term[1], values))
    return values[term]


def check_prelude(rows, c0=31):
    # Launch and Start133: header suffix C*+ yields E(0,c0), then the
    # program issues ten batches with fixed B=0 and A descending to 0.
    require(len(rows) == 8 and 'C' in rows[-1], 'expected 8 rows ending with the C guard')
    # Both I and increment dominate their arguments. Thus occurrence of C
    # in the last expression gives c <= rP(0,b,c) < E(rP(0,b,c),b).
    terms = [parse_row(row) for row in rows]
    data = [2*pair(c0, 0)+1]
    for a in range(9, -1, -1):
        values = dict(A=a, B=0, C=c0+10-a, Z=0)
        data.extend(evaluate(term, values) for term in terms)
    # The last result is discarded. The penultimate result becomes the
    # cache for the command with cursor 1, which ignores the cache's value.
    require(data.pop() >= c0+10, 'last guard inconsistent with evaluation')
    cache = data.pop()
    require(cache > 0, "unexpected zero cache at W installation")
    # Short tape has seven registers. S has a positive terminal tail of
    # code 49 underneath the stored payload. Installation of W costs one
    # unit from S. Propagate the borrow symbolically up the stack using
    # pair(x,y)-1 = pair(x+1,y-1) for y>0, valid since x+y is unchanged.
    require(pair(5, pair(1, pair(1, 0))) == 49, 'wrong tail')
    require(pair(6, pair(2, 0)) == 48, 'wrong borrowed tail')
    shifted = [x+1 for x in reversed(data)] + [6]
    require(len(shifted) == 10 * len(rows) and 2 not in shifted, 'false hit before cursor 2')
    # The final tail 2 is popped with empty remainder, so reset uses
    # it as the next cursor and returns to the regular enumeration.
    return len(shifted), cache.bit_length()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('machine', type=Path)
    parser.add_argument('word', type=Path)
    parser.add_argument('reference', type=Path, help='original ZF_Fusion_157.tm')
    parser.add_argument('--budget', type=int, default=600000,
                        help='maximum startup steps before rejection')
    args = parser.parse_args()
    raw = args.machine.read_bytes()
    table = load(raw)
    text = args.word.read_bytes()
    rows = text.decode('ascii').splitlines()
    require(('\n'.join(rows)+'\n').encode() == text, 'noncanonical word file')
    same = check_engine(table, args.reference.read_bytes())
    steps = boot(table, args.budget)
    safe, bits = check_prelude(rows, header(table)[1])
    sites, supports, branches, longest, extra = explore(table, rows)
    print(f'{len(table)//2} working states, one halt edge, {same} unchanged engine transitions')
    print(f'{steps} steps from blank to exact checkpoint at state 127, head -10')
    print(f'{len(rows)} rows, {sum(map(len, rows))} symbols, {safe} safe shifted entries')
    print(f'First cache width {bits} bits')
    print(f'{sites} arithmetic instructions, {supports} instruction/support pairs')
    print(f'{branches} controller paths including entry, maximum {longest} controller steps')
    print(f'{branches - 1 + sum(extra.values())} selector visits, extra zero tests {extra}')
    print(f'Table SHA-256 {sha256(raw).hexdigest()}')


if __name__ == '__main__':
    main()
