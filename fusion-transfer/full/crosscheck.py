#!/usr/bin/env python3
"""Independent finite checks of eight Fusion transfers, standard Python 3.

Run python3 full/crosscheck.py [CASE ...] with no project imports.
Adapted from the Fusion engine crosscheck and standalone register tests.
The logical instruction specification follows
R. Gutin's ZF Fusion 157 sources, notably Port133, Launch, Start133, Ready133,
Install and the Micro arithmetic blocks. It keeps symbolic continuations instead
of assigning instruction numbers. The physical controller is read directly from
the candidate table. These are finite checks, not a proof of the model theory.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path

MACHINES = Path(__file__).resolve().parent.parent / "machines"
# Each reference machine and its literal word, in that order.
INPUTS = {
    'LT161': (
        '3f128c8e2b8becc02f2a025ef45cc88cacb720fdbf6460d32369dd885b1585c6',
        '63c5aa05cf2756178d171b060c616bce4124ffbfe2499234d416254be80795ce'),
    'PA139': (
        '1bdad618ca7826da18831bdc4023a4bfa11407c7c1fb709314b627044307ef03',
        'b19139955891808e127d6c9e7a7a1273642124525026eaa91b02c521d32fade0'),
    'SOLO172': (
        '5d2ec5ce1c80f584ffc271a2b344feac0a9d4f7847a3c316da3b0e47c1577c3f',
        '12553a18ba8af06c2ef92c96e3580dc3839931d2cd02efcbda0857c9a8f5292e'),
    'Z149': (
        'b3dea23f8f236dba590719c92ae0e58dbba0bf11c9a8ea9ffd03f0b35ef0efa5',
        'ec6af58df175ae59216e52067e8e0efbff66253809539e587e195bc53602a168'),
    'Z2_138': (
        'c571f869fc7134c6d52b226edee4626220fed932c5c4b73a2ae91415135dd9c6',
        'd93cc2d6a73dbb2ea670cb0ed9acc04596ff5c257dd56954fc1f8b33b0a0ce62'),
    'Z2_140': (
        '55ee3df54adb4a70a3b874c393595f1f0b12872a240e32724587e6a541104c07',
        'ddb701138458ca9cc12709625cbde69bc72c5f6f3cf5e82e29925ef2b4bf6c7f'),
    'ZF142': (
        '991097cf1cd749c3382e77dae60a6f43ad7376dae80711650731fc9e377917b7',
        'c28862b515d2e82cd5d522c016ebc3c3fbfd1298fac14135451f84d23edec870'),
    'ZF144': (
        '41f8eae81a134c240661aacaffb3490ffb9ffcd77ac7f16da99614482dff1534',
        '55b4303ec31e5aef73da3d2d7e9437955efdc32c018d5f24866f8b2b6d5cb049'),
}
SLOTS = 'OTRBCLSW'
SEED = (0, 0, 9, 0, 31, 0, 49)
# Bit 49 is the leftmost bit. The head is on the last address bit at entry.
def window(address):
    return ((2**40 - 1 - address) << 10) | 0b1000101011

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


def check_transfer(table, old):
    """Lift the compact transition labels and compare with the original."""
    n = len(table)//2
    require(len(old) == len(table)+2, 'expected a saving of one state')
    def lift(q):
        return n if q == 93 else n+1 if q == n else q

    edits = {
        (0,1):(1,1,22), (5,1):(1,-1,2), (36,1):(0,-1,23),
        (37,1):(1,-1,92), (46,1):(1,1,42), (52,1):(1,1,38),
        (55,1):(1,-1,58), (57,1):(1,-1,92), (66,0):(1,1,49),
        (75,0):(0,1,0), (121,0):(1,-1,15), (121,1):(1,-1,125),
        (123,1):(0,-1,125), (125,1):(0,-1,9)
    }
    sites = 0
    for idx, (write, direction, dest) in enumerate(table):
        q, bit = divmod(idx, 2)
        src = lift(q)
        before = old[2*src+bit]
        expected = edits.get((src, bit), before)
        if before == (0,-1,52):
            sites += 1
            expected = (0,-1,121)
        require((write, direction, lift(dest)) == expected,
                f'unexpected transition at {q} on {bit}')
    require(sites > 0, 'missing successor site')

    # The only way to enter state 5 from outside was 4 on 1. It leaves
    # a zero immediately to the left, so 5 on 1 was followed by 5 on 0.
    # The replacement jumps to 2 on the same zero. Test the full routine
    # below as well, since 2 on 0 continues through a different path.
    for t in (old, table):
        incoming = [i for i, (_, _, dst) in enumerate(t) if i//2 != 5 and dst == 5]
        require(incoming == [9] and t[9] == (0,1,5), 'unexpected entry to state 5')
    require(old[11] == (1,-1,5), 'unexpected original state 5')
    return sites


def boot(table, budget, address):
    # The low bit of the right ray lies under the head. The low bit of the
    # left ray is its left neighbour. Both rays have infinitely many high zeros.
    registers = ''.join('1' * (v + 1) + '0' for v in SEED)
    stored = '1' * 444 + '00' + registers
    tape = stored[::-1] + f'{window(address):050b}' + '001'
    pivot = len(stored) + 39
    target = int(tape[:pivot], 2), int(tape[pivot:][::-1], 2)
    q = head = left = right = 0
    for steps in range(budget+1):
        if q == 127 and head == -10 and (left, right) == target:
            return steps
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


def program(rows, legacy):
    restart, test, select, compare, repeat, generate = (Op() for _ in range(6))
    halt = Op('halt')

    # Observe C=2. Otherwise discard C, pop the stack and test whether
    # another cursor has to be loaded.
    clear = Op()
    clear.define('-C', clear, unpack('S', transfer('L', 'C', restart)))
    observe = Op('-C', Op('-C', Op('-C', clear, halt), clear), clear)
    resume = transfer('B', 'T', Op('-C', select, observe))

    # Compare C to I(T,B)+1 by consuming one C and one T at a time.
    if legacy:
        # When C is empty, add 2*B to T while draining B.
        twice = transfer('B', 'TT', Op('-T', compare, resume))
        compare.define('-C', Op('-T', compare, resume), twice)
        mode = letter('B', letter('*', compare))
    else:
        # After the initial +T,-T the alternating comparison is unchanged.
        # An empty C drains B then T through known failed tests.
        test_t = Op('-T', compare, resume)
        compare.define('-C', test_t, Op('-B', compare, test_t))
        mode = letter('B', letter('*', Op('+T', test_t)))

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
    refill = test.define('-T', test, reload_c) if legacy else reload_c
    restart.define('-S', Op('+O', transfer('O', 'S', request)), refill)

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


def explore(table, rows, address, legacy=False):
    entry, request, halt, reachable = program(rows, legacy)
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
    todo = [(None, entry, mask('RCS'), 127, 10, window(address))]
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


def check_prelude(rows):
    # Launch and Start133: header suffix C*+ yields E(0,31), then the
    # program issues ten batches with fixed B=0 and A descending to 0.
    require(len(rows) >= 3 and all('C' in row for row in rows[-3:]), 'last-row guard failed')
    # Both I and increment dominate their arguments. Thus occurrence of C
    # in the last expression gives c <= rP(0,b,c) < E(rP(0,b,c),b).
    terms = [parse_row(row) for row in rows]
    data = [2*pair(31, 0)+1]
    for a in range(9, -1, -1):
        values = dict(A=a, B=0, C=41-a, Z=0)
        data.extend(evaluate(term, values) for term in terms)
    # The last result is discarded. The penultimate result becomes the
    # cache for the command with cursor 1, which ignores the cache's value.
    require(data.pop() >= 41, 'last guard inconsistent with evaluation')
    cache = data.pop()
    require(cache > 0, "unexpected zero cache at W installation")
    # Short tape has seven registers. S has a positive terminal tail of
    # code 49 underneath the stored payload. Installation of W costs one
    # unit from S. Propagate the borrow symbolically up the stack using
    # pair(x,y)-1 = pair(x+1,y-1) for y>0, valid since x+y is unchanged.
    require(pair(5, pair(1, pair(1, 0))) == 49, 'wrong tail')
    require(pair(6, pair(2, 0)) == 48, 'wrong borrowed tail')
    shifted = [x+1 for x in reversed(data)] + [6]
    require(len(shifted) == 10*len(rows) and 2 not in shifted, 'false hit before cursor 2')
    # The final tail 2 is popped with empty remainder, so reset uses
    # it as the next cursor and returns to the regular enumeration.
    return len(shifted), cache.bit_length()


def tape(address, registers, pad):
    file_bits = "".join("1" * (value + 1) + "0" for value in registers)
    prefix = "1" * pad + "00" + file_bits
    suffix = f'{window(address):050b}' + "001"
    return {i - len(prefix) for i, bit in enumerate(prefix[::-1] + suffix) if bit == "1"}


def run(table, size, steps, q, head, marks, stop=None):
    marks = set(marks)
    for i in range(steps + 1):
        if q == size or i == steps or (stop is not None and (q, head) in stop):
            return q, head, marks
        write, shift, q = table[2*q + int(head in marks)]
        if write:
            marks.add(head)
        else:
            marks.discard(head)
        head += shift


def data_cases(table, size, address):
    ordinary, install = 0, 0
    for a, p, j, i, sign in product([36, address], [0, 1, 13], range(8), range(8), (1, -1)):
        values = [(j * (k + 1) + k * k) % 7 if j else 0 for k in range(8)]
        target = values.copy()
        ok = sign == 1 or values[i] > 0
        if ok:
            target[i] += sign
        q = (8 if sign == 1 else 17) + i
        final = run(table, size, 4000, q, -1, tape(a, values, p), {(25, 0), (26, 0)})
        require(final == (25 if ok else 26, 0, tape(a, target, p + ok)),
                f'failed register operation {sign} on {SLOTS[i]}')
        ordinary += 1
    for a, p, s, j in product([36, 34, 7], [0, 1, 3, 11], [1, 2, 5, 18, 129], range(10)):
        values = [(j * (k + 1) + k * k) % 7 if j else 0 for k in range(6)]
        final = run(table, size, 4000, 24, -1, tape(a, values + [s], p), {(25, 1)})
        require(final == (25, 1, tape(a, values + [s - 1, 0], p)), 'W installation failed')
        install += 1
    # The borrow is only legal for a nonempty S.
    bad = run(table, size, 4000, 24, -1, tape(36, [0] * 7, 0), {(25, 1)})
    require(bad != (25, 1, tape(36, [0] * 8, 0)), 'unexpected empty borrow')
    return dict(ordinary=ordinary, install=install, invalid_borrow=1)

def check(case, budget):
    root = MACHINES / case
    reference = (root / 'reference.tm').read_bytes()
    word = (root / 'word.txt').read_bytes()
    require((sha256(reference).hexdigest(), sha256(word).hexdigest()) == INPUTS[case],
            f'{case} reference or word differs from the source')
    raw = (root / 'machine.tm').read_bytes()
    old, table = load(reference), load(raw)
    n = len(table)//2
    sites = check_transfer(table, old)
    address = 1622 if case == 'SOLO172' else 342
    rows = word.decode('ascii').splitlines()
    safe, bits = check_prelude(rows)
    steps = boot(table, budget, address)
    baseline_steps = boot(old, budget, address)
    accelerated = list(old)
    accelerated[2*5+1] = (1,-1,2)
    shortcut_steps = boot(accelerated, budget, address)
    require(baseline_steps == steps + 44900 and shortcut_steps == steps - 8,
            'unexpected startup saving')
    tests = data_cases(table, n, address)
    baseline = explore(old, rows, address, legacy=True)
    count, supports, paths, longest, extra = explore(table, rows, address)
    require(count + 3 == baseline[0], 'unexpected instruction count')
    print(f'{case}: {n+1} -> {n} working states, {sites} successor sites, {steps} blank steps to address {address}')
    print(f'  startup: {baseline_steps} original, {shortcut_steps} shortcut alone, {steps} combined')
    print(f'  {len(rows)} rows, {sum(map(len,rows))} symbols, {safe} safe entries, {bits} cache bits')
    print(f'  {baseline[0]} -> {count} instructions, {supports} instruction/support pairs, {paths} paths')
    print(f'  longest path {longest} controller steps, extra zero tests {extra}')
    print(f'  register tests {tests}')
    print(f'  machine SHA-256 {sha256(raw).hexdigest()}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='*', metavar='CASE', help=', '.join(INPUTS))
    parser.add_argument('--budget', type=int, default=600000, help='startup step budget')
    args = parser.parse_args()
    for case in args.cases or INPUTS:
        if case not in INPUTS:
            parser.error(f'unknown case {case}')
        check(case, args.budget)
