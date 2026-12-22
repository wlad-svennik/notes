"""Test numerical readings without the syntactic constructors of formulas.py."""
from functools import lru_cache
from itertools import product

from crosscheck import parse_row, evaluate
from formulas import PROGRAMS, Choice, choices, match, reference, spelling


def atom(x, y):
    return (x+y)*(x+y+1) + 2*x


def sequent(*fields):
    result = fields[-1]
    for premise in reversed(fields[:-1]):
        result = atom(premise, result) + 1
    return result


@lru_cache(None)
def numerical(name, a, b, c):
    """A tuple lists any premises followed by both conclusion endpoints."""
    assert c > 0
    def pair(x, y): return (x+y)*(x+y+1) + 2*y + 1
    def action(f, x): return (x+f)*(x+f+1) + 2*x
    def read(x, y): return action(0,pair(x,y))
    def gate(x, y, z): return read(pair(x,z), y)
    d = (c+1)*(c+2)-1
    name, _, field = name.partition('-')
    tag = {'': pair(c,b), 'pairbc': pair(b,c), 'bc': action(b,c), 'cb': action(c,b)}[field]
    s = read(d, pair(0, tag))
    first, second = a, b
    if name.startswith(('av','sw')):
        x = name[2] if name.startswith('av') else name[3]
        second = action(a, (a, b, c, 0)['ABCZ'.index(x)])
        if name.startswith('sw') and name[4]=='1':
            first, second = second, first
    if name.startswith('sl') and name[3]=='1':
        first, second = second, first
    v = read(read(d,first), second)
    image = action(b,v)
    if name == 'pt':
        rhs = read(c, image)
    else:
        if name.startswith(('sw','sl')):
            index = int(name[2])
            test = (gate(b,0,c), gate(c,b,action(c,b)), gate(c,b,action(c,c)),
                    gate(c,b,action(c,0)), gate(1,b,c), gate(b,0,action(c,b)), gate(b,c,c))[index]
        else:
            test = gate(c if name in ('pair2','pair3') else 1, b, c)
        u = read(action(c,test), image)
        rhs = pair(v,u) if int(name[-1]) % 2 else pair(u,v)
    cb = action(c,b)
    ac = action(a,c)
    ab = action(a,b)
    return (
        (read(s,v), rhs),
        (gate(c,b,ac), gate(c,b,ab)),
        (pair(cb,ab), action(pair(c,a), b)),
        (action(ac,b), action(a,cb)),
        (cb, action(action(c,c*(c+1)), pair(cb,a))),
        (atom(b,c), a, gate(c,b,a)),
        (atom(c,a), action(pair(0,a),b), pair(c,b)),
        (atom(c,a), atom(b,a), b, c),
    )


def verify_expansions():
    count = 0
    for name in PROGRAMS:
        assert reference(name)[1:] == reference('pt')[1:]
        # Rows 2--8 are literally shared. Test them numerically once.
        for n in (range(1,9) if name == 'pt' else (1,)):
            for choice in choices(name, n):
                word = spelling(name, n, choice)
                expression = parse_row(word)
                changed = list(reference(name))
                changed[n-1] = word
                last = 7 if n == 8 and choice.letters == 'BAC' else 8
                assert match(name, changed, last=last)[n-1] == choice
                for a,b,c in product(range(4), range(4), range(1,5)):
                    if n == last and a == 0:
                        continue
                    values = dict(A=a, B=b, C=c, Z=0)
                    args = [values[token] for token in choice.letters]
                    *premises, x, y = numerical(name, *args)[n-1]
                    if n not in (6,8):
                        assert x > 0 and y > 0
                    if choice.reversed:
                        x,y = y,x
                    expected = sequent(*premises, atom(x,y))
                    assert expected == evaluate(expression, values)
                    count += 1
    assert atom(0,1) == 2 and atom(1,1) == 8
    assert sequent(8,8) == 289 and sequent(8,8,8) == 88523
    numerical.cache_clear()
    return count


def verify_guards():
    count = 0
    for p, q, r, last in product(('ABC','BAC'), ('ABC','BAC'), ('ABC','BAC','CBA'), range(1,9)):
        rows = list(reference('pt'))
        for n, letters in ((1,p),(7,q),(8,r)):
            rows[n-1] = spelling('pt', n, Choice(letters))
        expect = ((last == 1 and r != 'CBA') or
                  (last == 7 and r != 'CBA' and q == 'ABC') or
                  (last == 8 and r != 'BAC'))
        assert bool(match('pt',rows,last=last)) == expect
        count += 1
    return count


def verify_rejections():
    count = 0
    for name in PROGRAMS:
        # The input position and the unrestricted conclusion source matter.
        for n, bad in [(6, Choice('ABC',True)), (8, Choice('ABC',True)),
                       (2, Choice('ACB')), (3, Choice('ACB')), (4, Choice('ACB')),
                       (5, Choice('ACB')), (6, Choice('ACB')), (8, Choice('BAC'))]:
            altered = list(reference(name))
            altered[n-1] = spelling(name, n, bad)
            assert match(name, altered) is None
            count += 1
        selected = reference(name)
        for other in PROGRAMS:
            assert bool(match(other, selected)) == (name == other)
        # The first row picks the variant. A malformed *unused* option is
        # still rejected even if the chosen one is well formed.
        db = [[[0,w]] for w in selected]
        db[0].append([0,selected[0]+'+'])
        assert not match(name, selected, db)
        count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    print('Direct numerical formula tests', verify_expansions())
    print('Guard and variable-order tests', verify_guards())
    print('Malformed schema collections rejected', verify_rejections())
