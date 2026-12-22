"""Expression trees for the storage equation and seven common sequents."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

A, B, C, Z = 'ABCZ'
ONE = ('+', Z)


@dataclass(frozen=True)
class Profile:
    # If argument is absent the readings use a,b directly.
    argument: str | None = None
    switch: str = 'D(1,b,c)'
    transpose: bool = False
    pair_v_first: bool = False
    key: str = '[c,b]'


SWITCHES = ('D(b,0,c)', 'D(c,b,cb)', 'D(c,b,cc)', 'D(c,b,c0)', 'D(1,b,c)', 'D(b,0,cb)', 'D(b,c,c)')
PROGRAMS = {'pt': Profile(switch='none')}
for k in range(4):
    PROGRAMS[f'pair{k}'] = Profile(switch='D(c,b,c)' if k >= 2 else SWITCHES[4],
                                   pair_v_first=bool(k%2))
KEYS = {'':'[c,b]', '-cb':'cb', '-bc':'bc', '-pairbc':'[b,c]'}
for k, x, t, f, suffix in product(range(len(SWITCHES)), 'ABCZ', range(2), range(2), KEYS):
    profile = Profile(x, SWITCHES[k], bool(t), bool(f), KEYS[suffix])
    label = f'av{x}{f}' if k == 4 and t == 0 else f'sw{k}{x}{t}{f}'
    PROGRAMS[label+suffix] = profile


for k, t, f, suffix in product((1,2,3), range(2), range(2), KEYS):
    PROGRAMS[f'sl{k}{t}{f}'+suffix] = Profile(None, SWITCHES[k], bool(t), bool(f), KEYS[suffix])


def describe(name):
    p = PROGRAMS[name]
    prefix = f'd = Q(c), s = T(d,Q({p.key})), '
    if p.switch == 'none':
        return prefix + 'v = T(T(d,a),b), right side T(c,bv)'
    t, y = 'a', 'b'
    if p.argument:
        y = 'a'+dict(A='a', B='b', C='c', Z='0')[p.argument]
    if p.transpose:
        t, y = y, t
    order = '[v,u]' if p.pair_v_first else '[u,v]'
    return prefix + f'v = T(T(d,{t}),{y}), u = T(c({p.switch}),bv), right side {order}'


def I(x, y): return ('*', x, y)
def E(x, y): return ('+', I(x, y))
def apply(f, x): return I(x, f)
def P(x, y): return E(y, x)
def Q(c): return P(Z, c)
def H(c): return apply(c, Z)
def T(x, y): return apply(Z, P(x, y))
def D(x, y, t): return T(P(x, t), y)


def storage(name, a, b, c, one):
    p = PROGRAMS[name]
    d = Q(c)
    key = {'[c,b]': P(c,b), '[b,c]': P(b,c), 'cb': apply(c,b), 'bc': apply(b,c)}[p.key]
    s = T(d, Q(key))
    t, y = a, b
    if p.argument:
        x = dict(A=a, B=b, C=c, Z=Z)[p.argument]
        y = apply(a, x)
    if p.transpose:
        t, y = y, t
    v = T(T(d, t), y)
    if p.switch == 'none':
        return I(T(s, v), T(c, apply(b, v)))
    switch = {
        'D(1,b,c)': D(one, b, c),
        'D(c,b,c)': D(c, b, c),
        'D(b,c,c)': D(b, c, c),
        'D(b,0,c)': D(b, Z, c),
        'D(b,0,cb)': D(b, Z, apply(c,b)),
        'D(c,b,cb)': D(c, b, apply(c, b)),
        'D(c,b,cc)': D(c, b, apply(c, c)),
        'D(c,b,c0)': D(c, b, apply(c, Z)),
    }[p.switch]
    u = T(apply(c, switch), apply(b, v))
    rhs = P(v,u) if p.pair_v_first else P(u,v)
    return I(T(s, v), rhs)


@lru_cache(None)
def schemata(name, a=A, b=B, c=C, one=ONE):
    return (
        storage(name, a, b, c, one),
        I(D(c, b, apply(a, c)), D(c, b, apply(a, b))),
        I(P(apply(c, b), apply(a, b)), apply(P(c, a), b)),
        I(apply(apply(a, c), b), apply(a, apply(c, b))),
        I(apply(c, b), apply(apply(c, H(c)), P(apply(c, b), a))),
        E(I(b, c), I(a, D(c, b, a))),
        E(I(c, a), I(apply(Q(a), b), P(c, b))),
        E(I(c, a), E(I(b, a), I(b, c))),
    )


def write(expr):
    if isinstance(expr, str):
        return expr
    symbol, *args = expr
    return ''.join(write(x) for x in args) + symbol


@lru_cache(None)
def reference(name):
    return tuple(write(row) for row in schemata(name))


def reverse_conclusion(tree):
    if tree[0] == '+':
        premise, rest = tree[1][1:]
        return E(premise, reverse_conclusion(rest))
    assert tree[0] == '*'
    return I(tree[2], tree[1])


@dataclass(frozen=True)
class Choice:
    letters: str = 'ABC'
    reversed: bool = False
    q_zero: bool = False


def choices(name, number):
    # admissible_guard checks ranges once the last physical row is known.
    for abc in (('ABC','BAC','CBA') if number == 8 else ('ABC','BAC')):
        for reverse in (False, True):
            if reverse and number in (6, 8):
                continue
            yield Choice(abc, reverse)
            if number == 1 and PROGRAMS[name].switch == 'D(1,b,c)':
                yield Choice(abc, reverse, True)


def spelling(name, number, choice):
    one = Q(Z) if choice.q_zero else ONE
    tree = schemata(name, *choice.letters, one)[number-1]
    if choice.reversed:
        tree = reverse_conclusion(tree)
    return write(tree)


@lru_cache(None)
def forms(name, number):
    # Rows 2--8 are shared by all storage variants.
    if number > 1 and name != 'pt':
        return forms('pt', number)
    return {spelling(name, number, c): c for c in choices(name, number)}


@lru_cache(None)
def alternatives(number):
    if number > 1:
        return set(forms('pt', number))
    return {s for name in PROGRAMS for s in forms(name, number)}


def admissible_guard(changes, last):
    """Return the guarded parameter in original notation, in addition to c."""
    if last not in (1, 7, 8) or len(changes) != 8:
        return None
    if last == 8:
        # The common target and the first source must be positive.
        return 'a' if changes[7].letters in ('ABC','CBA') else None
    if changes[7].letters == 'CBA':
        return None  # The first source must always be positive.
    if last == 7:
        return 'a' if changes[6].letters == 'ABC' else None
    return 'b' if changes[0].letters == 'BAC' else 'a'


def match(name, selected, db=None, last=8):
    if name not in PROGRAMS or len(selected) != 8:
        return None
    changes = []
    for i, word in enumerate(selected, 1):
        choice = forms(name, i).get(word)
        if choice is None:
            return None
        if db is not None:
            # A database may include multiple storage equations. The actual
            # program is determined by the one selected in the layout.
            for option in db[i-1]:
                if not (isinstance(option, list) and len(option) == 2 and
                        isinstance(option[1], str) and option[1] in alternatives(i)):
                    return None
        changes.append(choice)
    return changes if admissible_guard(changes, last) else None
