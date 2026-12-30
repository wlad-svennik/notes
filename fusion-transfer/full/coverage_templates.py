"""Specialize the row proofs and the NF+CS 142 enumeration proof."""

def parse(row):
    stack = []
    for ch in row:
        if ch in 'ABCZ':
            stack.append('0' if ch == 'Z' else ch.lower())
        elif ch == '*':
            y, x = stack.pop(), stack.pop()
            stack.append(('I', x, y))
        elif ch == '+':
            x = stack.pop()
            if x == '0':
                stack.append('1')
            elif x[0] == 'I':
                stack.append(('E', x[1], x[2]))
            else:
                stack.append(('Nat.succ', x))
        else:
            raise ValueError(ch)
    term, = stack
    return term


def express(term):
    if isinstance(term, str):
        return term
    return '(' + term[0] + ' ' + ' '.join(map(express, term[1:])) + ')'


def horn(term):
    if term[0] == 'I':
        return '(.atom _ _)'
    assert term[0] == 'E' and term[1][0] == 'I', 'non-atomic premise'
    return '(.arrow _ _ _ ' + horn(term[2]) + ')'


def dominates_c(term, base='(Nat.le_refl _)'):
    if term == 'c':
        return base
    if isinstance(term, str):
        return None
    left = dominates_c(term[1], base)
    if term[0] == 'Nat.succ':
        return '(Nat.le.step ' + left + ')' if left else None
    right = dominates_c(term[2], base)
    if not (left or right):
        return None
    proof = '(bigl _ _ _ ' + left + ')' if left else '(bigr _ _ _ ' + right + ')'
    return proof if term[0] == 'I' else '(termB _ _ _ ' + proof + ')'


def row_names(m):
    assert m >= 3
    return [f'Row{i}' for i in range(1, m-1)] + ['Last', 'P']


def rows_data(rows):
    names = row_names(len(rows))
    terms = list(map(parse, rows))
    assert all(dominates_c(t) for t in terms[-3:]), 'missing C in the final three rows'
    declarations = []
    for name, row, term in zip(names, rows, terms):
        glyph = dict(zip('ABCZ*+', 'abczsi'))
        data = ','.join('.'+glyph[c] for c in row)
        args = ' '.join(x if x.upper() in row else '_'+x for x in 'abc')
        declarations.extend([f'def w{name} : List Letter := [{data}]',
                             f'def r{name} ({args} : Nat) := {express(term)[1:-1]}'])
    return dict(SYMBOLS=sum(map(len,rows)), ROWS='\n'.join(declarations),
                BOUND=dominates_c(terms[-1]), LAST_HORN=horn(terms[-1]),
                CHUNK_HORN='\n'.join('     · exact '+horn(t) for t in reversed(terms[:-1])))


def adapt(module, body, rows):
    m = len(rows)
    names = row_names(m)
    oldnames = row_names(7)
    if module == 'Gate42':
        def data(names):
            return (' ++ '.join('w'+x for x in names),
                    ','.join('r'+x+' a b c' for x in reversed(names[:-1])),
                    ','.join(p+x for p in 'wr' for x in names))
        for src, dst in zip(data(oldnames), data(names)):
            body = body.replace(src, dst)
        body = body.replace('maxHeartbeats 9000000', 'maxHeartbeats 30000000')
    elif module == 'Actions133':
        body = body.replace('7*k+6',f'{m}*k+{m-1}').replace('7*k+7',f'{m}*k+{m}')
        body = body.replace('.length = 7 by rfl',f'.length = {m} by rfl')
        body = body.replace('rfl|rfl|rfl|rfl|rfl|rfl','|'.join(['rfl']*(m-1)))
    elif module == 'Compile133':
        body = body.replace('List.replicate 6 ',f'List.replicate {m-1} ')
    elif module == 'Bands133':
        body = body.replace('7*k+7', f'{m}*k+{m}')
    elif module == 'TinyCache142':
        body = body.replace('Gate42.rF ', 'Gate42.rLast ').replace('Gate42.rL ', f'Gate42.rRow{m-2} ')
        body = body.replace('open FixedFields (tail half lower)',
                            'open FixedFields (tail half lower)\nopen Loose (bigl bigr termB)')
        body = body[:body.index('  change 32 ≤ Gate42.')] + f"""  change 32 ≤ Gate42.rLast 0 (m.p+a) (m.h+k+1) ∧ 32 ≤ Gate42.rRow{m-2} 0 (m.p+a) (m.h+k+1)
  constructor
  · unfold Gate42.rLast
    exact {dominates_c(parse(rows[-2]), 'h')}
  · unfold Gate42.rRow{m-2}
    exact {dominates_c(parse(rows[-3]), 'h')}

""" + body[body.index('theorem cache_step'):]
    elif module == 'Verify':
        body = body.replace(','.join('w'+s for s in oldnames), ','.join('w'+s for s in names))
        body = body.replace('programRows.length = 7 ', f'programRows.length = {m} ')
    return body
