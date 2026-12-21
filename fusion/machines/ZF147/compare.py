"""Check both transfers that produced the selected machine."""
from pathlib import Path
from formulas import H, Q, T, ap, I, pair, a, b, c, d, word
here = Path(__file__).resolve().parent
old = (here/'origins/zf148.txt').read_text().splitlines()
code = T(Q(H(c)),Q(a))
assert old[0] == I(T(d,pair(code,b)),ap(ap('Z',pair(c,a)),T(d,b)))
new = I(T(d,pair(b,code)),ap(ap('Z',pair(c,a)),T(d,b)))
assert word == [new.translate(str.maketrans('AB','BA')),*old[1:6],old[7],old[6]]
assert word == (here/'word.txt').read_text().splitlines()
assert sum(map(len,word)) == sum(map(len,old)) == 152
print('ZF 148 program transfer checked, 152 symbols')
old_program, tree, *_ = (here/'origins/z2143.layout').read_text().split()
rows = old_program.rstrip(',').split(',')
assert rows[6:] == ['1.0','7.0']
rows[6:] = rows[6:][::-1]
options = (here/'options.txt').read_text().splitlines()[6].split()
seeds = (here/'search/seed143').read_text().splitlines()
assert len(seeds) == len(options)
for n, seed in enumerate(seeds):
    rows[0] = f'6.{n}'
    assert seed == ','.join(rows)+', '+tree
print(f'Z2 143 decoder tree and {len(seeds)} choices of first row checked')
