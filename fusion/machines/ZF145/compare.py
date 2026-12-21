"""Only the first sequent changes from ZF147. Reconstruct both versions."""
from pathlib import Path
from formulas import H,Q,T,I,pair,a,b,c,d,s,v,word
here = Path(__file__).resolve().parent
original = (here/'origins/zf147.txt').read_text().splitlines()
assert original[0] == I(T(d,pair(a,T(Q(H(c)),Q(b)))),T(d,a)+T(c,b)+'*')
assert word[1:] == original[1:]
assert word[0] == I(T(s,v),v+T(c,b)+'*')
assert (sum(map(len,original)),sum(map(len,word))) == (152,165)
assert word == (here/'word.txt').read_text().splitlines()
print('Checked old and new storage sequents. The other seven words agree byte for byte.')
