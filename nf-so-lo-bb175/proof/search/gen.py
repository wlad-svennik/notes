"""Build algebra programs for the class-measure search. All expressions are postfix."""
from itertools import permutations
from pathlib import Path
import sys
a,b,c,z='ABCZ'; o=z+'+'
def I(x,y):return x+y+'*'
def E(x,y):return I(x,y)+'+'
def app(f,x):return I(x,f)
def pair(x,y):return E(y,x)
def eq(x,y):return [I(x,y),I(y,x)]
def names(rows):
 return list(dict.fromkeys(t.translate(str.maketrans('AB',p)) for t in rows for p in ('AB','BA')))
def variants(rows,vars):
 return list(dict.fromkeys(t.translate(str.maketrans(vars,''.join(p))) for t in rows for p in permutations(vars)))
def write(d,name):
 p=Path(name)
 p.write_text(''.join(' '.join(k)+'\n'for k in d.values()))
 print(name,len(d),sum(len(s[0])for s in d.values()),' '.join(d))
