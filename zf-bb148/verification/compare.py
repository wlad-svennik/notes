"""Check which numerical rules are carried over, independent of grouping for the decoder."""
from pathlib import Path
from formulas import word

def parse(w):
    s=[]
    for c in w:
        if c in 'ABCZ':
            s.append(c)
        elif c == '+':
            s.append(('+',s.pop()))
        else:
            assert c == '*'
            b,a=s.pop(),s.pop()
            s.append(('*',a,b))
    assert len(s)==1
    return s[0]
def swap(t):
    op,x,y=t
    assert op=='*'
    return op,y,x
def conclusion(t):
    inc,(op,x,y)=t
    assert (inc,op)==('+','*')
    return inc,(op,x,swap(y))
def read(name):
    return list(map(parse,(Path('origins')/(name+'.txt')).read_text().splitlines()))

z=list(map(parse,word))
old=read('ZF_150')
assert len(old)==9 and len(z)==8
assert z[:4]==[swap(old[0]),swap(old[7]),old[2],swap(old[3])]
assert z[5:]==[old[4],old[1],old[8]]
assert len(word[4])==16
for name in ('PA_144','Z2_145'):
    w=read(name)
    assert len(w)==8
    assert z[1:]==[w[3],w[0],w[1],w[2],w[4],w[6],conclusion(w[7])]
print('ZF 150 rows 6 and 7 replaced by row 5. Seven common rules with PA 144 and Z2 145.')
