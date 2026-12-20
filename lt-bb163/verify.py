"""Finite verification of LT163. Run with Python 3.10 or newer."""
import os
from pathlib import Path
from hashlib import sha256
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
os.chdir(Path(__file__).resolve().parent)
import check
import assemble

def I(x,y):
    if type(x)==type(y)==int:
        return (x+y)*(x+y+1)+2*x
    return ('I',x,y)

def inc(x):
    return x+1 if type(x)==int else ('+',x)

def E(x,y): return inc(I(x,y))

def parse(row,a='a',b='b',c='c'):
    env=dict(A=a,B=b,C=c,Z=0)
    st=[]
    for s in row:
        if s in env:
            st.append(env[s])
        elif s=='+':
            st.append(inc(st.pop()))
        else:
            assert s=='*'
            y=st.pop()
            st.append(I(st.pop(),y))
    out,=st
    return out

def axioms():
    a,b,c="abc"
    def at(f,x): return I(x,f)
    def T(f): return I(f,0)
    def L(x): return at(c,x)
    def N(x): return at(T(c),E(b,x))
    def S(x): return at(1,x)
    def F(x,y): return at(0,E(y,x))
    def D(x,y,z): return at(0,S(E(y,E(x,z))))
    h=at(T(c),0)
    t=E(b,a)
    return [
        I(L(h),D(L(0),L(S(h)),L(b))),
        E(I(c,b),I(at(a,c),at(a,b))),
        I(F(S(b),a),F(F(S(b),S(a)),b)),
        I(b,D(a,a,b)),
        E(I(c,b),E(I(c,a),I(b,a))),
        I(at(T(a),E(b,0)),b),
        E(I(c,a),I(E(b,a),at(E(0,c),b))),
        I(at(I(a,c),b),L(at(a,b))),
        I(F(S(b),F(c,S(t))),D(0,F(t,S(b)),c)),
        I(N(S(a)),L(N(a))),
        I(E(at(a,b),L(b)),at(E(a,c),b)),
    ]

def main():
    raw=Path("LT163.tm").read_bytes()
    assert sha256(raw).hexdigest()=="02579dc8560cd02925482ae23cc1eabe2abc442f14676b08c1ed8fc75e4a9d71"
    table,n,_=check.read_table(raw)
    assert n==163
    rows=Path("word.txt").read_text().split()
    assert [parse(w) for w in rows]==axioms()
    assert len(rows)==11 and sum(map(len,rows))==217 and 'C' in rows[-1]
    line=Path("selected.layout").read_text()
    rebuilt,prog=assemble.build(line,[[(0,w)] for w in rows])
    assert prog==rows and assemble.encode(rebuilt)==raw and int(line.split()[2])==70
    print("All eleven formulas and 326 transitions match.")
    print("Startup",check.startup(table,n))
    F=[parse(w,a,0,41-a) for a in range(9,-1,-1) for w in rows]
    assert len(F)==110 and min(F)==min(F[:-2])==28 and E(F[-1],0)>41
    assert max(x.bit_length() for x in F)==1385
    assert E(0,31)==993
    def P(x,y): return (x+y)*(x+y+1)//2+y
    assert P(6,P(2,0))==48 and P(1,P(0,0))==1
    observations=[x+1 for x in F[:-2][::-1]]+[994,6]
    assert len(observations)==110 and 2 not in observations
    assert check.engine(table)==13
    print("Counter samples",check.data_cases(table,n))
    g=check.compile_rows(rows)
    digits,stats=check.closure(table,n,g,check.masks(g))
    assert stats['instructions']==2904 and stats['phases']==4266
    assert stats['longest_phase']==333 and len(set(digits.values()))==2620
    print("Controller",stats)
    print("Finite checks passed. The unbounded implications use the written argument.")

if __name__=="__main__": main()
