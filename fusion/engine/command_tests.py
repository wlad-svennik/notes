"""Small exact register-machine executions for the command identities in Bridge.md.

The cursor, comparison retry and reset tests below run the unaccelerated
instruction graph. For the axiom command we stop at the first row entry.
"""
from itertools import product
from pathlib import Path
from check import HALT, SLOTS, compile_rows
from crosscheck import pair as P

graph = compile_rows(Path('word.txt').read_text().splitlines())

def run(pc, stops, regs):
    for _ in range(200000):
        if pc in stops:
            return pc
        op, reg, targets = graph[pc]
        if op == '+':
            regs[reg] += 1
            pc = targets[0]
        elif regs[reg]:
            regs[reg] -= 1
            pc = targets[0]
        else:
            pc = targets[1]
    raise AssertionError('test exceeded step budget')

def file(**values):
    return dict.fromkeys(SLOTS, 0) | values

def commands():
    totals = [0,0,0]
    for j in range(4):
        for t, p, d, w, x in product(range(2), repeat=5):
            b = p+d
            hstar = 2*P(b,t)+1
            for h in sorted({0, 1, 2, hstar-1, hstar, hstar+1, hstar+3}):
                if j>=2 and (h>2 or w>0):
                    continue
                regs = file(T=t, B=p, C=h, W=P(j,P(d,w)), S=P(x,1))
                stop = run(8, {0, 30, HALT}, regs)
                if j==0:
                    totals[0] += 1
                    if h==2:
                        assert stop == HALT
                        continue
                    want = file(T=t, B=b, W=w, C=x, S=1)
                elif j==1:
                    totals[1] += 1
                    want = file(T=b if h==hstar else 0, W=w, C=x, S=1)
                else:
                    totals[2] += 1
                    want = file(R=j-2,B=b,C=h+1,W=w,T=2*P(h,0)+1,S=P(t,P(x,1)))
                assert stop == (0 if j<2 else 30) and regs==want, (j,t,h,b,w,regs,want)
    return totals

def resets():
    count = 0
    for n,t,p,w in product(range(2,12),range(3),range(3),range(3)):
        regs=file(C=n+1,T=t,B=p,W=w)
        assert run(0,{8,HALT},regs)==8
        assert regs==file(B=p,W=w+n+1,S=P(n+2,0))
        count+=1
    return count

if __name__ == '__main__':
    print('Command tests, observe / detach / axiom entry', *commands())
    print('Epoch reset tests',resets())
