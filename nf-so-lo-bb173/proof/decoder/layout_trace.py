"""Trace each virtual branch through the compact decoder table."""
from pathlib import Path
from collections import defaultdict, Counter
import sys



def inspect(name, detail=False):
    p = Path(name)
    tag,word,*s = p.with_suffix('.layout').read_text().splitlines()[-1].split()
    cost,root,head,reset,comp,*trans = map(int,s)
    assert len(trans)==2*(cost-(comp<0))
    chars='ABCZ*+'
    states=defaultdict(set)
    definitions=defaultdict(set)
    histogram=Counter()
    leaves=[]
    def child(q,path):
        i=len(path)-1
        for step in range(1,60):
            assert 0 <= i < len(path)
            bit=int(path[i])
            if q==2 and bit:
                q,i=reset,i-1
            else:
                assert q>=6,(q,path,i)
                target=trans[2*(q-6)+bit]
                q,i=abs(target),i+(1 if target>=0 else -1)
            if i==len(path):
                histogram[step]+=1
                return q
        raise ValueError(path)
    def trace(expr,q,path):
        ch=next(expr)
        if ch!='(':
            assert chars[q]==ch
            if ch in "BC":assert path[-1]=="1"
            if ch=="A":assert path[-1]=="0"
            leaves.append(ch)
            return ch
        assert q>=6
        a=trace(expr,child(q,path+'1'),path+'1')
        b=trace(expr,child(q,path+'0'),path+'0')
        assert next(expr)==')'
        subtree='('+a+b+')'
        states[q].add(subtree)
        definitions[subtree].add(q)
        return subtree
    # Match the five low-order path bits in the C++ layout checker.
    # The independent full controller check uses literal tape windows.
    assert trace(iter(word),root,'10010')==word
    assert ''.join(leaves)==''.join(Path('../source/word.txt').read_text().splitlines())
    n=len(leaves)
    header='(Z(C(*+)))' 
    assert trace(iter(header),head,'10101')==header
    assert ''.join(leaves[n:])=='ZC*+'
    print(name,'symbols',n,'fork occurrences plus header',n-1+3)
    # Check the two short reset paths used outside the decoder.
    def travel(q, word, start, stop, goal):
        j=start
        for _ in range(85):
            if j==stop:
                return q==goal
            if not (0 <= j < stop):
                return False
            bit=(word>>j)&1
            if q==2 and bit:
                q=reset
                j-=1
            elif q>=6:
                v=trans[2*(q-6)+bit]
                q=abs(v)
                j+=1 if v>=0 else -1
            else:
                return False
        return False
    assert reset in states
    assert travel(reset,0,3,4,4) and travel(reset,3,0,2,3)
    assert comp == -1
    print('Reset uses existing fork',reset,*sorted(states[reset]))
    print('Comparison uses its own state, checked in the complete controller trace.')
    print('Distinct subtrees',len(definitions),'distinct (state,subtree) pairs',sum(map(len,states.values())))
    print('States at forks',len(states),'auxiliary only',cost-len(states),'total',cost)
    print('States with multiple subtrees',sum(len(s)>1 for s in states.values()),'crossing lengths',sorted(histogram.items()))
    assert len(states)+1==cost
    if detail:
        for q,v in sorted(states.items()):
            if len(v)>1:print('decoder',q,'->',*sorted(v))
    return cost

if __name__=='__main__':
    for name in sys.argv[1:]:
        if name!='-v': inspect(name,'-v' in sys.argv)
