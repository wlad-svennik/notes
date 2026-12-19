"""A restricted lower bound from a vertex cover of legal one-bit shares."""
from pathlib import Path
from collections import defaultdict

def vertices(word):
    incoming=defaultdict(set)
    def visit(stream,side):
        tok=next(stream)
        if tok!='(':return tok
        pair=(visit(stream,1),visit(stream,0))
        assert next(stream)==')'
        incoming[pair].add(side)
        return pair
    visit(iter(word),0)
    visit(iter('((Z(C*))+)'),1)
    return incoming

def show(q):
    if type(q)==str:return q
    return '('+show(q[0])+show(q[1])+')'

def child(q,k):
    if type(q)==tuple: return q[k]
    if q=='C' and k==0:return 'Z'
    return None

def matching(word,explain=True,assigned=None,omit=()):
    incoming=vertices(word)
    left=[q for q in incoming if q not in omit and incoming[q]=={1}]
    right=[q for q in incoming if q not in omit and incoming[q]=={0}]
    def compatible(i,j,k):
        if i[k]==j[k]:return True
        return any((a!=i and b!=j) and
                   child(a,k)==i[k] and child(b,k)==j[k] for a,b in incoming)
    adj={x:[y for y in right if compatible(x,y,0) and compatible(x,y,1)] for x in left}
    if assigned is not None:
        states,trans=assigned
        parse=lambda expr: expr if expr in 'ABCZ*+' else decode(iter(expr))
        def decode(stream):
            ch=next(stream)
            if ch!='(':return ch
            a=decode(stream)
            b=decode(stream)
            assert next(stream)==')'
            return a,b
        actual={q:[parse(x) for x in v] for q,v in states.items()}
        assert set(x for subs in actual.values() for x in subs)==set(incoming)
        assert sum(map(len,actual.values()))==len(incoming)
        for q,subs in actual.items():
            if len(subs)==1:continue
            assert len(subs)==2
            x,y=subs
            if y in left:x,y=y,x
            assert y in adj[x]
            for k in (0,1):
                if x[k]==y[k]:continue
                relay=trans[2*(q-6)+1-k]
                assert relay<0 and any(a!=x and b!=y and child(a,k)==x[k] and child(b,k)==y[k] for a,b in actual[-relay])
    match={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in match or augment(match[y],seen):
                match[y]=x
                return True
        return False
    for x in left:augment(x,set())
    a=set(left)-set(match.values())
    while True:
        b={y for x in a for y in adj[x]}
        c=a|{match[y] for y in b}
        if a==c:break
        a=c
    cover=(set(left)-a)|b
    assert len(cover)==len(match)
    assert all(x in cover or y in cover for x,ns in adj.items() for y in ns)
    if explain:
        print('Distinct forks',len(incoming),'1-only',len(left),'0-only',len(right),'edges',sum(map(len,adj.values())))
        print('Matching size',len(match),'cover size',len(cover),'restricted floor',len(incoming)-len(cover))
        print('Cover',*sorted(map(show,cover)))
    return len(incoming)-len(cover)

def direct_comparison(word):
    # The search permits a replacement for the dedicated state only at
    # a fork with left-left = * and right-left = (B*).
    def left(x):
        return child(x,0)
    return [f for f in vertices(word) if left(left(f))=='*' and left(child(f,1))==('B','*')]
