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
    visit(iter('(Z(C(*+)))'),1)
    return incoming

def show(q):
    if type(q)==str:return q
    return '('+show(q[0])+show(q[1])+')'

def child(q,k):
    if type(q)==tuple: return q[k]
    if q=='C' and k==0:return 'Z'
    return None
