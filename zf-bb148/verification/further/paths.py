from check import *
from pathlib import Path
t,n,_=read_table(Path('machine.tm').read_bytes())
graph=compile_rows(Path('word.txt').read_text().splitlines())
def start(q,j,x):return q,j,sum(v<<i for i,v in enumerate(x))
def stop(a,b):print(*a,*b)
dig,st=closure(t,n,graph,masks(graph),(start,stop))
