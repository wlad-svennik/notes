"""Rebuild all eight rows and the entire literal table before checking the controller."""
from hashlib import sha256
from pathlib import Path
from assemble import build,encode
from check import closure,compile_rows,data_cases,engine,masks,read_table,startup
from formulas import word

db=[list(enumerate(x.split())) for x in Path('options.txt').read_text().splitlines()]
layout=Path('selected.layout').read_text()
tab,rows=build(layout,db)
assert rows==word and ('\n'.join(rows)+'\n').encode()==Path('word.txt').read_bytes()
assert list(map(len,rows))==[15,11,16,23,16,29,13,16]
tab.update({(67,0):(1,-1,10),(67,1):(0,-1,66),(66,1):(1,1,58)})
raw=encode(tab)
assert raw==Path('machine.tm').read_bytes()
print('Table SHA-256',sha256(raw).hexdigest())
tab,size,_=read_table(raw)
assert size==145 and len(tab)==290
print('States',size,'transitions',len(tab),'halt edge', (44,0),tab[44,0])
print('Row lengths',list(map(len,word)),'total',sum(map(len,word)))
print('Startup',startup(tab,size))
print('Engine rewrites',engine(tab),'register tests',data_cases(tab,size))
g=compile_rows(rows)
digits,stats=closure(tab,size,g,masks(g))
assert len(digits)==1989 and stats['phases']==2922 and stats['halt_routes']==1
print('Controller',stats)
