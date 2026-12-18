"""Rebuild the table from the previous controller and the new decoder layout."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
layout = json.loads((here/'layout.json').read_text())
word = ''.join((here/'word.txt').read_text().splitlines())
if layout['tree'].replace('(','').replace(')','') != word:
    raise ValueError('Wrong word')
decoder = sorted(set(range(70,112)) - {75,76,92,93}) + list(range(131,145))
if len(decoder) != len(layout['actions']):
    raise ValueError('Decoder size mismatch')
# Terminals A, B, C, Z, *, + precede the numbered decoder nodes.
# A and B share an entry and are distinguished by the incoming bit.
physical = [69,69,61,60,62,52] + decoder
table = {}
for line in (here/'reference146.tm').read_text().splitlines():
    q,b,w,m,r = line.split()
    if int(q) not in decoder and int(q) < 145:
        table[int(q),int(b)] = int(w),m,int(r)
table[44,0] = 0,'L',145
for q,pair in zip(decoder,layout['actions'],strict=True):
    for bit,v in enumerate(pair):
        if bit == 1 and v == 5:
            table[q,bit] = 0,'L',9
        else:
            table[q,bit] = bit, 'R' if v<0 else 'L', physical[abs(v)]
table[117,0] = 0,'L',physical[layout['entry']]
table[63,1] = 1,'L',physical[layout['header']]
table[61,1] = 1,'R',physical[layout['reset']]
table[120,1] = 1,'R',physical[layout['compare']]
result = ''.join(f'{q} {b} {w} {m} {r}\n' for (q,b),(w,m,r) in sorted(table.items()))
if result.encode('ascii') != (here/'machine.tm').read_bytes():
    raise ValueError('Different table')
print(f'{len(word)} symbols, {len(decoder)} decoder states, {len(table)//2} working states. Exact table match.')
