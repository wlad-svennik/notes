#!/usr/bin/env python3
"""Read all 276 actions back out of the Lean proof export and compare the .tm bytes.

This is an extra identity check. It only reads the restricted syntax of the
explicit array definition. It does not attempt to check proofs or reduce tactics.
"""
from array import array
from functools import lru_cache
import hashlib, json, re, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent

def read_literal(path):
    names={0:''}
    offsets=array('Q')
    target=None
    pattern=re.compile(rb'[,\{]"ie":([0-9]+)')
    pos=0
    with path.open('rb') as stream:
        for line in stream:
            if line.startswith(b'{"in"'):
                r=json.loads(line)
                if 'str' in r:
                    e=r['str']
                    prefix=names.get(e['pre'])
                    if prefix is not None:
                        names[r['in']]=prefix+'.'+e['str'] if prefix else e['str']
            elif line.startswith(b'{"def"'):
                d=json.loads(line)['def']
                if names.get(d['name'])=='AxCount138.literal':
                    target=d['value']
                    break
            else:
                m=pattern.search(line)
                if m:
                    if int(m[1])!=len(offsets):
                        raise ValueError('Nonsequential expression indices')
                    offsets.append(pos)
            pos+=len(line)
        if target is None:raise ValueError('AxCount138.literal not found')
        @lru_cache(None)
        def expr(index):
            stream.seek(offsets[index])
            obj=json.loads(stream.readline())
            if obj['ie']!=index:raise ValueError('Bad expression index')
            return obj
        def decode(index,env=()):
            r=expr(index)
            if 'bvar' in r:return env[r['bvar']]
            if 'natVal' in r:return int(r['natVal'])
            if 'const' in r:return (names[r['const']['name']],)
            if 'letE' in r:
                t=r['letE']
                return decode(t['body'],(decode(t['value'],env),)+env)
            if 'app' in r:
                t=r['app']
                return decode(t['fn'],env)+(decode(t['arg'],env),)
            raise ValueError('Unexpected syntax in array definition')
        table=decode(target)
    instruction=('NFCS.Binary.Instr',)
    if table[0]!='NFCS.Binary.Table.mk' or len(table)!=2 or table[1][:2]!=('List.toArray',instruction):
        raise ValueError('Expected an explicit array of binary instructions')
    node=table[1][2]
    out=[]
    while node!=('List.nil',instruction):
        if node[:2]!=('List.cons',instruction):raise ValueError('Malformed list')
        _,_,item,node=node
        constructor,write,move,numeral=item
        if constructor!='NFCS.Binary.Instr.mk':raise ValueError('Unexpected constructor')
        w={('Bool.true',):1,('Bool.false',):0}[write]
        direction={('NFCS.Binary.Move.left',):'L',('NFCS.Binary.Move.right',):'R'}[move]
        _,_,n,_=numeral
        if numeral!=('OfNat.ofNat',('Nat',),n,('instOfNatNat',n)) or not isinstance(n,int):
            raise ValueError('Unexpected natural-number expression')
        q,b=divmod(len(out),2)
        out.append(f'{q} {b} {w} {direction} {n}\n')
    if len(out)!=276:raise ValueError('Expected exactly 276 actions')
    return ''.join(out).encode('ascii')

def check(path,table):
    raw=read_literal(path)
    if raw!=table.read_bytes():raise ValueError('Mismatch between the proof export and the supplied table')
    print('Recovered all 276 instructions from AxCount138.literal in the proof export.')
    print('Exact byte match to machine.tm. SHA-256',hashlib.sha256(raw).hexdigest(),flush=True)

if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'certificate.ndjson', HERE.parent/'proof'/'machine.tm')
