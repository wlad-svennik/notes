"""Compare the complete local import closure of the original calculus."""
import hashlib
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
reference = root / 'reference'
proof = root / 'proof'
expected = {name: h for h, name in (s.split('  ') for s in (reference / 'calculus.sha256').read_text().splitlines())}
visited = set()

def check(name):
    if name in visited or name in ('Std', 'Init'):
        return
    visited.add(name)
    if name == 'Gate42':
        content = (proof / 'Original42.lean').read_bytes().replace(b'Original42', b'Gate42')
        if content != (reference / 'Gate42.lean').read_bytes():
            raise ValueError("Original rule file mismatch")
    else:
        content = (proof / (name + '.lean')).read_bytes()
    if hashlib.sha256(content).hexdigest() != expected[name + '.lean']:
        raise ValueError('Digest mismatch for ' + name)
    for dependency in re.findall(r'^import ([\w.]+)', content.decode(), re.M):
        check(dependency)

check('Gate42')
if set(expected) != {name + '.lean' for name in visited}:
    raise ValueError("Dependency closure mismatch")
print(f'All {len(visited)} original calculus modules match after restoring the original namespace.')
