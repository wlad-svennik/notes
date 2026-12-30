"""Reject any missing or additional declaration, or nonstandard axiom."""
import re,sys
from pathlib import Path
if not __debug__:
    raise SystemExit('Please enable Python assertions.')
src=Path('Audit.lean').read_text()
expected=re.findall(r'^#print axioms (\S+)',src,re.M)
assert len(expected)==len(set(expected))==192
actual={}
for line in Path(sys.argv[1]).read_text().splitlines():
    entry=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    assert entry is not None,line
    k,vs=entry.groups()
    assert k not in actual
    axioms=set(vs.split(', ')) if vs else set()
    assert axioms<={'propext','Classical.choice','Quot.sound'}, (k,axioms)
    actual[k]=axioms
assert set(expected)==set(actual)
empty=sum(not x for x in actual.values())
print(f'{len(actual)} declarations checked. {empty} are axiom-free. All others use only standard Lean axioms.')
