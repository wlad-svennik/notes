"""One-command replay. No third-party packages. Enable assertions."""
import hashlib,os,subprocess,sys
from pathlib import Path
if not __debug__: raise SystemExit("Please run without -O")
os.chdir(Path(__file__).resolve().parent)
tm=Path("Z2_179.tm").read_bytes()
assert hashlib.sha256(tm).hexdigest()=="5fe6ab12ecd8864b61a9fce2d045caa01ae05f60a1268ffd3491b5b2e059ad34"
assert tm==Path("decoder/best.tm").read_bytes()
w=Path("decoder/best.word").read_text().split()
assert len(w)==16 and sum(map(len,w))==247
for i,word in enumerate(w,1):
    assert f'{i:2d}  {word}\n' in Path("Tape.md").read_text()
    assert '\\texttt{'+word+'}' in Path("Z2_179.tex").read_text()
# Derive the exact rows separately, in the emitted orientations.
def I(x,y):return x+y+'*'
def E(x,y):return I(x,y)+'+'
a,b,c,z='ABCZ'
o='Z+'
def h(x):return I(z,x)
def d(x,y,t):return I(o,E(E(x,y),t))
q=E(z,E(a,z))
witness=E(z,I(a,c))
L=E(z,I(z,o)); R=E(z,I(o,o))
assert w==[
 I(h(E(c,b)),E(h(c),h(b))),
 I(d(c,b,I(a,b)),d(c,b,I(a,c))),
 E(I(b,c),I(I(a,b),I(a,c))),
 I(c,I(L,E(c,b))),
 I(o,h(o)),
 I(I(E(c,a),b),E(I(c,b),I(a,b))),
 E(I(c,a),E(I(c,b),I(a,b))),
 I(a,d(c,c,a)),
 I(I(E(z,I(c,z)),b),E(c,b)),
 I(I(q,c),h(I(a,E(c,witness)))),
 I(I(a,I(b,c)),I(I(a,b),c)),
 I(I(a,h(c)),I(o,E(q,h(c)))),
 I(z,d(I(q,c),z,I(a,E(c,b)))),
 I(z,d(c,b,z)),
 I(I(R,E(c,b)),b),
 E(I(c,a),I(E(c,b),E(a,b)))]
print('Exact arithmetic schemata and artifact checks passed.',flush=True)
for script in ['replay.py','repack.py']:
    subprocess.run([sys.executable,'-B',script],check=True,cwd='decoder')
print('All finite checks passed.')
