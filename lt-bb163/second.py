"""Optional comparison against the original, unpacked LT164-evidence archive.
Pass a trusted local copy. The verifier imports Python code from that archive.
"""
from pathlib import Path
import hashlib,sys,shutil,tempfile
if not __debug__: raise RuntimeError("Assertions are required")
here=Path(__file__).resolve().parent
def digest(s): return hashlib.sha256(s).hexdigest()
def adapt(source,target,pairs):
    data=source.read_bytes()
    assert digest(data)==known[source.name],source
    text=data.decode()
    for old,new in pairs:
        assert old in text,old
        text=text.replace(old,new)
    target.write_text(text)
known={'physical.py': 'a09a4f830872a3fba7591196c4453a18428c28876fc5c65483512cc80f70025f', 'check.py': '061199d6b5e4fbb0e14e7d97cd2a577e189a1e1793977b12399ac56189573ee1', 'operators.py': 'ae3720cb62d2eca159e6e7b1c8a27b185aebe44b50a7651065e76b09febebb99', 'literal.py': '5032aaf55b03b528b362b9c5a829698a757e44be239056883f7faf542a7fba0a'}
def main():
    ev=Path(sys.argv[1]).resolve()
    qc=ev/'micro/challenge/qc0-164'
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        changes=[('443','444'),('9,0,30,0','9,0,31,0')]
        adapt(qc/'physical.py',folder/'physical.py',changes+[('598:040b','342:040b')])
        adapt(qc/'check.py',folder/'original.py',[])
        adapt(qc/'operators.py',folder/'operators.py',[])
        adapt(ev/'audit/literal.py',folder/'literal.py',changes+[
            ('598>>','342>>'),('40-k','41-k'),('> 40','> 41'),('E(0,30)','E(0,31)'),('== 931','== 993')])
        sys.path.insert(0,tmp)
        import physical,original,literal
        t=physical.read(here/'LT163.tm')
        w=(here/'word.txt').read_text().split()
        assert len(t)==326 and t==literal.read_tm(here/'LT163.tm')
        sites,summary=original.coverage(t,w,432506)
        assert sites==(here/'sites.tsv').read_bytes()
        print("Original coverage",summary)
        print("Launch",literal.verify_boot_rows(w))
        print("File contract",literal.file_contract(t))
        cut=literal.bootstrap(t,432506)
        assert cut[0]==127 and cut[1]==39 and cut[3]==581
        stats=literal.control(t,w,cut)
        assert stats["positivity_tuples"]==197520 and stats["sites"]==2904
        print("Independent replay",stats)
if __name__=="__main__": main()
