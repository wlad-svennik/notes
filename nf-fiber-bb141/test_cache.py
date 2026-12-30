"""Exercise an independent cache under a temporary directory."""
import io
from contextlib import redirect_stdout
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import lean_cache as c


def test(root):
    c.CACHE = root/'cache'
    src = root/'src'
    src.mkdir()
    (src/'Input.lean').write_text('def str : String := include_str "word.txt"\n')
    (src/'Other.lean').write_text('def other : Nat := 3\n')
    (src/'Use.lean').write_text('import Input\nimport Other\ndef pair := (str, other)\n')
    (src/'word.txt').write_text('A')
    def run(i, hits, options=None):
        out = root/str(i)
        with redirect_stdout(io.StringIO()) as output:
            env = c.cached_build(src,out,'Use',2,options)
        print(output.getvalue().strip())
        assert f'{hits}/3 modules restored' in output.getvalue()
        subprocess.run(['leanchecker','Use'],cwd=src,env=env,check=True)
    run(1,0)
    run(2,3)
    (src/'word.txt').write_text('B')
    run(3,1)
    run(4,1,{'Other':['-DautoImplicit=false']})
    (src/'Use.lean').write_text('import Input\nimport Other\ndef pair := (other, str)\n')
    run(5,2)
    (src/'word.txt').write_text('A')
    (src/'Use.lean').write_text('import Input\nimport Other\ndef pair := (str, other)\n')
    run(6,3)
    key = c.plan(src,'Use',{},None)[2]['Use']
    (key/'module.olean').write_bytes(b'corrupt')
    try:
        run(7,3)
    except RuntimeError as e:
        assert 'Damaged cache' in str(e)
    else:
        raise AssertionError('corrupt cached object was accepted')
    print('Cache invalidation, reuse and damage checks passed.')


if __name__ == '__main__':
    with TemporaryDirectory() as d:
        test(Path(d))
