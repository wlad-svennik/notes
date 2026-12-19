"""Optional mutation checks after build.py. Only temporary copies are altered."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
OUT = Path(os.environ.get("ZOUT", ROOT / "build")).resolve()


def rejection(module, file, old, new, expected):
    with tempfile.TemporaryDirectory(prefix="z158-") as directory:
        work = Path(directory)
        for name in ("machine.tm", "word.txt", module + ".lean"):
            shutil.copyfile(ROOT / "source" / name, work / name)
        target = work / file
        data = target.read_bytes()
        if not data.startswith(old):
            raise SystemExit("Unexpected original input")
        target.write_bytes(new + data[len(old):])
        # Run Lean directly. This bypasses the Python SHA-256 guard.
        proc = subprocess.run(
            ["lean", "-j1", "-DElab.async=false", str(work / (module + ".lean"))],
            env=dict(os.environ, LEAN_PATH=str(OUT)), cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if proc.returncode != 1 or "error" not in proc.stdout or expected not in proc.stdout:
            raise SystemExit(f"Unexpected outcome in {module}\n{proc.stdout[:500]}")
        print(f"{file}: {old!r} changed to {new!r}. Lean rejected the change in {module}.")


if __name__ == "__main__":
    rejection("Published", "machine.tm", b"0 0 1 R 38", b"0 0 0 R 38", "machine = (158, Probe.table)")
    rejection("Verify158", "word.txt", b"BC*", b"ZC*", "String.ofList (List.flatMap")
