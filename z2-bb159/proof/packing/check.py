"""Compile and replay the fixed-tree packing bound separately from Verify159."""
import os, tempfile, subprocess, sys
from pathlib import Path

base = Path(__file__).resolve().parent
lean = base / "Packing.lean"
data = subprocess.check_output([sys.executable, "-B", str(base / "render.py")], text=True)
if data not in lean.read_text(encoding="utf-8"):
    raise SystemExit("Finite data does not match the layout")
print("DAG, slots and matching reproduced from selected.layout.", flush=True)
with tempfile.TemporaryDirectory() as target:
    env = dict(os.environ, LEAN_PATH=target, LEAN_NUM_THREADS="1")
    log = subprocess.check_output(
        ["lean", "-j1", "-DElab.async=false", "-o", str(Path(target)/"Packing.olean"), str(lean)],
        text=True, env=env, cwd=base)
    print(log, end="", flush=True)
    if "sorryAx" in log or "sorry" in log or "Packing159.optimum" not in log:
        raise SystemExit("Unexpected proof dependencies")
    subprocess.run(["leanchecker", "--verbose", "Packing"], env=env, cwd=base, check=True)
print("Fixed-tree bound replay passed.")
