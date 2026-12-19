"""Compare the two 160-state projects after building each separately."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
projects = [root, root / "variant178"]
outputs = [Path(arg).resolve() for arg in sys.argv[1:]] or [d/"build" for d in projects]
if len(outputs) != 2:
    raise SystemExit("Give both build directories or neither.")


def inspect_pair(index, file, module, condition):
    project = projects[index]
    if not (outputs[index] / 'Verify160.olean').exists():
        raise SystemExit("Build each project separately first.")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for src in ("machine.tm", "word.txt", module + ".lean"):
            shutil.copyfile(project/"source"/src, work/src)
        def check():
            return subprocess.run(
                ["lean", "-j1", "-DElab.async=false", str(work / (module + ".lean"))],
                cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                env=dict(os.environ, LEAN_PATH=str(outputs[index]), LEAN_NUM_THREADS="1"))
        ok = check()
        if ok.returncode:
            raise SystemExit(ok.stdout[:500])
        shutil.copyfile(projects[1-index]/"source"/file, work/file)
        fail = check()
        if fail.returncode != 1 or condition not in fail.stdout or "error" not in fail.stdout:
            raise SystemExit("Unexpected result in " + module + "\n" + fail.stdout[:500])
        print(f"{179-index} symbols, {file} accepted for this version and rejected after swapping.")


if __name__ == "__main__":
    a, b = [(p/'source'/'machine.tm').read_text().splitlines() for p in projects]
    changes = [i for i in range(len(a)) if a[i] != b[i]]
    print(f"{len(changes)} changed transitions in {len({i//2 for i in changes})} working states.")
    for index in (0,1):
        inspect_pair(index, 'machine.tm', 'Published', 'machine = (160, Probe.table)')
        inspect_pair(index, 'word.txt', 'Verify160', 'String.ofList (List.flatMap')
