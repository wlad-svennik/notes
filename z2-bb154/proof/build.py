"""Clean build of the complete Z2_154 verification with Lean 4.35.0."""
import concurrent.futures as futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "source"
OUT = Path(os.environ.get("ZOUT", ROOT / "build")).resolve()
ENV = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(OUT))
JOBS = int(os.environ.get("NJ", "1"))
HASHES = {
    "machine.tm": "fe1399b0c705b7253278e8f452a987858158aa8e68f8ff521cae1d47652b1788",
    "word.txt": "c2edd0a981c999926a3b5880e943adfeef1723e825a75b03e6885a8de3a74cdd",
}
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
EXPECTED = (
    "table_checked", "halts_of_refutation", "refutation_of_halts", "checked_machine",
    "halts_iff_certificate", "nonhalting_iff_model", "nonhalting_iff_extensional",
    "end_to_end", "never_reaches_154",
)


def inputs():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    for file, expected in HASHES.items():
        digest = hashlib.sha256((SRC / file).read_bytes()).hexdigest()
        if digest != expected:
            raise SystemExit(f"Input mismatch in {file}")
        print(file, "SHA-256", digest, flush=True)
    modules = {f.stem: f.read_text(encoding="utf-8") for f in SRC.glob("*.lean")}
    graph = {}
    todo = ["Verify154"]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        graph[name] = [i for i in IMPORT.findall(modules[name]) if i in modules]
        todo.extend(graph[name])
    if set(modules) != set(graph):
        raise SystemExit(f"Unreferenced files: {sorted(set(modules)-set(graph))}")
    return graph


def compile_module(name):
    # Every project module is always elaborated anew, including the three
    # input-file readers. No .olean is supplied in the distribution.
    log = OUT / f"{name}.log"
    with log.open("w", encoding="utf-8") as stream:
        process = subprocess.run(
            ["lean", "-j1", "-DElab.async=false", "-o", str(OUT / f"{name}.olean"),
             str(SRC / f"{name}.lean")],
            cwd=SRC, env=ENV, stdout=stream, stderr=subprocess.STDOUT,
        )
    text = log.read_text(encoding="utf-8")
    if process.returncode or "sorryAx" in text or "declaration uses `sorry`" in text:
        raise SystemExit(f"{name} failed ({process.returncode})\n{text[-2000:]}")


def build(graph):
    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    waiting = []
    running = {}
    count = 0
    start = time.monotonic()
    with futures.ThreadPoolExecutor(JOBS) as pool:
        while order.is_active():
            waiting.extend(order.get_ready())
            while waiting and len(running) < JOBS:
                name = waiting.pop()
                running[pool.submit(compile_module, name)] = name
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                name = running.pop(task)
                task.result()
                count += 1
                order.done(name)
                print(f"{count}/{len(graph)}  {time.monotonic()-start:.1f}s  {name}", flush=True)
    print("All project modules compiled.", flush=True)


def audit():
    text = (OUT / "Verify154.log").read_text(encoding="utf-8")
    print(text, end="", flush=True)
    for name in EXPECTED:
        expected = f"'Z154.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in text.splitlines():
            raise SystemExit(f"Unexpected dependencies for {name}")
    for name in ("roundtrip", "word_matches", "halt_instruction"):
        if f"'Z154.{name}' does not depend on any axioms" not in text.splitlines():
            raise SystemExit(f"Unexpected dependencies for {name}")
    if "'Z154.shared_153' depends on axioms: [propext]" not in text.splitlines():
        raise SystemExit("Unexpected dependencies for shared_153")
    print("Axiom audit passed.", flush=True)


def replay(graph):
    # Limit peak memory by releasing imported environments between batches.
    modules = list(graphlib.TopologicalSorter(graph).static_order())
    print("Replaying all project modules with leanchecker.", flush=True)
    def replay_batch(batch):
        return subprocess.check_output(["leanchecker", "--verbose", *batch],
                                       cwd=SRC, env=ENV, text=True, stderr=subprocess.STDOUT)
    batches = [modules[i:i+18] for i in range(0, len(modules), 18)]
    with futures.ThreadPoolExecutor(min(JOBS, 3)) as pool:
        for report in pool.map(replay_batch, batches):
            print(report, end="", flush=True)
    print("Kernel replay passed.", flush=True)


if __name__ == "__main__":
    graph = inputs()
    OUT.mkdir(exist_ok=True, parents=True)
    (OUT / "dependencies.json").write_text(json.dumps(graph, indent=2))
    build(graph)
    audit()
    if os.environ.get("REPLAY", "1") == "1":
        replay(graph)
