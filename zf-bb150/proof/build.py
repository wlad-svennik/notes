"""Clean build of the ZF Fusion 150 verification with Lean 4.35.0."""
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
    "machine.tm": "3da3db7f7fcf4cd0f223ec5fcd0decc2d3c1fa6d22adec6f4f072a1d31607714",
    "word.txt": "6185e2939463673fbe9cf1046ba93318b319b2c683579421b2df9df265d0c07d",
}
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
def inputs():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if "version 4.35.0," not in version:
        raise SystemExit("Use the release in lean-toolchain")
    for file, expected in HASHES.items():
        digest = hashlib.sha256((SRC / file).read_bytes()).hexdigest()
        if digest != expected:
            raise SystemExit(f"Input mismatch in {file}")
        print(file, "SHA-256", digest, flush=True)
    modules = {f.stem: f.read_text(encoding="utf-8") for f in SRC.glob("*.lean")}
    graph = {}
    todo = ["Verified150"]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        graph[name] = [i for i in IMPORT.findall(modules[name]) if i in modules]
        todo.extend(graph[name])
    if set(modules) != set(graph):
        raise SystemExit(f"Unreferenced files: {sorted(set(modules)-set(graph))}")
    def closure(name):
        reached = set()
        waiting = [name]
        while waiting:
            x = waiting.pop()
            if x not in reached:
                reached.add(x)
                waiting.extend(graph[x])
        return reached
    # Keep the small-model extraction independent of the large realization.
    assert not (closure("FromMachine") & {"Universe150", "Stages150", "Realization150",
                                         "Collapse150", "ZFUniverse"})
    assert not (closure("Realization150") & {"ZFSyntax", "ZFAxioms", "FromMachine"})
    print("Separate import paths for graph extraction and realization.", flush=True)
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
    text=(OUT/'Verify.log').read_text()
    print(text)
    for name in ['word_matches','roundtrip','halt_instruction']:
        assert f"'FusionSearch.{name}' does not depend on any axioms" in text
    assert "'FusionSearch.table_checked' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
    allowed = {"propext","Classical.choice","choice","Quot.sound"}
    targets = {
        "ImagePoints":["ImagePoints.fusion","ImagePoints.inverse"],
        "PointModel":["Fusion.point_equivalence"],
        "Universe150":["Fusion.Universe.table_action", "Fusion.Universe.graph_mem"],
        "Stages150":["Fusion.Universe.realization"],
        "Realization150":["Fusion.Universe.concrete", "Fusion.Universe.consistent","Fusion.Universe.runs_forever"],
        "ZFSyntax":["ZF150.sound"],
        "ZFAxioms":["ZF150.no_refutation"],
        "Collapse150":["Fusion.Collapse.ext","Fusion.Collapse.mem_sup","Fusion.Collapse.inductionV"],
        "ZFUniverse":["Fusion.Collapse.model"],
        "Maximal":["ImagePoints.Sep.world"],
        "Codes":["Internal.storage","Internal.selector"],
        "Bundle":["Internal.bundle"],
        "Inductive150":["Internal.Seed.minimal"],
        "Power150":["Internal.power"],
        "FromMachine":["Internal.infinity","Internal.model","Internal.from_nonhalt","Internal.refutation_halts"],
        "Verified150":["Fusion.table_elements","Fusion.reader_bound","Fusion.consistent_ZF","Fusion.halts_iff_refutation","Fusion.literal_iff","Fusion.small_model_iff","Fusion.verified150"],
    }
    for m,names in targets.items():
        labels=(OUT/(m+".log")).read_text().splitlines()
        for name in names:
            line=next(t for t in labels if t.startswith("'"+name+"' "))
            if "does not depend on any axioms" not in line:
                assert "depends on axioms: [" in line and line.endswith("]"),line
                assert set(line.split("[",1)[1][:-1].split(", ")) <= allowed,line
            print(line)
    print("theorem Fusion.verified150 :" + (OUT/"Verified150.log").read_text().split("theorem Fusion.verified150 :",1)[1].split(" :=\n",1)[0])
    print("Axiom audit passed.")

def replay(graph):
    # Limit peak memory by releasing imported environments between batches.
    modules = list(graphlib.TopologicalSorter(graph).static_order())
    replayed = []
    print("Replaying all project modules with leanchecker.", flush=True)
    def replay_batch(batch):
        return subprocess.check_output(["leanchecker", "--verbose", *batch],
                                       cwd=SRC, env=ENV, text=True, stderr=subprocess.STDOUT)
    batches = [modules[i:i+18] for i in range(0, len(modules), 18)]
    with futures.ThreadPoolExecutor(min(JOBS, 3)) as pool:
        for report in pool.map(replay_batch, batches):
            replayed.extend(re.findall(r"^replaying (\w+)$",report,re.M))
            print(report, end="", flush=True)
    assert set(modules) <= set(replayed),sorted(set(modules)-set(replayed))
    print("Kernel replay passed.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    graph = inputs()
    OUT.mkdir(exist_ok=True, parents=True)
    (OUT / "dependencies.json").write_text(json.dumps(graph, indent=2))
    build(graph)
    audit()
    if os.environ.get("REPLAY", "1") == "1":
        replay(graph)
