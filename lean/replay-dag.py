#!/usr/bin/env python3
"""Independent clean Lean build and official kernel replay in import-DAG order."""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import sys

mods = sys.argv[1:]
if not mods or len(mods) != len(set(mods)):
    raise SystemExit("empty or repeated module list")
if any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m) for m in mods):
    raise SystemExit("unexpected module name")
declared = set(mods)
deps = {}
for m in mods:
    src = Path(m + ".lean")
    if not src.is_file() or Path(m + ".olean").exists():
        raise SystemExit(f"missing or non-clean source: {m}")
    imports = set(re.findall(r"^\s*(?:(?:public|private)\s+)?import\s+([A-Za-z0-9_.]+)", src.read_text(), re.M))
    missing = [i for i in imports if i.startswith("Fractal") and i not in declared]
    if missing:
        raise SystemExit(f"unlisted local dependencies for {m}: {missing}")
    deps[m] = imports & declared

workers = max(1, min(4, os.cpu_count() or 1))
print(f"Independent replay: {len(mods)} modules; {workers} parallel workers", flush=True)
def run(m):
    b = subprocess.run(["lean", "-o", m+".olean", m+".lean"], capture_output=True, text=True)
    out = f"BUILD {m}\n{b.stdout}{b.stderr}"
    if b.returncode:
        return False, out
    c = subprocess.run(["leanchecker", m], capture_output=True, text=True)
    out += f"\nCHECK {m}\n{c.stdout}{c.stderr}"
    return c.returncode == 0, out

pending = set(mods)
done = set()
running = {}
with cf.ThreadPoolExecutor(max_workers=workers) as ex:
    while pending or running:
        for m in mods:
            if len(running) >= workers:
                break
            if m in pending and deps[m] <= done:
                pending.remove(m)
                running[ex.submit(run,m)] = m
        if not running:
            raise SystemExit(f"dependency cycle: {sorted(pending)}")
        completed, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
        for f in completed:
            m = running.pop(f)
            ok, out = f.result()
            print(out, flush=True)
            if not ok:
                raise SystemExit(f"build or independent replay failed: {m}")
            done.add(m)
assert done == declared
print(f"PASS clean build and independent replay: {len(done)}/{len(mods)}", flush=True)
