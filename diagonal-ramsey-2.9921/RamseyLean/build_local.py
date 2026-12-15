"""Compile in dependency order with at most one local Lean process at a time.

Invoke with lake env python3 -B build_local.py from the project directory
after fetching the mathlib cache. --list checks the graph without compiling.
"""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import subprocess
import sys

roots = ("Overlaps", "Reduction", "Subthree")
target = Path(".lake/build/lib/lean")
modules = sorted([Path(x + ".lean") for x in roots] +
                 [f for folder in ("Subthree", "Overlaps") for f in Path(folder).rglob("*.lean")])
files = {".".join(f.with_suffix("").parts): f for f in modules}
imports = re.compile(r"^(?:public )?import ((?:Overlaps|Subthree|Reduction)[\w.]*)\s*$", re.M)
graph = {name: imports.findall(f.read_text(encoding="utf-8")) for name, f in files.items()}
order = list(TopologicalSorter(graph).static_order())
if set(order) != set(files):
    raise ValueError(f"Missing modules: {set(order) - set(files)}")
reachable = set(roots)
for name in reversed(order):
    if name in reachable:
        reachable.update(graph[name])
if reachable != set(order):
    raise ValueError(f"Unreachable modules: {set(order) - reachable}")
if sys.argv[1:] == ["--list"]:
    print("\n".join(order))
    raise SystemExit(0)
for i, name in enumerate(order, 1):
    src = files[name]
    dest = target / src.with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print(f"[{i}/{len(order)}] {name}", flush=True)
    subprocess.run(["lean", "-j", os.environ.get("LEAN_NUM_THREADS", "2"),
                    "-o", dest, src], check=True)
print(f"Compiled all {len(order)} modules from source.")

