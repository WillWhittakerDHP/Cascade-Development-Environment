#!/usr/bin/env python3
"""Validation measurements, row by row.  Each row is one process under a 5 GB address-space cap and a
120 s timeout; the harness prints one JSON line per row.
usage (from BENCH/, after `lake build benchvalid`): python3 -I run_valid.py OUT.jsonl"""
import json, os, resource, subprocess, sys, time
OUT = sys.argv[1]
EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".lake", "build", "bin", "benchvalid")
ROWS = []
def add(fam, sizes, paths):
    for N in sizes:
        for p in paths:
            ROWS.append((fam, N, p))
add("flat", [50, 100, 200, 400, 800], ["core", "table", "reuse", "fixed"])
add("flatpart", [100, 400, 800], ["core", "table"])
add("flatpart", [100, 200], ["fixed"])
add("deep", [100, 400, 1600, 3200], ["core", "table", "reuse"])
add("deep", [100, 200, 400], ["fixed"])
add("deepshuf", [100, 400, 800, 1600], ["core", "table"])
add("comb", [50, 100, 200], ["core"])
add("comb", [50, 100, 200, 400], ["table"])
add("comb", [50], ["fixed"])
add("wide", [5, 10, 20, 28], ["core", "table"])
add("wide", [5, 10], ["fixed"])
add("diamond", [5, 10, 14, 18], ["core"])
add("diamond", [5, 10, 20, 50, 100], ["table"])
add("diamond", [5, 10], ["fixed"])
add("diamondshuf", [10, 50, 100], ["table"])
add("diamondbad", [10, 14], ["core"])
add("diamondbad", [10, 50, 100], ["table"])
add("fanmu", [400, 800], ["core", "table"])
add("scope", [400, 800], ["core", "table"])
add("deepcycle", [100, 400, 800], ["core", "table"])
add("deepcycle", [100], ["fixed"])
add("diamondcycle", [3, 4, 5], ["core"])
add("diamondcycle", [3, 5, 20, 50], ["table"])
REPEAT = [("flat", 400, "table"), ("deep", 3200, "table"), ("diamond", 50, "table"), ("deepshuf", 800, "table"),
          ("flat", 400, "core")]
def lim(): resource.setrlimit(resource.RLIMIT_AS, (5 * 2**30, 5 * 2**30))
def run(argv):
    t0 = time.time()
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=120, preexec_fn=lim); out, rc = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or ""); rc = "timeout"
    return out, rc, round(time.time() - t0, 2)
with open(OUT, "a") as f:
    f.write(json.dumps({"start": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "machine": os.uname().machine,
                        "cpus": os.cpu_count()}) + "\n")
    for k, (fam, N, path) in enumerate(ROWS + [r for r in REPEAT for _ in range(3)]):
        rep = k >= len(ROWS)
        out, rc, wall = run([EXE, fam, str(N), path])
        got = False
        for line in out.splitlines():
            if line.strip().startswith("{"):
                rec = json.loads(line); rec.update({"rc": str(rc), "wall_s": wall, "repeat": rep}); f.write(json.dumps(rec) + "\n"); got = True
        if not got:
            f.write(json.dumps({"family": fam, "N": N, "path": path, "rc": str(rc), "wall_s": wall, "repeat": rep}) + "\n")
        f.flush()
    f.write(json.dumps({"end": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}) + "\n")
