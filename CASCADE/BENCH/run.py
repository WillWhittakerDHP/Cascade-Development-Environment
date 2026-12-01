#!/usr/bin/env python3
"""Whole-`ask` measurements, row by row.  Each row is one process under a 5 GB address-space cap and a
120 s timeout; the harness prints one JSON line per timed path.
usage (from BENCH/, after `lake build bench bench2 bench4 bench6`): python3 -I run.py OUT.jsonl"""
import json, os, resource, subprocess, sys, time
OUT = sys.argv[1]
TREES = {"candidate": os.path.join(os.path.dirname(os.path.abspath(__file__)), ".lake", "build", "bin")}
ROWS = [("bench", a) for a in (["fan", 16, 16], ["fan", 256, 256], ["coupled", 64, 64], ["coupled", 256, 256], ["attr", 8, 8],
                                ["attr", 12, 12], ["attrref", 6, 6], ["chain", 800, 3], ["cycle", 800, 3], ["treedfs", 127, 3],
                                ["clique", 8, 8], ["clique", 9, 8], ["wide", 4, 50], ["wide", 4, 100], ["wide", 4, 200],
                                ["wide", 4, 400], ["wide", 4, 1600], ["which", 10, 10])]
ROWS += [("bench4", a) for a in (["part", 800, 0], ["part", 3200, 0], ["partsame", 3200, 0], ["deep", 3200, 0],
                                 ["deepcycle", 3200, 0], ["fanmu", 0, 3200], ["which", 32, 32], ["whichcoupled", 32, 32])]
ROWS += [("bench2", a) for a in (["wideask", 4, 1000], ["wideask", 4, 10000])]
JOINT = ["idle_unsupplied", "packaged", "two_slots_ff", "two_slots_tt", "conservative", "missing_meaning"]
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
    for exe, args in ROWS:
        for tree, bindir in TREES.items():
            out, rc, wall = run([os.path.join(bindir, exe)] + [str(a) for a in args])
            for line in out.splitlines():
                if line.strip().startswith("{"):
                    try: rec = json.loads(line)
                    except Exception: rec = {"raw": line}
                    rec.update({"tree": tree, "exe": exe, "args": args}); f.write(json.dumps(rec) + "\n")
            f.write(json.dumps({"tree": tree, "exe": exe, "args": args, "path": "process", "rc": str(rc), "wall_s": wall}) + "\n"); f.flush()
    for name in JOINT:
        out, rc, wall = run([os.path.join(TREES["candidate"], "bench6"), name, "20"])
        for line in out.splitlines():
            if line.strip().startswith("{"): rec = json.loads(line); rec.update({"tree": "candidate", "wall_s": wall, "rc": str(rc)}); f.write(json.dumps(rec) + "\n")
        f.flush()
    f.write(json.dumps({"end": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}) + "\n")
