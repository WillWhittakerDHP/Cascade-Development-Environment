"""E9: concurrent selects, an open, a reconcile and an export on one WD (8 processes at once)."""
import sys, json, subprocess; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e9_main"); s0 = OUT / "tmp" / "e9_s0.json"; cl("bank", "export", main, s0, check=0)
br = fresh("e9_br"); cl("bank", "branch", s0, br, "--branch", "iso", check=0); draw(br, "PB", "BB", seed="b")
bs = OUT / "tmp" / "e9_b.json"; cl("bank", "export", br, bs, check=0)
for i in range(5): prereg(main, f"P{i}", f"B{i}", seed=f"s{i}", domains=("water", "fire", "air"))
cmds = [["bank", "select", main, f"P{i}"] for i in range(5)] + [["bank", "reconcile", main, bs], ["bank", "export", main, OUT / "tmp" / "e9_x.json"], ["bank", "status", main]]
ps = [subprocess.Popen(["python3", "-I", "-B", str(LAB / "bin/cascadelab"), *map(str, c)], env=ENV, cwd=str(LAB), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for c in cmds]
print("rcs", [p.wait() for p in ps])
st = cl("bank", "status", main)[1]
print("ok", st["ok"], "events", [e[1] for e in st["events"]])
fam = [f for b in coll(main)["batches"] for f in [x["family"] for x in b["selected"]]]
print("batches", [b["id"] for b in coll(main)["batches"]], "dup families across batches:", len(fam) != len(set(fam)), "conflicts", [c["kind"] for c in st["conflicts"]])
