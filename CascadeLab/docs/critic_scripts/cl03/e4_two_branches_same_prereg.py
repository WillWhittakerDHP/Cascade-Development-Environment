"""E4: two isolated branches (same default-style branch name) register the SAME prereg_id with DIFFERENT bytes and
different batch IDs.  Reconcile flags no prereg collision for the second branch, and the second branch's
preregistration bytes are silently not stored (the first file is kept)."""
import sys, json, hashlib; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e4_main"); s0 = OUT / "tmp" / "e4_s0.json"; cl("bank", "export", main, s0, check=0)
snaps = []
for i, (batch, seed) in enumerate((("BA", "a"), ("BB", "b"))):
    br = fresh(f"e4_br{i}"); cl("bank", "branch", s0, br, "--branch", "agent", check=0)
    draw(br, "P-shared", batch, seed=seed, participant=f"agent{i}")
    s = OUT / "tmp" / f"e4_b{i}.json"; cl("bank", "export", br, s, check=0); snaps.append((br, s))
for br, s in snaps:
    rc, r, err = cl("bank", "reconcile", main, s)
    print("reconcile", br.name, rc, [c["kind"] for c in r["conflicts"]], err)
stored = (main / "prereg" / "branch-agent" / "P-shared.json").read_bytes()
for br, _ in snaps:
    print(br.name, "prereg bytes stored in main:", hashlib.sha256((br / "prereg" / "P-shared.json").read_bytes()).hexdigest() == hashlib.sha256(stored).hexdigest())
st = cl("bank", "status", main)[1]
print("status conflicts:", st["conflicts"])
# relocation of main: are reconciled branch preregistration bytes portable?
s = OUT / "tmp" / "e4_main.json"; cl("bank", "export", main, s, check=0)
S = json.loads(s.read_text()); print("snapshot prereg_files:", list(S["prereg_files"]), "protected kinds:", sorted({x["kind"] for x in S["protected"]}))
re = fresh("e4_reloc"); cl("bank", "restore", s, re, check=0)
print("relocated main has branch prereg dir:", (re / "prereg" / "branch-agent").exists())
