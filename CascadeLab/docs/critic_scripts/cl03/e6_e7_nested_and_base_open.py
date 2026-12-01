"""E6: a branch cut from a branch can never be reconciled into main, even after its parent was reconciled.
E7: a branch that OPENS a batch reserved before the cut: reconcile's families_exposed omits it, main's ledger has no
opening event for it (reader-packet in main refused), status shows it opened only via the collection."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e6_main"); draw(main, "P0", "B0", seed="z")
s0 = OUT / "tmp" / "e6_s0.json"; cl("bank", "export", main, s0, check=0)
a = fresh("e6_a"); cl("bank", "branch", s0, a, "--branch", "A", check=0)
cl("bank", "open-batch", a, "B0", "--participant", "agentA", check=0)          # E7
sa = OUT / "tmp" / "e6_a.json"; cl("bank", "export", a, sa, check=0)
c = fresh("e6_c"); cl("bank", "branch", sa, c, "--branch", "C", check=0)
fc = draw(c, "PC", "BC", seed="c"); cl("bank", "open-batch", c, "BC", "--participant", "agentC", check=0)
sc = OUT / "tmp" / "e6_c.json"; cl("bank", "export", c, sc, check=0)
rc, r, err = cl("bank", "reconcile", main, sa); print("E7 reconcile A:", rc, {k: r[k] for k in ("status", "batches_advanced")})
e = ledger(main)["events"][-1]; print("E7 families_exposed:", e["families_exposed"], "families_reserved:", e["families_reserved"])
print("E7 main batch B0 state:", [b["state"] for b in coll(main)["batches"] if b["id"] == "B0"])
q = OUT / "tmp" / "q.json"; q.write_text(json.dumps({"questions": ["What does the record establish?"]}))
print("E7 reader-packet in main:", cl("bank", "reader-packet", main, "B0", "--questions", q, "--participant", "r", "--out", OUT / "tmp" / "pk")[2])
rc, r, err = cl("bank", "reconcile", main, sc); print("E6 reconcile C (opened", fc, ") into main:", rc, err)
# workaround: restore A's snapshot as a scratch copy, reconcile C into it, export, reconcile into main
a2 = fresh("e6_a2"); cl("bank", "restore", sa, a2, check=0)
print("C into A-copy:", cl("bank", "reconcile", a2, sc)[1]["status"])
sa2 = OUT / "tmp" / "e6_a2.json"; cl("bank", "export", a2, sa2, check=0)
rc, r, err = cl("bank", "reconcile", main, sa2); print("A-copy into main:", rc, r and r["status"], err)
sys.path.insert(0, str(LAB)); from cascadelab.bank import workflow as w
print("C's family excluded in main now:", set(fc) <= w.state(ledger(main))["excluded"])
