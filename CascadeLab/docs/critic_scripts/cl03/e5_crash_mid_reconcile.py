"""E5: a reconcile interrupted after its collection write (test hook) is 'recovered' as a generic
recovered_interrupted event: the branch head is not marked reconciled, conflicts and branch events are not recorded,
and the families of a COLLIDED branch batch are absent from the derived exclusion set until someone re-runs reconcile."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e5_main"); s0 = OUT / "tmp" / "e5_s0.json"; cl("bank", "export", main, s0, check=0)
br = fresh("e5_br"); cl("bank", "branch", s0, br, "--branch", "iso", check=0)
fm = draw(main, "PM", "BX", seed="m", domains=("fire",))
fb = draw(br, "PB", "BX", seed="b", domains=("water",)); cl("bank", "open-batch", br, "BX", "--participant", "agent", check=0)
bs = OUT / "tmp" / "e5_b.json"; cl("bank", "export", br, bs, check=0)
rc, r, err = cl("bank", "reconcile", main, bs, extra={"CASCADELAB_TEST_CRASH_AFTER_SAMPLER": "reconcile"})
print("main", fm, "branch", fb, "crashed rc", rc)
rc, st, _ = cl("bank", "status", main)            # status does not recover; any mutating command does
prereg(main, "PZ", "BZ")
L = ledger(main)
print("events:", [e["event"] for e in L["events"]])
rec = [e for e in L["events"] if e["event"] == "recovered_interrupted"][0]
print("recovered changes:", json.dumps(rec["changes"]))
sys.path.insert(0, str(LAB)); from cascadelab.bank import workflow as w
ex = w.state(L)["excluded"] | w.collection_batch_families(main / "working" / "collection.json")
print("branch family", fb, "in derived exclusion set:", set(fb) <= ex)
got = draw(main, "PE", "BE", seed="e", domains=("water",), nslots=4)
print("main evaluation draw AFTER recovery selected:", got, "-> includes branch-opened family:", fb[0] in got)
rc, st, _ = cl("bank", "status", main); print("status ok", st["ok"], "conflicts", st["conflicts"])
rc, r, err = cl("bank", "reconcile", main, bs); print("re-run reconcile:", rc, r and r.get("status"), r and [c["kind"] for c in r["conflicts"]])
print("usage notes for opened branch case(s):", [ (c["id"], len(c.get("usage_notes", []))) for c in coll(main)["cases"] if c.get("usage_notes")])
