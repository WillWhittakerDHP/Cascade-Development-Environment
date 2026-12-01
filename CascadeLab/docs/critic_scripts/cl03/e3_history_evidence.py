"""E3: (a) a history-evidence use whose case is known but whose original hash differs is reported as a conflict and
its family is NOT excluded (import-history keeps such families excluded); an evaluation draw then selects it.
(b) evidence is not source-bound: a hand-written evidence file with no uses plus a 'review' under a second
self-declared participant id retires an unresolved item (here the synthetic one) -- labels drop 'exploratory'."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
wd = synth("e3")
ix = {c["id"]: c for c in coll(wd)["cases"]}
ev = {"schema": "CASCADELAB-HISTORY-EVIDENCE-1", "source": "maintained copy", "frozen_collection_sha256": ledger(wd)["frozen_collection_sha256"],
      "uses": [{"case_id": "SYN-5", "original_sha256": "0" * 64, "commission": "MathTest99", "purpose": "opened in D1"}],
      "reserved_unopened_families": []}
f = OUT / "tmp" / "e3_ev.json"; f.write_text(json.dumps(ev))
item = "synthetic unresolved history"
rc, r, err = cl("bank", "history-evidence", wd, f, "--item", item, "--participant", "alice"); print("evidence:", rc, r, err)
got = draw(wd, "P1", "B1", seed="q", domains=("water",), nslots=4)
print("SYN-5 family", ix["SYN-5"]["family"], "selected after evidence of its opening:", ix["SYN-5"]["family"] in got)
# (b)
wd2 = synth("e3b")
ev2 = dict(ev, uses=[], source="anything"); f2 = OUT / "tmp" / "e3b_ev.json"; f2.write_text(json.dumps(ev2))
rc, r, err = cl("bank", "history-evidence", wd2, f2, "--item", item, "--participant", "alice"); print("empty evidence:", rc, r)
rc, r, err = cl("bank", "review-retirement", wd2, "--item", item, "--evidence-seq", str(r["seq"]), "--participant", "alice-2", "--note", "ok"); print("review:", rc, r)
prereg(wd2, "P1", "B1"); rc, out, _ = cl("bank", "select", wd2, "P1")
print("label now:", cl("bank", "status", wd2)[1]["batches"][0]["label"])
