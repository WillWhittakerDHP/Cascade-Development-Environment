"""E1: an out-of-band edit of working/collection.json that DROPS an opened batch is detected by `status`, but the
next mutating command neither refuses nor records it; afterwards status/export are clean and the opening is gone."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
wd = synth("e1")
draw(wd, "P1", "B1"); cl("bank", "open-batch", wd, "B1", "--participant", "p1", check=0)
c = coll(wd)
print("before edit: batches", [(b["id"], b["state"]) for b in c["batches"]])
c["batches"] = []                                   # drop the opened batch (sampler-valid JSON)
(wd / "working" / "collection.json").write_bytes(json.dumps(c, indent=2, ensure_ascii=False).encode() + b"\n")
rc, st, _ = cl("bank", "status", wd)
print("status after edit: ok", st["ok"], "working_matches_last_event", st["working_matches_last_event"])
prereg(wd, "P2", "B2", seed="zz")                    # a mutating command: no refusal
rc, st, _ = cl("bank", "status", wd)
print("status after next command: rc", rc, "ok", st["ok"], "matches", st["working_matches_last_event"],
      "batches", [(b["batch"], b["state"]) for b in st["batches"]])
rc, ex, err = cl("bank", "export", wd, OUT / "tmp" / "e1.snap.json")
print("export rc", rc, err)
rc, vs, err = cl("bank", "validate-snapshot", OUT / "tmp" / "e1.snap.json")
print("validate-snapshot rc", rc, "ok", vs and vs["ok"], "batches", vs and vs["batches"])
print("sampler exposures of syn family now:", [b for b in coll(wd)["batches"]])
