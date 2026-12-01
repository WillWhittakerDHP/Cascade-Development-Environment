"""Critic probes of the bank workflow on SYNTHETIC working directories only."""
import json, shutil, sys, threading
from pathlib import Path
sys.path.insert(0, "/home/claude/critic/CascadeLab")
from cascadelab.bank import workflow as w

BASE = Path("/home/claude/critic/work/bankprobe")
shutil.rmtree(BASE, ignore_errors=True)

def prereg(wd, pid, seed, batch, kind="evaluation"):
    p = {"prereg_id": pid, "claim": "c", "scope": "s", "candidate_sha256": "0" * 64,
         "counterexample_criterion": "x", "seed": seed, "kind": kind, "batch_id": batch, "commission": "CRIT",
         "rule": {"slots": [{"name": "a", "where": {"domains": ["water"]}}]}}
    f = Path(wd) / f"{pid}.json"; f.write_text(json.dumps(p))
    return w.preregister(wd, f)

# 1. Ledger tampering after preregistration: seed and rule edited in LEDGER.json, select obeys the edit.
wd = BASE / "tamper"; w.init_synthetic(wd)
p = prereg(wd, "P1", "seed-A", "B1")
L = json.loads((wd / "LEDGER.json").read_text())
L["preregistrations"][0]["seed"] = "seed-SHOPPED"
L["preregistrations"][0]["rule"]["slots"][0]["where"] = {"domains": ["fire"]}
(wd / "LEDGER.json").write_text(json.dumps(L))
r = w.select(wd, "P1")
res = json.loads(r["stdout"])["result"]
print("1 tamper: exit", r["exit"], "seed used", res["seed"], "selected", [s["id"] for s in res["selected"]],
      "prereg file_sha256 still", p["file_sha256"][:12])

# 2. Concurrency: two selects racing on the same ledger -> lost ledger event -> family not excluded later.
wd = BASE / "race"; w.init_synthetic(wd)
prereg(wd, "PA", "sa", "BA"); prereg(wd, "PB", "sb", "BB")
orig_run = w._run_sampler
gate = threading.Barrier(2)
def slow_run(wd_, *args):
    if args and args[0] == "select":
        gate.wait()            # both have already read the ledger
    return orig_run(wd_, *args)
w._run_sampler = slow_run
ts = [threading.Thread(target=w.select, args=(wd, pid)) for pid in ("PA", "PB")]
[t.start() for t in ts]; [t.join() for t in ts]
w._run_sampler = orig_run
L = json.loads((wd / "LEDGER.json").read_text())
coll = json.loads((wd / "working" / "collection.json").read_text())
print("2 race: batches in collection", [b["id"] for b in coll["batches"]],
      "select events in ledger", [e["batch"] for e in L["events"] if e["event"] == "select"])

# 3. Exploratory label lives only in the Lab ledger; the collection batch records kind=evaluation.
b = coll["batches"][0]
ev = [e for e in L["events"] if e["event"] == "select"][0]
print("3 label: ledger", ev["label"], "| collection batch kind", b["kind"], "| 'exploratory' in collection:",
      "exploratory" in json.dumps(coll))

# 4. Narrative leak check (synthetic narratives are 'Synthetic situation i').
wd = BASE / "leak"; w.init_synthetic(wd)
prereg(wd, "PL", "s", "BL"); w.select(wd, "PL")
ob = w.open_batch(wd, "BL")
led = (wd / "LEDGER.json").read_text()
print("4 leak: narratives in ledger:", "Synthetic situation" in led, "| in open_batch return:",
      "Synthetic situation" in json.dumps(ob), "| opened file:", ob["opened_file"])

# 5. Relative WD: sampler path is relative but cwd=WD/working -> exit 2; import_history still records.
import os
os.chdir("/home/claude/critic")
rel = Path("work/bankprobe/rel"); w.init_synthetic(rel)
r = w.import_history(rel)
L = json.loads((rel / "LEDGER.json").read_text())
print("5 relative: sampler exit", r["sampler"]["exit"], "| ledger import cases_noted", L["imports"][0]["cases_noted"],
      "| exclusions", len(L["exclusions"]["families"]))
