"""E14: real bank (metadata-only ops) vs synthetic: cross-kind reconcile, kind relabel in snapshot."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
real = fresh("e14_real"); print("init real", cl("bank", "init", real)[0])
print("import-history", cl("bank", "import-history", real)[0])
rs = OUT / "tmp" / "e14_real.json"; print("export", cl("bank", "export", real, rs)[0])
rc, v, err = cl("bank", "validate-snapshot", rs); print("validate real snapshot", rc, v and v["ok"], v and [u["item"] for u in v["unresolved"]], v and v["excluded_families"])
syn = synth("e14_syn"); ss = OUT / "tmp" / "e14_syn.json"; cl("bank", "export", syn, ss, check=0)
print("reconcile synthetic into real:", cl("bank", "reconcile", real, ss)[2])
t = OUT / "tmp" / "e14_relabel.json"; t.write_text(ss.read_text()); resign_snapshot(t, lambda S: (S.update(kind="real"), S.pop("NOTICE")))
print("synthetic snapshot relabelled real:", cl("bank", "validate-snapshot", t)[2])
# narrative scan: does any original text reach LEDGER/snapshot?
sys.path.insert(0, str(LAB)); import zipfile
from cascadelab import BANK_ARCHIVE
z = zipfile.ZipFile(LAB / "INPUTS" / BANK_ARCHIVE); cases = json.loads(z.read("cases/collection.json"))["cases"]
blob = (real / "LEDGER.json").read_text() + rs.read_text() + json.dumps(cl("bank", "status", real)[1])
hits = [c["id"] for c in cases if len(c["original"]) > 40 and c["original"][:40] in blob]
print("original-text prefixes found in ledger/snapshot/status:", len(hits))
