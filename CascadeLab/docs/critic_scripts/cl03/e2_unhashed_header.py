"""E2: header fields NOTICE and branch are not covered by genesis/event hashes: they can be added, removed or
rewritten (e.g. narrative text, or a 'main' label on a branch) and status --trust / export / validate-snapshot still pass."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
wd = synth("e2"); draw(wd, "P1", "B1")
snap = OUT / "tmp" / "e2.snap.json"; cl("bank", "export", wd, snap, check=0)
br = fresh("e2_branch")
cl("bank", "branch", snap, br, "--branch", "agentX", check=0)
trust = head(br)
L = ledger(br)
L["branch"] = "main"                                 # branch relabels itself as main
L["NOTICE"] = "Case SYN-3: the inspector found water staining at the head of the window ... (narrative text)"
(br / "LEDGER.json").write_text(json.dumps(L, indent=1))
rc, st, _ = cl("bank", "status", br, "--trust", trust)
print("status --trust rc", rc, "ok", st["ok"], "chain_ok", st["chain_ok"], "branch", st["branch"], "NOTICE", st.get("NOTICE")[:60])
rc, ex, _ = cl("bank", "export", br, OUT / "tmp" / "e2b.snap.json", check=0)
print("export branch label:", ex["branch"])
rc, vs, _ = cl("bank", "validate-snapshot", OUT / "tmp" / "e2b.snap.json", "--trust", trust)
print("validate-snapshot rc", rc, "branch", vs["branch"], "NOTICE", vs.get("NOTICE", "")[:60])
# and a SYNTHETIC ledger can lose its NOTICE entirely
L = ledger(wd); L.pop("NOTICE"); (wd / "LEDGER.json").write_text(json.dumps(L, indent=1))
rc, st, _ = cl("bank", "status", wd, "--trust", head(wd))
print("synthetic without NOTICE: ok", st["ok"], "NOTICE" in st)
# A further event appended in the relabelled branch is stamped branch=main
prereg(br, "P9", "B9")
print("new event branch field:", ledger(br)["events"][-1]["branch"])
