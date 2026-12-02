"""E11b: same edit of `base` makes reconcile answer 'stale or empty' for a branch that OPENED a batch: the opening
never reaches the authoritative collection or exclusion set (content_sha256 recomputed only; chain untouched)."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e11b_main")
s0 = OUT / "tmp" / "e11b_s0.json"; cl("bank", "export", main, s0, check=0)
br = fresh("e11b_br"); cl("bank", "branch", s0, br, "--branch", "iso", check=0)
fb = draw(br, "PB", "BB", seed="x"); cl("bank", "open-batch", br, "BB", "--participant", "agent", check=0)
for i in range(6):
    prereg(main, f"PM{i}", f"BM{i}")                 # main merely registers (ordinary activity)
bs = OUT / "tmp" / "e11b_b.json"; cl("bank", "export", br, bs, check=0)
trust = head(br); L = ledger(main)
resign_snapshot(bs, lambda S: S.update(base={"base_head": L["events"][-1]["hash"], "base_seq": len(L["events"]) - 1}))
rc, r, err = cl("bank", "reconcile", main, bs, "--trust", trust)
print("branch opened", fb, "-> reconcile:", rc, r, err)
print("main batches:", [b["id"] for b in coll(main)["batches"]])
rc, r, err = cl("bank", "reconcile", main, bs, "--trust", trust)
print("again:", r)
