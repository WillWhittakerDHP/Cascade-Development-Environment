"""E11: snapshot field `base` is not derived from / checked against the (chained) ledger.  Editing it and recomputing
only content_sha256 hides a duplicate-family conflict on reconcile, even with --trust <branch head>."""
import sys, json; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
for forged in (False, True):
    main = synth(f"e11_main_{int(forged)}")
    s0 = OUT / "tmp" / f"e11_s0_{int(forged)}.json"; cl("bank", "export", main, s0, check=0)
    br = fresh(f"e11_br_{int(forged)}"); cl("bank", "branch", s0, br, "--branch", "iso", check=0)
    fm = draw(main, "PM", "BM", seed="same")        # main draws after the cut
    fb = draw(br, "PB", "BB", seed="same")          # isolated branch draws the same family
    bs = OUT / "tmp" / f"e11_b_{int(forged)}.json"; cl("bank", "export", br, bs, check=0)
    trust = head(br)
    if forged:
        L = ledger(main)
        resign_snapshot(bs, lambda S: S.update(base={"base_head": L["events"][-1]["hash"], "base_seq": len(L["events"]) - 1}))
    rc, r, err = cl("bank", "reconcile", main, bs, "--trust", trust)
    print("forged" if forged else "honest", "families", fm, fb, "rc", rc,
          "conflicts", [c["kind"] for c in (r or {}).get("conflicts", [])], "base_seq", (r or {}).get("base_seq"), err)
    st = cl("bank", "status", main)[1]
    print("   status conflicts:", [c["kind"] for c in st["conflicts"]])
