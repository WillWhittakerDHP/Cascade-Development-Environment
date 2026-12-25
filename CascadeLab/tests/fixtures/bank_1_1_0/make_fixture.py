#!/usr/bin/env python3
"""How the 1.1.0 ledger fixture was made (kept for the record; it must be run with CascadeLab 1.1.0).

Run once, from a CascadeLab 1.1.0 tree (repository commit 81b4e5f, branch deploy/combined):

    python3 -I tests/fixtures/bank_1_1_0/make_fixture.py OUTDIR

It builds a synthetic working directory with the 1.1.0 code and exercises every 1.1.0 exclusion source (authoring,
a single-case opening without a commission, one with a commission, an outside use, an evaluation draw), then exports a
handoff snapshot with its protected artifacts and writes what 1.1.0 itself derived (`expected.json`). The 1.2.0
tests restore that snapshot and check that nothing 1.1.0 excluded is lost or rescoped.
"""
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from cascadelab import LAB_ID                                    # noqa: E402
from cascadelab.bank import workflow as W, living as LV, portable as P  # noqa: E402


def main(out):
    out = Path(out)
    assert LAB_ID.endswith("1.1.0"), f"run this with CascadeLab 1.1.0, not {LAB_ID}"
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td) / "wd"
        W.init_synthetic(wd, n_cases=30)
        a = LV.add(wd, {"original": "Authored under 1.1.0. Question? Observed: a crack.", "domains": ["water"]}, "author-1")
        LV.open_case(wd, "SYN-3", "reader-1", "regression")                                  # no commission
        LV.open_case(wd, "SYN-7", "reader-1", "comparison", "OLD-C", "rereading")            # with a commission
        LV.note_use(wd, "SYN-9", "reader-2", "OLD-C", "seen in another investigation")
        d = LV.draw(wd, "old-draw-0001", 3, "lead-1", "OLD-C", "1.1.0 fixture draw")
        LV.flag(wd, "SYN-11", "reader-2", "premise unclear")
        L = W._ledger(wd)
        s = W.state(L)
        exp = {"lab": LAB_ID, "excluded_families": sorted(s["excluded"]),
               "collection_batch_families": sorted(W.collection_batch_families(W._coll(wd))),
               "draw_families": d["provenance"]["families"], "authored": a,
               "events": [e["event"] for e in L["events"]]}
        out.mkdir(parents=True, exist_ok=True)
        r = P.export(wd, out / "snapshot.json", out / "protected", handoff=True)
        exp["head"] = r["head"]
        (out / "expected.json").write_text(json.dumps(exp, indent=1))
    print(json.dumps(exp, indent=1))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent)
