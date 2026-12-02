"""E15: snapshot delta edits (content_sha256 recomputed): frozen field rewrite, key injection, batch removal, unresolved."""
import sys, json, copy; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
wd = synth("e15"); draw(wd, "P1", "B1"); cl("bank", "open-batch", wd, "B1", "--participant", "p", check=0)
ev = {"schema": "CASCADELAB-HISTORY-EVIDENCE-1", "source": "x", "frozen_collection_sha256": ledger(wd)["frozen_collection_sha256"],
      "uses": [{"case_id": "SYN-1", "original_sha256": coll(wd)["cases"][1]["original_sha256"], "commission": "MathTest1", "purpose": "p"}]}
f = OUT / "tmp" / "e15_ev.json"; f.write_text(json.dumps(ev)); cl("bank", "history-evidence", wd, f, "--item", "synthetic unresolved history", "--participant", "a", check=0)
s = OUT / "tmp" / "e15.json"; cl("bank", "export", wd, s, check=0)
def attempt(name, fn):
    t = OUT / "tmp" / f"e15_{name}.json"; t.write_text(s.read_text()); resign_snapshot(t, fn)
    rc, v, err = cl("bank", "validate-snapshot", t); print(f"{name:28s} rc {rc}", (err or {}).get("why", v and v.get("ok"))[:110] if err else v["ok"])
attempt("frozen_field_in_set", lambda S: S["collection"]["delta"]["cases"][0]["set"].update(original="rewritten"))
attempt("drop_usage_note", lambda S: S["collection"]["delta"]["cases"][0]["set"].update(usage_notes=[]))
attempt("remove_batch", lambda S: S["collection"]["delta"].update(batches=[]))
attempt("narrative_in_batch_selected", lambda S: S["collection"]["delta"]["batches"][0]["selected"][0].update(original="narrative"))
attempt("unresolved_emptied", lambda S: S.update(unresolved=[]))
attempt("identities_n_cases", lambda S: S["identities"].update(synthetic_n_cases=18))
attempt("seq_and_branch_label", lambda S: S.update(seq=999, branch="main"))
