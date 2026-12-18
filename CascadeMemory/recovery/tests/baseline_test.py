"""baseline.py on a synthetic snapshot: the three columns stay apart, nothing is realized, only incorporated cards
count as replaced, an unmeasured quantity is unknown, an unchanged rerun is byte-identical and a changed record moves
only the rows that rest on it.
    python3 CascadeMemory/recovery/tests/baseline_test.py
"""
import contextlib
import io
import os
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import baseline  # noqa: E402
import common  # noqa: E402
import inventory_fixture as fx  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""), flush=True)


def table(b, tid):
    return next(t for t in b["tables"] if t["id"] == tid)


def measure(b, name):
    return next(m for m in b["measures"] if m["name"] == name)


def comp(b, scope, starts):
    return next(c for c in b["comparisons"] if c["scope"] == scope and c["measure"].startswith(starts))


check(baseline.ratio(10, 4) == 0.6 and baseline.ratio(10, 15) == -0.5 and baseline.ratio(0, 5) is None
      and baseline.ratio(None, 5) is None, "1 - after/before only for a positive baseline")
check(baseline.words("# Title\n\none  two\nthree") == 5 and baseline.words(None) == 0, "words are whitespace-separated tokens")

with tempfile.TemporaryDirectory(prefix="recovery-baseline-test-") as tmp:
    os.environ["CASCADE_RECOVERY_DATA"] = tmp
    snap, out = common.snapshot_dir(fx.COMMIT), common.map_dir(fx.COMMIT)
    recs = fx.write(snap)
    with contextlib.redirect_stdout(io.StringIO()) as said:
        code = baseline.main([])
    check(code == 0 and "records 10 (measured)" in said.getvalue() and "definitions unknown (unknown)" in said.getvalue(),
          "the command line prints each measure with its status", said.getvalue()[:300])
    b = baseline.run(snap, out)
    first = (out / "baseline.json").read_bytes()

    # ---- the population
    cur = [r for r in recs if r["current"]]
    body_words = sum(len(r["body"].split()) for r in cur)
    check(measure(b, "records")["value"] == 10 and measure(b, "authored_words_current_records")["value"] == body_words
          and measure(b, "authored_words_historical_records")["value"] == sum(len(r["body"].split()) for r in recs if not r["current"])
          and measure(b, "authored_words_earlier_revisions")["value"] == 3,
          "authored words are the bodies: frontmatter is not counted, history is counted apart", body_words)
    check(measure(b, "independently_maintained_accounts")["value"] == 6 and measure(b, "independent_inquiries")["value"] == 2
          and measure(b, "closed_inquiry_records")["value"] == 0 and measure(b, "origin_commissions")["value"] == 2,
          "accounts and inquiries partition the current records",
          [measure(b, n)["value"] for n in ("independently_maintained_accounts", "independent_inquiries")])
    check({"stage", "snapshot", "inputs", "measures", "tables", "unknowns", "counting_rules", "comparisons"} <= set(b)
          and all(set(m) >= {"name", "value", "unit", "status"} and m["status"] in ("measured", "estimate", "unknown")
                  and (m["value"] is None) == (m["status"] == "unknown") for m in b["measures"])
          and all(len(r) == len(t["columns"]) for t in b["tables"] for r in t["rows"]),
          "baseline.json has the contract's shape, and an unknown has no value")

    # ---- unknown until the stage that measures it has run
    for name in ("definitions", "theorem_statements", "proofs", "repeated_explanations", "unowned_declarations",
                 "multiply_explained_declarations", "repeated_definitions"):
        m = measure(b, name)
        check(m["value"] is None and m["status"] == "unknown" and "has not run" in m["note"], f"{name} is unknown, with the reason")

    # ---- the three columns
    a = comp(b, "alpha", "authored words")
    w = {r["id"]: len(r["body"].split()) for r in recs}
    before = w["syn00001"] + w["syn00002"] + w["syn00008"]
    successor = (3 + 20 + 2 + 6) + 3 * 3                     # the account's words, and three notes of three words
    check(a["before"] == before and a["realized"]["after"] == before + successor
          and a["realized"]["change"] == successor and a["realized"]["one_minus_after_over_before"] < 0,
          "realized: nothing was removed, so the successor's text is an addition", a)
    check(a["validated"]["after"] == before - w["syn00001"] + successor and a["validated"]["status"] == "measured",
          "validated: only the incorporated card is replaced", a["validated"])
    check(a["candidate"]["after"] == before - w["syn00001"] - w["syn00002"] + successor and a["candidate"]["status"] == "estimate",
          "candidate: an estimate under a stated assumption, kept in its own column", a["candidate"])
    n = comp(b, "alpha", "independently maintained accounts")
    check(n["before"] == 3 and n["realized"]["after"] == 4 and n["validated"]["after"] == 3,
          "accounts: referenced and partly cards stay accounts of their own", n)
    beta = comp(b, "beta", "authored words")
    check(beta["validated"]["after"] == beta["realized"]["after"] == w["syn00003"] + (3 + 7 + 2 + 6) + 3,
          "a subject that incorporated nothing validates no replacement", beta)
    pop = comp(b, "population", "authored words")
    check(pop["candidate"]["status"] == "unknown" and pop["candidate"]["after"] is None
          and pop["realized"]["change"] == measure(b, "successor_authored_words")["value"] == successor + (3 + 7 + 2 + 6) + 3
          and pop["validated"]["after"] == body_words - w["syn00001"] + pop["realized"]["change"],
          "the population: a candidate is unknown here; validated counts each incorporated card once", pop)
    check(measure(b, "realized_reduction_records")["value"] == 0 and measure(b, "realized_reduction_words")["value"] == 0
          and measure(b, "validated_replacement_records")["value"] == 1
          and measure(b, "candidate_reduction_words")["status"] == "unknown", "realized reduction is zero and says so")
    row = table(b, "compression")["rows"][0]
    check(row[4] == "unknown" and row[5] == "unknown" and len(table(b, "compression")["columns"]) == 12,
          "the compression table keeps candidate, validated and realized in separate columns")

    # ---- generated output is not authored text; open work is not a saving
    ag = {(r[0], r[1]): r for r in table(b, "authored-generated")["rows"]}
    check(ag[("alpha", "generated")][3] >= 1000 and ag[("alpha", "authored")][3] < 200
          and ("(all subjects)", "generated") in ag, "generated views are counted apart from authored text", ag)
    ow = {r[0]: r[1:] for r in table(b, "open-work")["rows"]}
    check(ow["alpha"] == [2, 1, 2], "open work is shown on both sides, never as a reduction", ow)
    st = {r[0]: r for r in table(b, "subject-text")["rows"]}
    check(st["alpha"][4:6] == [1, 1] and st["alpha"][8] == 1, "a subject's own definitions and theorems come from its facts")

    # ---- an unchanged rerun is byte-identical
    baseline.run(snap, out)
    check((out / "baseline.json").read_bytes() == first, "an unchanged rerun writes the same bytes")

    # ---- another stage's measure is taken when it exists, with its status
    common.write_json(out / "objects.json", {"stage": "objects", "measures": [
        {"name": "research_definitions", "value": 12, "unit": "declarations", "status": "measured", "note": "synthetic"},
        {"name": "proofs", "value": None, "unit": "declarations", "status": "unknown", "note": "synthetic gap"}]})
    b2 = baseline.run(snap, out)
    check(measure(b2, "definitions")["value"] == 12 and measure(b2, "definitions")["status"] == "measured"
          and measure(b2, "proofs")["status"] == "unknown" and measure(b2, "theorem_statements")["status"] == "unknown"
          and "no measure named" in measure(b2, "theorem_statements")["note"] and "map/objects.json" in b2["inputs"],
          "a measure the object stage supplies is taken with its status; one it lacks stays unknown")
    (out / "objects.json").unlink()
    common.write_json(out / "text.json", {"stage": "text", "measures": [
        {"name": "repeated_words_removable_if_kept_once", "value": 5, "unit": "words", "status": "estimate"}]})
    b5 = baseline.run(snap, out)
    pop5 = comp(b5, "population", "authored words")
    check(pop5["candidate"]["status"] == "estimate" and pop5["candidate"]["after"] == pop["validated"]["after"] - 5
          and pop5["validated"] == pop["validated"] and pop5["realized"] == pop["realized"]
          and measure(b5, "candidate_reduction_words") ["status"] == "estimate"
          and measure(b5, "candidate_reduction_words")["value"] == 5 + w["syn00001"],
          "the text stage's estimate of repeated wording enters the candidate column only", pop5["candidate"])
    (out / "text.json").unlink()

    # ---- a changed record moves only what rests on it
    changed = fx.records()
    c = next(r for r in changed if r["id"] == "syn00003")          # the card beta has a disposition for
    c["body"] += "\nFour more synthetic words.\n"
    c["revision"] = fx.rev(c["body"])
    fx.write(snap, changed)
    b3 = baseline.run(snap, out)
    same = [x for x in b["comparisons"] if x["scope"] == "alpha"] == [x for x in b3["comparisons"] if x["scope"] == "alpha"]
    beta3 = comp(b3, "beta", "authored words")
    t1, t3 = {t["id"]: t for t in b["tables"]}, {t["id"]: t for t in b3["tables"]}
    check(same and beta3["before"] == beta["before"] + 4 and beta3["realized"]["change"] == beta["realized"]["change"],
          "the other subject's comparison is untouched; the changed card's subject moves by its four words", beta3)
    check(sorted(k for k in t1 if t1[k] != t3[k]) == ["compression", "subject-inherited", "words-by-kind"]
          and measure(b3, "authored_words_current_records")["value"] == body_words + 4,
          "only the tables that count that card change", sorted(k for k in t1 if t1[k] != t3[k]))
    alpha_rows = [r for r in t3["subject-inherited"]["rows"] if r[0] == "alpha"]
    check(alpha_rows == [r for r in t1["subject-inherited"]["rows"] if r[0] == "alpha"]
          and [r[8] for r in t3["subject-inherited"]["rows"] if r[0] == "beta"] == [0],
          "and within them only that subject's rows")

    # ---- an unread inherited card leaves the comparison unknown rather than short
    partial = fx.records()
    partial[0] = {"id": "syn00001", "current": True, "read": "unread:synthetic"}
    fx.write(snap, partial)
    b4 = baseline.run(snap, out)
    a4 = comp(b4, "alpha", "authored words")
    check(a4["before"] is None and a4["validated"]["status"] == "unknown" and a4["realized"]["after"] is None
          and any(u["what"] == "words of unread records" and u["count"] == 1 for u in b4["unknowns"]),
          "an unread source stays unknown", a4)

print(f"{P} passed, {F} failed")
sys.exit(1 if F else 0)
