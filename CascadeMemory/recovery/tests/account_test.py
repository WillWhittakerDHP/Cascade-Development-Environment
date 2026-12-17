"""account.py on a synthetic snapshot: every partition sums to the population, an unchanged rerun is byte-identical,
a changed record changes only its own rows and findings, and a population that does not reconcile stops the stage.
    python3 CascadeMemory/recovery/tests/account_test.py
"""
import contextlib
import io
import json
import os
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import account  # noqa: E402
import common  # noqa: E402
import inventory_fixture as fx  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""), flush=True)


def table(acc, tid):
    return next(t for t in acc["tables"] if t["id"] == tid)


def measure(acc, name):
    return next(m["value"] for m in acc["measures"] if m["name"] == name)


# ---- the form of a citation
forms = {"exp-commit+path": {"decl": "a", "build": "1.0.1+lean4.36.0", "path": "A.lean", "source": "exp:" + fx.EXP},
         "exp-commit, no path": {"decl": "a", "build": fx.EXP},
         "archive": {"decl": "a", "build": fx.ARCHIVE},
         "workspace-only": {"decl": "a", "build": "1.0.1+lean4.36.0-abcdef0123456789", "path": "A.lean", "workspace": "w"},
         "adopted-name": {"decl": "Cascade.a", "build": "1.0.1+lean4.36.0"},
         "release-build+path, no source": {"decl": "a", "build": "1.0.1+lean4.36.0", "path": "A.lean"},
         "other": {"decl": "a", "build": "something else"}}
check(all(account.citation_form(c) == f for f, c in forms.items()), "citation forms",
      {f: account.citation_form(c) for f, c in forms.items()})
check(account.citation_form({"decl": "a", "build": "exp:" + fx.EXP + " (not re-elaborated)"}) == "exp-commit, no path"
      and account.citation_form({"decl": "a", "build": "1.0.1+lean4.36.0-ab", "path": "A.lean", "source": "lab/branch"})
      == "workspace-only" and account.workspace_of({"source": "lab/branch"}) == "branch", "a branch source is a workspace")
check(account.open_sections("# T\n\ntext\n\n## Open questions\n\n- a\n\n## 3. Open\n\n### Opening remarks\n\nx\n\n## Closed\n\ny\n")
      == ["Open questions"], "Open… sections are read by the service's rule (an empty one is not counted)",
      account.open_sections("# T\n\ntext\n\n## Open questions\n\n- a\n\n## 3. Open\n\n### Opening remarks\n\nx\n\n## Closed\n\ny\n"))

with tempfile.TemporaryDirectory(prefix="recovery-account-test-") as tmp:
    os.environ["CASCADE_RECOVERY_DATA"] = tmp
    snap, out = common.snapshot_dir(fx.COMMIT), common.map_dir(fx.COMMIT)
    recs = fx.write(snap)
    with contextlib.redirect_stdout(io.StringIO()) as said:
        code = account.main([])                      # the latest snapshot, the default map directory
    check(code == 0 and "records 10\n" in said.getvalue() and "findings 5\n" in said.getvalue()
          and (out / "account.json").is_file(), "the command line writes map/<commit>/ and prints its counts",
          said.getvalue())
    acc, n = account.run(snap, out)
    first = fx.tree(out)

    # ---- totals reconcile
    recon = table(acc, "reconciliation")["rows"]
    sums = {r[0]: r[2] for r in recon if r[1] == "sum"}
    parts = {}
    for name, part, v in recon:
        if part != "sum":
            parts[name] = parts.get(name, 0) + v
    check(set(sums.values()) == {len(recs)} and parts == sums and len(sums) == 8,
          "every partition sums to the population", sums)
    check({(r[0], r[1]): r[2] for r in recon}.get(("current + historical", "historical")) == 2
          and {(r[0], r[1]): r[2] for r in recon}[("with Lean + without Lean", "without Lean")] == 6
          and {(r[0], r[1]): r[2] for r in recon}[("in a subject + not", "absent from the index")] == 6,
          "current and historical, with and without Lean, in a subject and not")
    check(measure(acc, "records") == 10 and measure(acc, "current_records") == 8
          and measure(acc, "records_without_lean") == 6 and measure(acc, "records_with_a_disposition") == 4, "measures")
    check(all(set(m) >= {"name", "value", "unit", "status"} for m in acc["measures"])
          and all(set(t) >= {"id", "title", "columns", "rows"} and all(len(r) == len(t["columns"]) for r in t["rows"])
                  for t in acc["tables"]) and {"stage", "snapshot", "inputs", "measures", "tables", "unknowns"} <= set(acc),
          "account.json has the contract's shape")
    cf = {r[0]: r[1:4] for r in table(acc, "citation-forms")["rows"]}
    check(cf["exp-commit+path"] == [1, 1, 1] and cf["exp-commit, no path"] == [1, 1, 1] and cf["archive"] == [1, 1, 1]
          and cf["workspace-only"] == [1, 1, 1] and cf["adopted-name"] == [1, 1, 1] and cf["total"] == [5, 4, 4],
          "citation forms are counted by citation and by record", cf)
    subj = {(r[0], r[1]): r[2:] for r in table(acc, "subjects")["rows"]}
    check(subj[("alpha", "incorporated")] == [1, 1, 0, 0, 0] and subj[("alpha", "referenced")] == [1, 1, 0, 0, 1]
          and subj[("beta", "outside")] == [1, 1, 0, 0, 0], "dispositions by subject, with the source's state", subj)
    un = {r[0]: r[1:3] for r in table(acc, "unresolved")["rows"]}
    check(un["open questions"] == [1, 0] and un["open obligations"] == [0, 1] and un["opportunities"] == [1, 0]
          and un["objections no current record answers or refutes"] == [1, 0]
          and un["other records with Open… sections"] == [1, 0], "unresolved work, current and historical", un)
    check(un["the server's listing of what is open"][0] == 3
          and not any("open listing" in u["what"] for u in acc["unknowns"]),
          "the server's own open listing is reproduced")

    # ---- findings
    fnd = [json.loads(x) for x in first["findings/account.jsonl"].decode().splitlines()]
    kinds = {}
    for f in fnd:
        kinds[f["kind"]] = kinds.get(f["kind"], 0) + 1
    check(kinds == {"unanswered-objection": 1, "disposed-card-not-current": 1, "unplaced-inquiry": 3},
          "the findings (archive, workspace and index findings are the object stage's: here they are counted)", kinds)
    ev = {r[0]: r[1] for r in table(acc, "missing-evidence")["rows"]}
    check(ev["records citing an archive"] == 1 and ev["records citing Lean by workspace only"] == 1
          and ev["cited files the index refuses"] == 1
          and table(acc, "workspace-only")["rows"] == [["syn-ws", "live", "CT-02", 1, 1]]
          and table(acc, "index-refused")["rows"] == [[f"exp:{fx.EXP}:S/A.lean", "not_compiled", 1]],
          "missing and fragile evidence is counted by the form of the citation", ev)
    check(all(f["stage"] == "account" and f["class"] in ("accounting", "evidence", "placement") and f["group"]
              and f["grounds_digest"] and f["members"] for f in fnd) and n == len(fnd),
          "findings carry stage, class, members, grounds and a group")
    unplaced = {f["members"][0]["key"]: f for f in fnd if f["kind"] == "unplaced-inquiry"}
    check(sorted(unplaced) == ["(no origin commission)", "CT-01", "CT-02"]
          and unplaced["CT-01"]["grounds"]["cards"] == ["syn00006", "syn00007", "syn00010"]
          and unplaced["CT-01"]["reach"]["cards"] == 3, "current records in no subject are grouped by their inquiry",
          {k: v["grounds"] for k, v in unplaced.items()})
    check(any(u["what"].startswith("experimental units the index refuses") and u["count"] == 1 for u in acc["unknowns"])
          and any(u["what"] == "synthetic gap" for u in acc["unknowns"]), "what could not be read is an unknown")

    # ---- an unchanged rerun is byte-identical
    account.run(snap, out)
    check(fx.tree(out) == first, "an unchanged rerun writes the same bytes")

    # ---- one record changes: only its row, and the findings that rest on it
    changed = fx.records()
    c = next(r for r in changed if r["id"] == "syn00002")
    c["body"] += "\nAdded synthetic sentence.\n"
    c["revision"] = fx.rev(c["body"])
    fx.write(snap, changed, card_revisions={"syn00002": fx.rev(fx.records()[1]["body"])})
    acc2, _ = account.run(snap, out)
    rows_changed = [k for k in acc["by_record"] if acc["by_record"][k] != acc2["by_record"][k]]
    a, b = fx.lines(first["findings/account.jsonl"]), fx.lines(fx.tree(out)["findings/account.jsonl"])
    new = [json.loads(b[k]) for k in b if k not in a]
    check(rows_changed == ["syn00002"], "only the changed record's row changes", rows_changed)
    check(all(a[k] == b[k] for k in a) and len(new) == 1 and new[0]["kind"] == "disposition-source-moved"
          and new[0]["grounds"]["revision_now"] == c["revision"] and new[0]["group"] == "disposition-source-moved:alpha",
          "every earlier finding is unchanged and the revised source of a disposition is found", [f["kind"] for f in new])
    t1 = {t["id"]: t for t in acc["tables"]}
    t2 = {t["id"]: t for t in acc2["tables"]}
    check(sorted(k for k in t1 if t1[k] != t2[k]) == ["subjects"], "only the subjects table changes",
          sorted(k for k in t1 if t1[k] != t2[k]))

    # ---- evidence findings that rest on the citation's own form, and a revision whose text is gone
    odd = fx.records()
    odd[9]["citations"] = [{"decl": "Syn.x", "build": "exp:" + fx.EXP + " (not re-elaborated)"},
                           {"decl": "Syn.y", "build": "1.0.1+lean4.36.0", "path": "P.lean"}]
    odd[8]["revisions"][0]["text"] = "not found in the memory's history"
    fx.write(snap, odd)
    account.run(snap, out)
    got = {json.loads(x)["kind"]: json.loads(x) for x in fx.tree(out)["findings/account.jsonl"].decode().splitlines()}
    check(got["not-re-elaborated"]["grounds"]["declarations"] == ["Syn.x"]
          and got["citation-without-pin"]["grounds"]["declarations"] == ["Syn.y"]
          and got["revision-text-missing"]["members"][0]["key"] == "syn00009",
          "a citation marked not re-elaborated, one with no pin and a lost revision text are findings", sorted(got))

    # ---- the server's index and the repository's are compared
    fx.write(snap, served=False)
    stale = [json.loads(x) for x in (account.run(snap, out) and fx.tree(out))["findings/account.jsonl"].decode().splitlines()]
    check([f["reach"]["cards"] for f in stale if f["kind"] == "server-index-differs"] == [4],
          "a server whose generated field disagrees with cards.json is a finding")

    # ---- an unread record is counted as unread, never guessed
    partial = fx.records()
    partial[4] = {"id": "syn00005", "current": True, "read": "unread:synthetic"}
    fx.write(snap, partial)
    acc3, _ = account.run(snap, out)
    recon3 = {(r[0], r[1]): r[2] for r in table(acc3, "reconciliation")["rows"]}
    check(recon3[("read + unread", "unread")] == 1 and recon3[("by kind", "unread")] == 1
          and recon3[("by kind", "sum")] == 10 and recon3[("with Lean + without Lean", "unread")] == 1,
          "an unread record stays in every partition as unread")
    check(any(json.loads(x)["kind"] == "unread-record" for x in fx.tree(out)["findings/account.jsonl"].decode().splitlines()),
          "and is a finding")

    # ---- a population that does not reconcile stops the stage and writes nothing
    fx.write(snap, fx.records(), status_records=11)
    before = fx.tree(out)
    try:
        account.run(snap, out)
        check(False, "a count that differs from the server's stops the stage")
    except account.Unreconciled as e:
        check("11" in str(e) and fx.tree(out) == before, "a count that differs from the server's stops the stage", e)
    doubled = fx.records() + [fx.records()[0]]
    try:
        account.build({"pins": {"research_status": {}}, "records": doubled, "cards": None, "legacy": {}, "sweep": None,
                       "workspaces": None, "lab_status": None, "commissions": None, "dir": snap})
        check(False, "a repeated id stops the stage")
    except account.Unreconciled:
        check(True, "a repeated id stops the stage")
    with contextlib.redirect_stderr(io.StringIO()) as said, contextlib.redirect_stdout(io.StringIO()):
        code = account.main(["--snapshot", fx.COMMIT])
    check(code == 1 and "RECONCILIATION FAILED" in said.getvalue(), "and the command fails loudly", said.getvalue())

print(f"{P} passed, {F} failed")
sys.exit(1 if F else 0)
