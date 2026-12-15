"""Exercise batch registration in a throwaway memory and bare Git remote: preview, per-item outcomes (#264),
one commit and push, replay, two concurrent batches, a conflicting change, and interrupted retries."""
import json
import os
import subprocess
import tempfile
import threading
from pathlib import Path

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    versions = root / "versions.json"
    versions.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": ["1.0.0"]}}))
    os.environ.update(CASCADE_RESEARCH_ROOT=tmp, CASCADE_VERSIONS_JSON=str(versions), CASCADE_RESEARCH_REMOTE="")
    import cascade_research_service as service

    service.init_repo()
    remote = root / "remote.git"
    subprocess.run(["git", "init", "-q", "--bare", remote], check=True)
    service.REMOTE = str(remote)
    service.git("remote", "add", "origin", str(remote))
    service.git("push", "-q", "origin", "HEAD:refs/heads/" + service.BRANCH)
    P = []

    def ok(cond, name):
        assert cond, name
        P.append(name)

    def outcomes(r):
        return [(o["outcome"], o.get("id")) for o in r["items"]]

    item = {"kind": "note", "title": "Fixture", "claim": "Synthetic test.", "concepts": ["Fréchet"]}
    decl = "B3A08.Critic.Correlated.Γ_not_splits_g₁"
    item.update(lean=[{"decl": decl, "build": "fixture"}], concepts=["Fréchet", "Pnueli–Shalev"])
    # keys come from each item's request identity: a preview issues the keys its commit will use, so one item
    # can name another of the same batch once the preview has shown its key
    second = {**item, "request_id": "item-second-01"}
    first_key = service.create_batch({"principal": "fixture", "request_id": "fixture-batch-peek",
                                      "records": [second]})["ids"][0]
    items = [{**item, "relations": [{"supports": first_key}]}, second]
    batch = {"principal": "fixture", "request_id": "fixture-batch-one", "records": items}
    start = service.head()
    preview = service.create_batch(batch)
    ok(not preview["committed"] and preview["ids"][1] == first_key and len(set(preview["ids"])) == 2
       and all(service.KEY_RE.match(x) for x in preview["ids"])
       and [o["outcome"] for o in preview["items"]] == ["would_write"] * 2, "preview: keys and per-item outcomes")
    ok(service.create_batch(batch)["ids"] == preview["ids"], "a second preview issues the same keys")
    for named in ({"date": "2026-12-04"}, {"slug": "fixture"}, {"id": "abcdefg2"}):
        r = service.create_batch({"principal": "fixture", "request_id": "fixture-named", "records": [{**item, **named}]})
        ok(r["items"][0]["outcome"] == "refused", f"an item naming its own id ({sorted(named)[0]}) is refused")
    ok(service.head() == start and not list((service.REPO / service.RECS).glob("*.md")), "preview writes nothing")
    submit = {**batch, "dry_run": False}
    for bad in ([], [item] * 51, "x"):
        try:
            service.create_batch({**submit, "records": bad, "request_id": "fixture-bad-shape"})
        except service.Bad:
            pass
        else:
            raise AssertionError("malformed batch accepted")
    ok(service.head() == start and not service.git("status", "--porcelain").stdout, "a malformed batch writes nothing")

    # one invalid item is refused with its reason; it does not block the others
    bad_key = service.create_batch({"principal": "fixture", "request_id": "fixture-mixed-peek", "records": [
        {**item, "title": "Formal without Lean", "kind": "finding", "grade": "formal", "lean": [], "request_id": "item-bad-00001"},
        {**item, "title": "Unrelated", "request_id": "item-unrelated"}]})
    ok(bad_key["items"][0]["outcome"] == "refused" and "id" not in bad_key["items"][0], "a refused item has no key")
    bad_key = service.issue_key("item\nfixture\nitem-bad-00001", set())
    mixed = {"principal": "fixture", "request_id": "fixture-mixed", "dry_run": False, "records": [
        {**item, "title": "Good one", "request_id": "item-good-0001"},
        {**item, "title": "Formal without Lean", "kind": "finding", "grade": "formal", "lean": [], "request_id": "item-bad-00001"},
        {**item, "title": "Rests on the bad one", "relations": [{"depends_on": bad_key}]},
        {**item, "title": "Unknown field", "principal": "other"}]}
    r = service.create_batch(mixed)
    ok([o["outcome"] for o in r["items"]] == ["written", "refused", "refused", "refused"] and r["committed"],
       "per item: written, refused (invalid), refused (rests on a refused item), refused (unknown field)")
    ok("formal requires lean" in r["items"][1]["reason"] and bad_key in r["items"][2]["reason"]
       and "unknown fields" in r["items"][3]["reason"], "each refusal carries its reason")
    ok(r["items"][0]["request_id"] == "item-good-0001" and r["items"][2]["request_id"].startswith("item-"),
       "each item has a request identity (given, or derived from its content)")
    good = r["items"][0]["id"]
    ok(r["ids"] == [good] and r["items"][0]["commit"] == service.head(), "only the good item committed")

    saved = service.create_batch(submit)
    ok([x["stored"] for x in saved["items"]] == [x["preview"] for x in preview["items"]],
       "stored card summaries match the preview")
    ok(saved["push"]["pushed"] and saved["ids"] == preview["ids"] and saved["commit"] == service.head(),
       "a batch commits in one commit and pushes")
    ok(len(service.search({"concept": "Frechet"})["results"]) == 3
       and service.search({"query": decl})["results"][0]["matched_lean"] == [decl], "records are searchable")
    ok(service.git("rev-parse", "origin/" + service.BRANCH).stdout.strip() == saved["commit"], "pushed to the remote")
    ok(service.create_batch(submit)["replayed"], "the same request replays")
    # The Git transaction succeeded but its completion journal was lost.
    (service.REQ / "fixture-batch-one.json").unlink()
    r = service.create_batch(submit)
    ok(r["items"][0]["stored"] == saved["items"][0]["stored"], "Git receipt preserves the original summary")
    ok(r["commit"] == saved["commit"] == service.head() and outcomes(r) == outcomes(saved),
       "after journal loss the receipt in the commit answers, with the same per-item outcomes")
    for changed in ({**submit, "records": [item]}, {**submit, "principal": "other"}):
        try:
            service.create_batch(changed)
        except service.Conflict:
            pass
        else:
            raise AssertionError("request id reused with different content or identity")
    P.append("a batch request id reused with different content or identity is refused")

    # an interrupted retry: the caller never saw the answer and resends under a new batch id. Items already
    # committed are acknowledged once, not written again; a new item goes in.
    resend = {"principal": "fixture", "request_id": "fixture-batch-resend", "dry_run": False,
              "records": items + [{**item, "title": "Added on resend"}]}
    before = len(service.load_all()[0])
    r = service.create_batch(resend)
    ok(outcomes(r)[:2] == [("already_written", saved["ids"][0]), ("already_written", saved["ids"][1])]
       and r["items"][0]["commit"] == saved["commit"] and outcomes(r)[2][0] == "written"
       and len(service.load_all()[0]) == before + 1, "interrupted retry: committed items acknowledged once")
    r = service.create_batch({**mixed, "request_id": "fixture-mixed-again"})
    ok(outcomes(r)[0] == ("already_written", good), "an explicit item request_id is recognised")
    r = service.create_batch({"principal": "fixture", "request_id": "fixture-reuse-item", "dry_run": False,
                              "records": [{**item, "title": "Different content", "request_id": "item-good-0001"}]})
    ok(r["items"][0]["outcome"] == "refused" and "different record" in r["items"][0]["reason"] and not r["committed"],
       "an item request_id reused for different content is refused")
    r = service.create_batch({"principal": "someone-else", "request_id": "other-principal", "dry_run": False,
                              "records": [{**item, "title": "Good one", "request_id": "item-good-0001"}]})
    ok(r["items"][0]["outcome"] == "written" and r["items"][0]["id"] != good, "item identities belong to their principal")

    # two concurrent batches from different commissions' leads, both previewed at the same head
    h = service.head()
    target = saved["ids"][0]
    A = {"principal": "lead-a", "request_id": "conc-batch-a", "dry_run": False, "expected_head": h,
         "records": [{**item, "title": f"A{i}", "relations": [{"supports": target}]} for i in range(5)]}
    B = {"principal": "lead-b", "request_id": "conc-batch-b", "dry_run": False, "expected_head": h,
         "records": [{**item, "title": f"B{i}"} for i in range(5)]}
    res, errs = {}, []

    def run(name, body):
        try:
            with service.LOCK:          # as the service's request handler does
                res[name] = service.create_batch(body)
        except Exception as e:          # noqa: BLE001
            errs.append((name, e))
    ts = [threading.Thread(target=run, args=(n, x)) for n, x in (("a", A), ("b", B))]
    [t.start() for t in ts]; [t.join() for t in ts]
    ok(not errs and all(o["outcome"] == "written" for r in res.values() for o in r["items"]),
       "two concurrent batches previewed at the same head both write every item")
    second = res["a"] if "rebased" in res["a"] else res["b"]
    ok(sum("rebased" in r for r in res.values()) == 1 and second["rebased"]["from"] == h,
       "the later one is written on top and says so")
    ok(service.git("rev-list", "--count", h + "..HEAD").stdout.strip() == "2"
       and len({r["commit"] for r in res.values()}) == 2, "two commits, nothing lost")
    ok(service.git("rev-parse", "origin/" + service.BRANCH).stdout.strip() == service.head(), "both pushed")

    # a conflicting change stays visible: an item resting on a record changed since the preview is refused
    h = service.head()
    a0 = res["a"]["ids"][0]
    service.git("rm", "-q", f"{service.RECS}/{a0}.md")
    regen = service.load_all()[0]
    service.regenerate_views(regen)
    service.git("add", "-A", "research"); service.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "edit A0")
    r = service.create_batch({"principal": "lead-c", "request_id": "conc-batch-c", "dry_run": False, "expected_head": h,
                              "records": [{**item, "title": "Rests on A0", "relations": [{"depends_on": a0}]},
                                          {**item, "title": "Independent C"}]})
    ok(outcomes(r)[0] == ("refused", None) and outcomes(r)[1][0] == "written"
       and r["items"][0]["conflict"] == [a0] and "changed after" in r["items"][0]["reason"]
       and a0 in r["rebased"]["changed_meanwhile"], "a conflicting change is refused and named; the rest is written")
    try:
        service.create_batch({**B, "request_id": "bad-head-0001", "expected_head": "0" * 40})
    except service.Bad:
        P.append("an expected_head that isn't a commit of this memory is refused")
    else:
        raise AssertionError("unknown expected_head accepted")
    print(f"PASS {len(P)}: " + "; ".join(P))
