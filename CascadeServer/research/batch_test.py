"""Exercise registration, interruption and replay in a throwaway memory and bare Git remote."""
import json
import os
import subprocess
import tempfile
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
    item = {"kind": "note", "title": "Fixture", "origin": "fixture", "claim": "Synthetic test.",
            "date": "2026-12-04", "concepts": ["Fréchet"]}
    decl = "B3A08.Critic.Correlated.Γ_not_splits_g₁"
    item.update(lean=[{"decl": decl, "build": "fixture"}], concepts=["Fréchet", "Pnueli–Shalev"])
    items = [{**item, "relations": [{"supports": "2026-12-04-fixture-2"}]}, item]
    batch = {"principal": "fixture", "request_id": "fixture-batch-one", "records": items}
    start = service.head()
    preview = service.create_batch(batch)
    assert not preview["committed"] and preview["ids"] == ["2026-12-04-fixture", "2026-12-04-fixture-2"]
    assert service.head() == start and not list((service.REPO / service.RECS).glob("*.md"))
    submit = {**batch, "dry_run": False}
    for bad in ([item, {**item, "kind": "finding", "grade": "formal", "lean": []}], [item, {**item, "principal": "other"}],
                [item, {**item, "relations": [{"supports": "missing"}]}], [], [item] * 51):
        try:
            service.create_batch({**submit, "records": bad})
        except service.Bad:
            pass
        else:
            raise AssertionError("invalid batch accepted")
        assert service.head() == start and not service.git("status", "--porcelain").stdout
    saved = service.create_batch(submit)
    assert saved["push"]["pushed"] and saved["ids"] == preview["ids"] and saved["commit"] == service.head()
    assert service.git("rev-list", "--count", start + "..HEAD").stdout.strip() == "1"
    assert len(service.search({"concept": "Frechet"})["results"]) == 2
    assert len(service.search({"concept": "Pnueli-Shalev"})["results"]) == 2
    assert service.search({"query": decl})["results"][0]["matched_lean"] == [decl]
    assert service.get({"id": saved["ids"][0], "section": "sources"})["lean"][0]["decl"] == decl
    assert service.git("rev-parse", "origin/" + service.BRANCH).stdout.strip() == saved["commit"]
    assert service.create_batch(submit)["replayed"]
    # The Git transaction succeeded but its completion journal was lost.
    (service.REQ / "fixture-batch-one.json").unlink()
    assert service.create_batch(submit)["commit"] == saved["commit"] == service.head()
    assert len(service.load_all()[0]) == 2
    for changed in ({**submit, "records": [item]}, {**submit, "principal": "other"}):
        try:
            service.create_batch(changed)
        except service.Conflict:
            pass
        else:
            raise AssertionError("request id reused with different content or identity")
    print("PASS batch preview, forward relation, atomic refusal, one commit and push, replay after journal loss, conflicting retries")
