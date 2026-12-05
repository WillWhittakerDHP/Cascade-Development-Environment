"""A maintenance operation on a temporary record containing two previously unindexed citations."""
import os
import tempfile
from pathlib import Path

with tempfile.TemporaryDirectory() as tmp:
    os.environ.update(CASCADE_RESEARCH_ROOT=tmp, CASCADE_RESEARCH_REMOTE="",
                      CASCADE_VERSIONS_JSON=str(Path(__file__).resolve().parents[2] / "VERSIONS.json"))
    import cascade_research_service as S
    S.init_repo()
    pin = "a" * 40
    path = "COMMISSIONS/B3-A08/organized/Probe.lean"
    names = ["Fixture.Γ₁", "Fixture.Γ₂"]
    claim = "Two existing names: `Fixture.Γ₁` and `Fixture.Γ₂`. [Source](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/" + pin + "/" + path + "#L12)"
    record = S.create({"principal": "fixture", "request_id": "fixture-claim-001", "kind": "finding",
                       "grade": "formal", "version": "exp:" + pin, "title": "Recorded claim", "claim": claim,
                       "origin": "fixture", "lean": [{"decl": "Fixture.original", "build": pin}]})
    rid = record["id"]
    before = S.get({"id": rid})["record"]
    def cite(name):
        item = {"decl": name, "build": "1.0.0+fixture", "source": "exp:" + pin, "path": path}
        return {**item, "receipt": {**item, "verified_at": "2026-12-05T00:00:00Z", "sha256": "b"*64,
                                    "module": "Probe", "type": "True", "axioms": [],
                                    "inputs": [{"path": path, "sha256": "b"*64}]}}
    args = {"id": rid, "principal": "fixture", "request_id": "fixture-index-001",
            "reason": "Index two existing citations", "index_citations": [cite(n) for n in names]}
    for invalid in (cite("Fixture.new"), {**cite(names[1]), "source": "exp:" + "c"*40},
                    {**cite(names[1]), "receipt": {}}, {**cite(names[1]), "path": "Different.lean"}):
        try:
            S.maintain({**args, "index_citations": [cite(names[0]), invalid]})
        except S.Bad:
            pass
        else:
            raise AssertionError("invalid citation accepted")
        assert S.head() == record["commit"]
    res = S.maintain(args)
    assert res["committed"] and S.maintain(args)["replayed"]
    assert not S.maintain({**args, "request_id": "fixture-index-002"})["committed"]
    after = S.get({"id": rid})["record"]
    assert before["body"] == after["body"] and before["revision"] == after["revision"]
    assert before["frontmatter"] == {k: v for k, v in after["frontmatter"].items() if k != "indexed_lean"}
    sources = S.get({"id": rid, "section": "sources"})
    assert [x["decl"] for x in sources["lean"]] == ["Fixture.original", *names]
    assert [x["name"] for x in sources["compiled_inspections"]] == names
    for name in names:
        assert S.search({"query": name})["results"][0]["matched_lean"] == [name]
    validated = S.validate({"since": record["commit"]})
    assert validated["valid"] and not validated["changed_outside_rules"], validated
    print("PASS original revision, evidence, atomic refusal, duplicate handling, receipt retrieval, search and validation")
