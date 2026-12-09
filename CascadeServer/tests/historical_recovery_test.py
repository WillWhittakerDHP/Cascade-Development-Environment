"""Exercise the recovery workflow on a disposable research memory, protected synthetic bank and historical ZIP.
Run with --lean inside a research sandbox to compile and register a genuine verification receipt."""
import asyncio
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import archives as A, core as C, inspect as I, research as R


def refuses(errors, fn, *args):
    try:
        fn(*args)
    except errors:
        return
    raise AssertionError("expected refusal from " + fn.__name__)


def load(name, script):
    spec = importlib.util.spec_from_file_location(name, script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.ROOT, C.STATE, C.REPO_SNAPSHOT = root, root / "gateway", REPO
    os.environ.update(CASCADE_RESEARCH_ROOT=str(root / "memory"), CASCADE_RESEARCH_REMOTE="", CASCADE_RESEARCH_ORGANIZATION="1",
                      CASCADE_VERSIONS_JSON=str(REPO / "VERSIONS.json"), CASCADE_BANK_ROOT=str(root / "bank"),
                      CASCADE_BANK_LAB=str(REPO / "CascadeLab"))
    M = load("memory", REPO / "CascadeServer/research/cascade_research_service.py")
    S = load("bank", REPO / "CascadeServer/bank/cascade_bank_service.py")
    M.init_repo()
    writer = root / "original-workspace"
    writer.mkdir()
    original = writer / "Historical.zip"
    path = "Historical/Result.lean"
    content = "import Factor\nnamespace Historical\ntheorem example_eq : factor = 7 := rfl\nend Historical\n"
    if "--archive" in sys.argv:
        shutil.copyfile(sys.argv[sys.argv.index("--archive") + 1], original)
    else:
        with zipfile.ZipFile(original, "w") as z:
            z.writestr(path, content)
            z.writestr("Historical/Factor.lean", "def factor : Nat := 7\n")
            z.writestr("INPUTS/Private.lean", "-- excluded fixture")
    digest = A.digest(original)
    shelf = C.ROOT / "shared/historical-archives"
    refuses(ValueError, A.stage, shelf, original, "0" * 64, [path])
    refuses(ValueError, A.stage, shelf, original, digest, ["INPUTS/Private.lean"])
    restricted = A.stage(shelf, original, digest, [path])
    refuses(C.NotFound, I.pinned_lean_inputs, path, restricted)
    source = A.stage(shelf, original, digest, [path, "Historical/Factor.lean"])
    shutil.rmtree(writer)
    assert I.source_list(source=source)["count"] == 2
    assert I.source_read(path, source=source)["sha256"] == hashlib.sha256(content.encode()).hexdigest()
    refuses(C.NotFound, I.source_read, "INPUTS/Private.lean", None, source)
    assert len(I.pinned_lean_inputs(path, source)[1]) == 2
    pin = {"decl": "Historical.example_eq", "source": source, "path": path,
           "build": os.environ.get("CASCADE_BUILD_ID", "fixture-lean-build")}
    if "--lean" in sys.argv:
        # Use the real sandbox Lean compiler, while the gateway reads the private disposable source store.
        C.get_ws = lambda ws: {"build_id": os.environ["CASCADE_BUILD_ID"]}
        async def run(ws, profile, args, stdin, timeout):
            proc = subprocess.run(["python3", "/opt/sandbox/elab.py", *args], input=stdin, capture_output=True,
                                  text=True, timeout=timeout)
            return {"exit": proc.returncode}, proc.stdout, proc.stderr
        C.run_job = run
        result = asyncio.run(I.inspect_experimental("fresh-workspace", path, source, pin["decl"]))
        pin = result["lean_citation"]
        print("compiled", pin["decl"], source, pin["build"], pin["receipt"]["sha256"])
        assert result["kind"] == "theorem" and len(pin["receipt"]["inputs"]) == 2 and pin["receipt"]["axioms"] == []
    # Where the claim applies is mathematics, stated in the claim; the version_source identifies the evidence.
    original_claim = {"kind": "finding", "grade": "formal", "title": "A historical fixture",
                      "version": source, "concepts": ["portions"],
                      "claim": "Under the original factor convention only, the declared historical factor equals seven.",
                      "lean": [pin],
                      "version_source": {"locator": "custodian:fixture/Historical.zip", "member": path}}
    alice = {"principal": "alice", "request_id": "history-base"}
    refuses(M.Bad, M.create, {**alice, **original_claim, "request_id": "no-locator", "version_source": {"member": path}})
    refuses(M.Bad, M.create, {**alice, **original_claim, "request_id": "with-historical",
                               "historical": {"qualification": "x"}})
    refuses(M.Bad, M.create, {**alice, **original_claim, "request_id": "with-origin", "origin": "a commission"})
    claim = M.create({**alice, **original_claim})["id"]
    search = M.search({"query": pin["decl"]})["results"][0]
    assert search["id"] == claim and search["version_flag"] == "historical"
    assert search["version_source"] == original_claim["version_source"] and "historical" not in search
    assert M.get({"id": claim, "section": "sources"})["compiled_inspections"][0]["expected_build"] == pin["build"]
    assert M.get({"id": claim, "section": "sources"})["version_source"]["locator"] == "custodian:fixture/Historical.zip"
    assert "original factor convention only" in str(M.on("portions")).lower()
    note = {"kind": "note", "grade": "argued", "title": "Independent argument",
            "claim": "An alternative derivation under the same factor convention.",
            "concepts": ["portions"], "relations": [{"supports": claim, "note": "same historical convention"}]}
    preview = M.create_batch({"principal": "bob", "records": [note]})
    assert preview["nearby_records"][preview["ids"][0]][0]["id"] == claim
    second = M.create({"principal": "bob", "request_id": "second-proof", **note})["id"]
    stale = M.create_batch({"principal": "bob", "records": [note], "expected_head": preview["head"],
                            "dry_run": False, "request_id": "stale-batch"})
    # #264: a batch previewed before others wrote is written on top, and says what changed meanwhile
    assert stale["rebased"]["changed_meanwhile"] == [second] and stale["items"][0]["outcome"] == "written"
    before = M.get({"id": claim})["record"]["revision"]
    duplicate = M.create({**alice, **original_claim, "title": "Independently rediscovered",
                          "request_id": "duplicate-claim"})["id"]
    M.relate({**alice, "id": duplicate, "relation": "same_claim_as", "target": claim, "note": "Identical convention and conclusion.",
              "request_id": "link-duplicate"})
    assert M.get({"id": claim})["record"]["revision"] == before
    assert {claim, second, duplicate} <= {r["id"] for r in M.history(claim)["nodes"]}
    rr = {"commission": "RR-77", "principal": "alice"}
    assert M.commission_open({**rr, "text": "# Synthetic recovery", "request_id": "recovery-open"})["phase"] is None
    pid = M.participant_issue({**rr, "role": "critic", "assigned_principal": "bob", "request_id": "recovery-critic"})["participant_id"]
    refuses(M.Bad, M.bind, {**rr, "participant_id": pid}, "bank_draw")
    assert R.canonical("RR77") == "RR-77" and M.source_commissions("RR77") == ["RR-77"]
    S.W.init_synthetic(S.WD, n_cases=60)
    for principal, part, role in [("alice", "lead", "investigator"), ("bob", pid, "critic")]:
        binding = M.bind({**rr, "participant_id": part, "principal": principal}, "bank_draw")
        rid = "draw-" + principal
        params = {"request_id": rid, "commission": binding["commission"], "principal": principal,
                  "participant_id": part, "role": role, "purpose": "test on synthetic families",
                  "families": 2, "claim": original_claim["claim"], "claim_record": claim}
        draw = S.draw(params)
        assert draw["packet"] and S.draw(params)["replayed"]
        provenance = S.provenance({"batch": rid})
        assert provenance["authenticated_principal"] == principal and provenance["claim_record"] == claim
        assert provenance["claim_sha256"] == hashlib.sha256(original_claim["claim"].encode()).hexdigest()
        assert any(e.get("commission") == "RR-77" and e.get("role") == role for e in provenance["events"])
        refuses(S.Bad, S.retrieve, {"request_id": rid, "principal": "outsider"})
        assert S.retrieve({"request_id": rid, "principal": principal})["retrieved"]
    assert M.validate_all() == []
    # A card written before the provenance ruling: `historical` and provenance, migrated once the qualification has
    # been placed in theory content.
    legacy = "2026-12-04-legacy-historical"
    (M.REPO / M.RECS / f"{legacy}.md").write_text(M.render(
        {"id": legacy, "kind": "finding", "grade": "argued", "version": source, "author": "Claude (RR-01)",
         "origin": "RR-01 recovery", "books": ["II"],
         "historical": {"vocabulary": "Historical factors", "qualification": "Original factor convention only",
                        "locator": "custodian:fixture/Historical.zip", "member": path, "foundation": source}},
        "# Legacy\n\nThe declared historical factor equals seven."))
    M.git("add", "-A", M.RECS); M.git("commit", "-q", "-m", "a card from before the ruling")
    assert M.validate_all() == [] and M.validate({})["awaiting_provenance_migration"]["ids"] == [legacy]
    lead = {**rr, "participant_id": "lead", "principal": "alice"}
    dry = M.migrate_provenance(lead)
    assert dry["dry_run"] and dry["historical_waiting"] == [legacy] and dry["historical"][0]["historical"]["qualification"]
    M.revise({**lead, "id": legacy, "reason": "the qualification is part of the claim", "request_id": "legacy-rev",
              "claim": "Under the original factor convention only, the declared historical factor equals seven."})
    refuses(M.Bad, M.migrate_provenance, {**lead, "qualifications_placed": {legacy: claim}, "dry_run": False,
                                           "request_id": "unrelated-place"})
    done = M.migrate_provenance({**lead, "qualifications_placed": {legacy: "claim"}, "dry_run": False,
                                 "request_id": "legacy-migrate"})
    fm = M.get({"id": legacy})["record"]["frontmatter"]
    assert done["remaining"] == {} and "historical" not in fm and fm["version_source"] == {
        "locator": "custodian:fixture/Historical.zip", "member": path, "foundation": source}
    assert M.validate({"since": "HEAD~2"})["changed_outside_rules"] == []
    assert M.provenance(M.load_all()[0][legacy], legacy)[0] == ["RR-01"]
    print("PASS historical source after workspace removal, scope in the claim, provenance migration, theorem retrieval, independent support, duplicate links, concurrency, recovery bindings and two synthetic draws")
