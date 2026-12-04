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
    os.environ.update(CASCADE_RESEARCH_ROOT=str(root / "memory"), CASCADE_RESEARCH_REMOTE="",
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
    original_claim = {"kind": "finding", "grade": "formal", "title": "A historical fixture",
                      "version": source, "origin": "original historical investigation", "concepts": ["portions"],
                      "claim": "The declared historical factor equals seven.", "lean": [pin],
                      "historical": {"vocabulary": "Historical factors", "qualification": "Original factor convention only",
                                     "locator": "custodian:fixture/Historical.zip", "member": path, "foundation": source}}
    alice = {"principal": "alice", "request_id": "history-base"}
    claim = M.create({**alice, **original_claim})["id"]
    search = M.search({"query": pin["decl"]})["results"][0]
    assert search["id"] == claim and search["version_flag"] == "historical" and search["historical"] == original_claim["historical"]
    assert M.get({"id": claim, "section": "sources"})["compiled_inspections"][0]["expected_build"] == pin["build"]
    assert "Original factor convention only" in str(M.on("portions"))
    note = {"kind": "note", "grade": "argued", "title": "Independent argument",
            "claim": "An alternative derivation under the same factor convention.", "origin": "independent comparison",
            "concepts": ["portions"], "relations": [{"supports": claim, "note": "same historical convention"}]}
    preview = M.create_batch({"principal": "bob", "records": [note]})
    assert preview["nearby_records"][preview["ids"][0]][0]["id"] == claim
    second = M.create({"principal": "bob", "request_id": "second-proof", **note})["id"]
    refuses(M.Conflict, M.create_batch, {"principal": "bob", "records": [note], "expected_head": preview["head"],
                                        "dry_run": False, "request_id": "stale-batch"})
    before = M.get({"id": claim})["record"]["revision"]
    duplicate = M.create({**alice, **original_claim, "title": "Independently rediscovered",
                          "request_id": "duplicate-claim", "author": "Carol"})["id"]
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
    print("PASS historical source after workspace removal, qualification, theorem retrieval, independent support, duplicate links, concurrency, recovery bindings and two synthetic draws")
