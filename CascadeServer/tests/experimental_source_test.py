"""Pinned commission-source retrieval: local Git fixture, no network or production reads."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "gateway"))
from cascade_gateway import inspect as I, core as C

C.ENGINEERING.set(True)      # which files of a commit there are; what an investigator reads of one is present_gate_test's

with tempfile.TemporaryDirectory(prefix="exp-source-") as tmp:
    root = Path(tmp)
    C.MIRROR = root / ".git"
    C.STATE = root
    def git(*args):
        return subprocess.check_output(["git", "-C", tmp, *args], text=True).strip()
    git("init", "-q")
    git("config", "user.name", "Fixture")
    git("config", "user.email", "fixture@example.invalid")
    p = root / "COMMISSIONS/B3-A08/state/Test.lean"
    p.parent.mkdir(parents=True)
    p.write_text("namespace Example\n\ntheorem example_iff : True := by trivial\n\nend Example\n")
    private = p.parent.parent / "INPUTS" / "Hidden.lean"
    private.parent.mkdir()
    private.write_text("-- protected fixture")
    symlink = p.parent / "Link.lean"
    symlink.symlink_to(p.name)
    git("add", ".")
    git("commit", "-qm", "fixture")
    pin = "exp:" + git("rev-parse", "HEAD")
    rel = str(p.relative_to(root))
    # A later change must not silently replace the requested historical bytes.
    p.write_text("-- changed")
    git("add", ".")
    git("commit", "-qm", "later change")
    # The optional workspace mirror can be absent. apply.sh has already fetched the same pin.
    C.REPO_SNAPSHOT = root
    C.MIRROR = root / "absent.git"
    result = I.source_read(rel, source=pin, declaration="Example.example_iff")
    assert result["candidate_count"] == 1 and result["candidates"][0]["declaration_line"] == 3, result
    assert "theorem example_iff" in result["candidates"][0]["text"] and "source only" in result["verification"]
    assert pin[4:] in result["url"]
    window = I.source_read(rel, source=pin, start_line=2, end_line=3)
    assert window["from_line"] == 2 and window["to_line"] == 3 and "theorem" in window["text"]
    assert window["sha256"] == result["sha256"]
    for prefix in ("", "COMMISSIONS", "COMMISSIONS/B3-A08/state/", rel):
        listing = I.source_list(prefix, source=pin)
        assert listing["files"] == [rel] and listing["count"] == 1, listing
    assert I.source_list(rel, source=pin, limit=0)["count"] == 1
    assert I.source_list(str(private.parent.relative_to(root)), source=pin)["files"] == []
    for path, source in [(rel, "exp:HEAD"), (rel, "exp:" + "0"*40),
                         (str(private.relative_to(root)), pin),
                         (str(symlink.relative_to(root)), pin),
                         ("COMMISSIONS/B3-A08/../B3-A08/state/Test.lean", pin)]:
        try:
            I.source_read(path, source=source)
        except C.GatewayError:
            pass
        else:
            raise AssertionError((path, source))
    # Commission Python is readable (Owner ruling, CE-02: the archivist reads check scripts); protected dirs are not.
    script = root / "COMMISSIONS/B3-A08/state/check.py"
    script.write_text("print('ok')\n")
    (root / "COMMISSIONS/B3-A08/INPUTS/hidden.py").write_text("# protected fixture\n")
    git("add", ".")
    git("commit", "-qm", "scripts")
    pin2 = "exp:" + git("rev-parse", "HEAD")
    assert I.source_read(str(script.relative_to(root)), source=pin2)["text"].startswith("print")
    assert str(script.relative_to(root)) in I.source_list("COMMISSIONS/B3-A08", source=pin2)["files"]
    try:
        I.source_read("COMMISSIONS/B3-A08/INPUTS/hidden.py", source=pin2)
    except C.GatewayError:
        pass
    else:
        raise AssertionError("protected Python was readable")
    # Prose of a revision is not served; its Lean is, also by an abbreviated commit.
    note = root / "RESEARCH/records/R-1.md"
    note.parent.mkdir(parents=True)
    note.write_text("# PLANTED-REGISTER-MARKER\n")
    reg = root / "Research/R1/R.lean"
    reg.parent.mkdir(parents=True)
    reg.write_text("-- first\n")
    git("add", "."); git("commit", "-qm", "register")
    full = git("rev-parse", "HEAD")
    reg.write_text("-- later\n"); git("add", "."); git("commit", "-qm", "register later")
    got = I.source_read("Research/R1/R.lean", source="exp:" + full[:12])
    assert "first" in got["text"] and full in got["url"], got
    try:
        I.source_read("RESEARCH/records/R-1.md", source="exp:" + full)
    except C.GatewayError:
        pass
    else:
        raise AssertionError("a register record was served")
    for bad in ("exp:" + full[:6], "exp:HEAD~1", "exp:" + "f" * 12):
        try:
            I.source_read("Research/R1/R.lean", source=bad)
        except (C.GatewayError, C.NotFound):
            pass
        else:
            raise AssertionError(bad)
    print("PASS: exact historical revision, declaration candidates, line windows, digest, missing revision, protected inputs, symlinks, traversal and mutable refs; abbreviated commit; no prose")


    # Resolve a local import against the pinned tree, with a newer version in the worktree.
    import shutil
    (root / "scripts").mkdir()
    shutil.copy(HERE.parent / "scripts/research-lean.py", root / "scripts/research-lean.py")
    dep = p.with_name("Dependency.lean")
    dep.write_text("def pinnedWitness := 42\n")
    p.write_text("import Dependency\nexample : pinnedWitness = 42 := rfl\n")
    git("add", str(p), str(dep))
    git("commit", "-qm", "two modules")
    pin = "exp:" + git("rev-parse", "HEAD")
    dep.write_text("def pinnedWitness := 0\n")
    url, inputs = I.pinned_lean_inputs(rel, pin)
    assert inputs == {rel: p.read_text(), str(dep.relative_to(root)): "def pinnedWitness := 42\n"}
    assert pin[4:] in url
    print("PASS: deployed checkout fallback and exact same-commit import closure")

    # Workspace retirement moves its working files; the gateway-private Git DB of a successful publication remains.
    recovery = root / "RECOVERIES/RR-17/Proof.lean"
    recovery.parent.mkdir(parents=True)
    recovery.write_text("theorem retained_proof : True := trivial\n")
    git("add", str(recovery))
    git("commit", "-qm", "retrospective proof")
    sha = git("rev-parse", "HEAD")
    published_db = C.ws_gitdir("retired")
    published_db.parent.mkdir()
    subprocess.run(["git", "clone", "-q", "--bare", str(root), str(published_db)], check=True)
    C.REPO_SNAPSHOT = root / "deployment"
    (C.STATE / "published").mkdir()
    C.atomic_json(C.STATE / "published" / (sha + ".json"), {"workspace": "retired", "commit": sha})
    recovery.unlink()
    assert I.source_read("RECOVERIES/RR-17/Proof.lean", source="exp:" + sha)["text"].startswith("theorem retained")
    print("PASS published recovery proof resolves after its working source is removed")
