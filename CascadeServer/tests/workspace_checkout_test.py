"""Real Git checkouts against a disposable origin. Only host allocation is simulated."""
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, inspect as I


def refused(call, message):
    try:
        call()
    except C.GatewayError as exc:
        assert message in str(exc), str(exc)
    else:
        raise AssertionError("expected refusal: " + message)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.STATE, C.WS_ROOT, C.MOUNTS = root / "gateway", root / "ws", root / "pins"
    for path in (C.STATE, C.WS_ROOT, C.MOUNTS):
        path.mkdir()
    src = root / "origin"
    src.mkdir()

    def git(*args):
        return subprocess.check_output(["git", "-C", str(src), *args], text=True).strip()

    git("init", "-qb", "main")
    git("config", "user.name", "Fixture")
    git("config", "user.email", "fixture@example.invalid")
    rel = "COMMISSIONS/B3-A08/organized/Probe.lean"
    file = src / rel
    file.parent.mkdir(parents=True)
    file.write_text("theorem original : True := trivial\n")
    git("add", ".")
    git("commit", "-qm", "first")
    pin = git("rev-parse", "HEAD")
    file.write_text("theorem later : True := trivial\n")
    git("commit", "-qam", "second")
    C.REPO_URL, C.MIRROR, C.REPO_SNAPSHOT = str(src), src / ".git", root / "absent"
    host = root / "host.sh"
    host.write_text('set -eu\ncase "$1" in\nws-create*) mkdir -p "$WS/$2/repo";;\nws-retire) mv "$WS/$2" "$WS/retired-$2";;\nesac\n'.replace("$WS", str(C.WS_ROOT)))
    C.JOB_CMD = ["sh", str(host)]
    name = "a08-historical-workspace-test01"
    assert len(name) == 31
    who = C.Principal("t", "fixture", ["lean"])
    ident = {"status": "verified-build", "release": "fixture", "build_id": "local", "toolchain": {"elan": "local"}}

    def create(base, branch=None):
        return C.create_ws(who, name, base=base, branch=branch, build="fixture")

    for invalid in (name + "x", "upperCase", "/invalid", "bad\n"):
        refused(lambda: C.check_ws_id(invalid), "workspace id")
    with patch.object(C, "RESEARCH_SLOT", None), patch.object(C, "foundation_identity", return_value=ident):
        refused(lambda: create("missing"), "fetch failed")
        assert not C.ws_gitdir(name).exists() and not (C.WS_ROOT / name).exists()
        # A failed checkout after allocation must release the label for the same caller.
        with patch.object(C, "atomic_json", side_effect=RuntimeError("simulated storage error")):
            try:
                create(pin)
            except RuntimeError as exc:
                assert str(exc) == "simulated storage error"
            else:
                raise AssertionError("metadata write unexpectedly succeeded")
        assert not C.ws_gitdir(name).exists() and not (C.WS_ROOT / name).exists()
        m = create("exp:" + pin)
        assert m["head_at_creation"] == pin and C.read_file(name, rel) == "theorem original : True := trivial\n"
        refused(lambda: create(pin), "already exists")
        # The original remote pin is available independently of the shared mirror or a live checkout.
        C.MIRROR = root / "missing-mirror"
        (C.WS_ROOT / ("retired-" + name)).rename(root / "first-failure")
        C.retire_ws(who, name)
        assert I.source_list(source="exp:" + pin)["files"] == [rel]
        assert I.source_read(rel, source="exp:" + pin)["text"].startswith("theorem original")
        refused(lambda: create(pin), "already exists")
    print("PASS exact commit, failed allocation retry, checkout rollback, 31-character label and source access after retirement")

    # Installed gateway policy. Repeated requests preserve dirty work, while
    # test slots archive their whole checkout before returning to the pool.
    with patch.object(C, "RESEARCH_SLOT", "cascade-research"), patch.object(C, "foundation_identity", return_value=ident):
        old = name
        C.MIRROR = src / ".git"
        name = C.RESEARCH_SLOT
        m = create(pin)
        draft = C.WS_ROOT / name / "repo" / "draft"
        draft.write_text("unpublished")
        resumed = create(pin)
        assert resumed["reused"] and resumed["created_at"] == m["created_at"]
        refused(lambda: create("main"), "different checkout")
        refused(lambda: create(pin, "lab/other"), "different checkout")
        refused(lambda: C.retire_ws(who, name), "cannot be retired")
        refused(lambda: C.create_ws(who, "another"), "persistent research")
        refused(lambda: C.create_ws(who, "e2e-pool-a"), "reserved")
        refused(lambda: C.check_slot(who, "probe-random", "release", True), "cascade-probe")
        C.check_slot(who, "cascade-probe", "release", True)
        C.check_slot(who, "candidate-work", "release")
        tester = C.Principal("test", "e2e-test", ["lean"])
        refused(lambda: C.create_ws(tester, "e2e-a-123"), "fixed e2e")
        slot = "e2e-pool-a"
        for i in range(2):
            C.create_ws(tester, slot, base=pin, build="fixture")
            scratch = C.WS_ROOT / slot / "repo" / "scratch-test"
            assert not scratch.exists()
            scratch.write_text(str(i))
            refused(lambda: C.retire_ws(who, slot), "reserved")
            with patch.object(C.ADMISSION, "waiting", [C.ADMISSION.ticket(slot, "lean")]):
                refused(lambda: C.retire_ws(tester, slot), "queued work")
            C.retire_ws(tester, slot)
            (C.WS_ROOT / ("retired-" + slot)).rename(root / f"old-{i}")
            assert (root / f"old-{i}/repo/scratch-test").read_text() == str(i)
        archives = list((C.STATE / "test-history" / slot).iterdir())
        assert len(archives) == 2 and all((a / "repo.git/HEAD").exists() and
                                          (a / "workspace.json").exists() for a in archives)
        assert draft.read_text() == "unpublished" and C.ws_meta_path(old).exists()
        print("PASS persistent research, isolated test reuse, archive preservation and busy refusal")
