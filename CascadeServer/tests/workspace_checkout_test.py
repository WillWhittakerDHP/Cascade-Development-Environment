"""Real Git checkouts against a disposable origin. Only host allocation is simulated."""
import asyncio
import subprocess
import sys
import tempfile
import threading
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
        refused(lambda: create("missing"), "base:")
        C.ENGINEERING.set(True)
        refused(lambda: create("missing"), "fetch failed")
        C.ENGINEERING.set(False)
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
        C.ENGINEERING.set(True)
        m = create("exp:" + pin)
        assert m["head_at_creation"] == pin and C.read_file(name, rel) == "theorem original : True := trivial\n"
        refused(lambda: create(pin), "already exists")
        # The original remote pin is available independently of the shared mirror or a live checkout.
        C.MIRROR = root / "missing-mirror"
        (C.WS_ROOT / ("retired-" + name)).rename(root / "first-failure")
        C.retire_ws(who, name)
        assert I.source_list(source="exp:" + pin)["files"] == [rel]
        assert I.source_read(rel, source="exp:" + pin)["text"].startswith("theorem original")
        C.ENGINEERING.set(False)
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
        # Made without a commission, it opens only by the name and key its maker was given.
        opened = m["ws"]
        assert opened.startswith(name + ":") and opened.partition(":")[2] not in C.ws_meta_path(name).read_text() and "key_sha256" not in m
        for other in (name, name + ":", name + ":x"):
            refused(lambda: C.create_ws(who, other, base=pin, build="fixture"), "used by other work")
        resumed = C.create_ws(who, opened, base=pin, build="fixture")
        assert resumed["reused"] and resumed["created_at"] == m["created_at"] and resumed["ws"] == opened
        refused(lambda: C.create_ws(who, opened, build="fixture"), "different checkout")
        refused(lambda: create(pin, "lab/other"), "branch:")
        refused(lambda: C.retire_ws(who, name), "is not retired")
        refused(lambda: C.create_ws(who, "another"), "use a research workspace")
        refused(lambda: C.create_ws(who, "another", base="atlas"), "atlas-<name>")
        refused(lambda: C.create_ws(who, "atlas-page"), "use a research workspace")
        C.check_slot(who, "atlas-page", "research", base="atlas")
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
        C.MIRROR = src / ".git"

        # A branch of a commission from before the tree that says it is served, and one with none of main under it.
        git("checkout", "-qb", "lab/b004")
        for f, text in {"CascadeMemory/subjects/x.md": "PLANTED-PROSE", "RESEARCH/x.json": '"PLANTED-PROSE"', "Lessons/x.md": "PLANTED-PROSE", "COMMISSIONS/B004/Own.lean": "def own := 1\n",
                        "CascadeLab/tool.py": "x = 1\n", "Data/x.json": "{}\n", rel: "theorem mine : True := trivial\n"}.items():
            (src / f).parent.mkdir(parents=True, exist_ok=True); (src / f).write_text(text)
        git("add", "."); git("commit", "-qm", "PLANTED-MESSAGE old")
        git("checkout", "-q", "main")
        (src / "ci").mkdir(); (src / "ci/tree.json").write_text('{"served": true}\n'); (src / "Lessons").mkdir(exist_ok=True); (src / "Lessons/a.html").write_text("a")
        file.write_text("theorem main_has_changed_it : True := trivial\n")
        git("add", "."); git("commit", "-qm", "served")
        plain = C.git
        C.git = lambda w, *a, **k: plain(w, *(("-c", "protocol.file.allow=always", *a) if a[0] == "fetch" else a), **k)

        # A workspace is one tree: no commit before its base, no other branch, no tag. It is one commission's.
        for n in range(3):
            (src / "Later.lean").write_text(f"def later := {n}\n")
            git("add", "."); git("commit", "-qm", f"PLANTED-MESSAGE-{n}")
        for d in ("COMMISSIONS/B001", "RESEARCH/records", "sources/N"):
            (src / d).mkdir(parents=True, exist_ok=True)
            (src / d / "README.md").write_text("PLANTED-PROSE\n"); (src / d / "A.lean").write_text("def a := 1\n")
        git("add", "."); git("commit", "-qm", "prose")
        git("tag", "old-tag", pin)
        git("branch", "lab/b002-other"); tip = git("rev-parse", "main")
        one, two = {"commission": "B001", "participant_id": "lead"}, {"commission": "B002", "participant_id": "lead"}

        def make(ws, bound, **kw):
            return C.create_ws(who, ws, build="fixture", bound=bound, **kw)

        def store(ws):
            log = C.git(ws, "log", "--all", "--format=%H %s").split("\n")[:-1]
            blobs = C.git(ws, "cat-file", "--batch-all-objects", "--batch-check").splitlines()
            return [x[:40] for x in log], [b for b in blobs if " commit " in b], C.git(ws, "for-each-ref", "--format=%(refname)").split()

        a = make("cascade-research-2", one)
        assert a["branch"] == "lab/b001-2" and a["head_at_creation"] == tip, a
        log, commits, refs = store("cascade-research-2")
        assert log == [tip] and len(commits) == 1 and set(refs) == {"refs/heads/lab/b001-2", "refs/remotes/origin/main"}, (log, commits, refs)
        assert C.main_base("cascade-research-2", tip) == tip
        tree = C.WS_ROOT / "cascade-research-2/repo"
        assert not list(tree.rglob("README.md")) and (tree / "RESEARCH/records/A.lean").exists(), "prose of past work is left out"
        assert not C.git("cascade-research-2", "status", "--porcelain").strip()
        refused(lambda: make("cascade-research-3", one, branch="lab/b002-other"), "branch:")
        refused(lambda: make("cascade-research-3", one, base="lab/b002-other"), "base:")
        assert make("cascade-research-2", one)["reused"]
        # Another commission takes it only once it is idle and its work is published, and gets a fresh tree.
        refused(lambda: make("cascade-research-2", two), "used by other work")
        with patch.object(C, "HAND_ON_IDLE_SECS", 0):
            mine = C.WS_ROOT / "cascade-research-2" / "repo" / "Mine.lean"
            mine.write_text("theorem planted_by_b001 : True := trivial\n")
            refused(lambda: make("cascade-research-2", two), "not published")
            C.publish(who, "cascade-research-2", push=False, bound=dict(one, role="lead"))
            refused(lambda: make("cascade-research-2", two), "not published")
            C.git("cascade-research-2", "update-ref", C.upstream_ref("lab/b001-2"), "HEAD")
            C.git("cascade-research-2", "-c", "protocol.file.allow=always", "push", "-q", "origin", "HEAD:refs/heads/lab/b001-2")
            b = make("cascade-research-2", two)
            assert b["commission"] == "B002" and b["branch"] == "lab/b002-2" and not mine.exists(), b
            assert store("cascade-research-2")[0] == [tip] and "planted" not in C.git("cascade-research-2", "log", "--all", "-p")
            assert len(list((C.STATE / "handed-on/cascade-research-2").iterdir())) == 1
            # Its own branch resumes, with its own commits and what they start from.
            again = make("cascade-research-3", one, branch="lab/b001-2")
            log = store("cascade-research-3")[0]
            assert (C.WS_ROOT / "cascade-research-3/repo/Mine.lean").exists() and len(log) == 2 and tip in log, log
            assert again["head_at_creation"] != tip and C.main_base("cascade-research-3", again["head_at_creation"]) == tip
            # and still publishes: a store without the past pushes to one that has it
            (C.WS_ROOT / "cascade-research-3/repo/More.lean").write_text("def more := 1\n")
            C.publish(who, "cascade-research-3", push=False, bound=dict(one, role="lead"))
            C.git("cascade-research-3", "-c", "protocol.file.allow=always", "push", "-q", "origin", "HEAD:refs/heads/lab/b001-2")
            assert git("log", "--format=%s", "-1", "lab/b001-2") == "Add More.lean"
            assert "PLANTED-PROSE" in git("show", "lab/b001-2:sources/N/README.md"), "a commit does not delete what was left out"
        # Taken up again, a workspace has no file of a kind it does not publish that Git does not have: a job may have left one.
        repo = C.WS_ROOT / "cascade-research-3/repo"
        for f in ("NOTES.md", "deep/er/log.TXT", ".hidden.tex", "Unfinished.lean", "input.dat", ".lake/build/x.html"):
            (repo / f).parent.mkdir(parents=True, exist_ok=True); (repo / f).write_text("PLANTED-NOTE")
        with patch.object(C, "at_work", return_value=True):
            assert "unpublishable_files_dropped" not in make("cascade-research-3", one, branch="lab/b001-2") and (repo / "NOTES.md").exists()
        assert make("cascade-research-3", one, branch="lab/b001-2")["unpublishable_files_dropped"] == 3
        assert sorted(str(p.relative_to(repo)) for p in repo.rglob("*") if p.is_file() and "PLANTED-NOTE" == p.read_text()) == [".lake/build/x.html", "Unfinished.lean", "input.dat"]
        for f in ("NOTES.md", "a/b.HTML", "Lessons/NOTES.md", "Lessons/a.html", "./x.tex"):
            refused(lambda: C.may_write("cascade-research-3", f, "lead"), "holds Lean, instruments and data")
        for f in ("A.lean", "tool.py", "input.dat", "a.json"):
            C.may_write("cascade-research-3", f, "lead")
        C.may_write("cascade-research-3", "Lessons/a.html", "teacher")
        refused(lambda: C.may_write("cascade-research-3", "Lessons/NOTES.md", "teacher"), "holds Lean")
        C.ENGINEERING.set(True); C.may_write("cascade-research-3", "NOTES.md"); C.ENGINEERING.set(False)
        # Lessons are in a teacher's checkout, and published from there alone, in the kinds they are built from.
        assert not (repo / "Lessons").exists()
        for bound, want in ((dict(one, role="lead"), ["Research/a.json"]), (dict(one, participant_id="teacher-1", role="teacher"), ["Lessons/b.html", "Research/a.json"])):
            ws = "cascade-research-4" if bound["role"] == "teacher" else "cascade-research-5"
            made = make(ws, bound)
            where = C.WS_ROOT / ws / "repo"
            assert (where / "Lessons/a.html").exists() == (bound["role"] == "teacher")
            for f in ("Lessons/b.html", "Lessons/NOTES.md", "Research/a.json", "NOTES.md"):
                (where / f).parent.mkdir(exist_ok=True); (where / f).write_text("x\n")
            assert C.publish(who, ws, push=False, bound=bound)["files"] == want, bound
        # Only a confirmed end of the current holder skips idle time.
        (repo / "Mine.lean").write_text("PLANTED-NOTE")
        ws = "cascade-research-3"
        refused(lambda: make(ws, two, ended="B009"), "used by other work")
        refused(lambda: make(ws, two, missing="B001"), "used by other work")
        job = type("Job", (), {"ws": ws})()
        for queue, jobs in (("running", {"job": job}), ("waiting", [job])):
            with patch.object(C.ADMISSION, queue, jobs):
                refused(lambda: make(ws, two, ended="B001"), "in use")
        assert make(ws, two, ended="B001")["commission"] == "B002" and not (repo / "Unfinished.lean").exists()
        assert (C.WS_ROOT / "retired-cascade-research-3/repo/Mine.lean").read_text() == "PLANTED-NOTE"
        alone = make("cascade-research-6", None)
        refused(lambda: make("cascade-research-6", two), "used by other work")
        with patch.object(C, "HAND_ON_IDLE_SECS", 0):
            (C.WS_ROOT / "cascade-research-6/repo/Loose.lean").write_text("PLANTED-NOTE")
            assert make("cascade-research-6", two)["commission"] == "B002" and not (C.WS_ROOT / "cascade-research-6/repo/Loose.lean").exists()
            # So is a damaged one, which its own commission, still open, is told of.
            C._mark("cascade-research-6", unreadable=C.BEYOND)
            refused(lambda: make("cascade-research-6", two), "lacks objects")
            refused(lambda: make("cascade-research-6", one), "lacks objects")
            with C._CUTTING.setdefault("cascade-research-6", threading.Lock()):
                refused(lambda: make("cascade-research-6", one, ended="B002"), "being repaired")
            before = len(list((C.STATE / "handed-on/cascade-research-6").iterdir()))
            refused(lambda: make("cascade-research-6", two, ended="B002"), "lacks objects")
            (C.WS_ROOT / "retired-cascade-research-6").rename(root / "handed-on-6")
            assert make("cascade-research-6", {"commission": "B003", "participant_id": "lead"}, ended="B002")["commission"] == "B003" and "unreadable" not in C.get_ws("cascade-research-6")
            assert len(list((C.STATE / "handed-on/cascade-research-6").iterdir())) == before + 1
            (C.WS_ROOT / "retired-cascade-research-6").rename(root / "handed-on-6b")
            # What an open commission could never publish does not hold its workspace for good.
            (C.WS_ROOT / "cascade-research-6/repo/job.log").write_text("x")
            assert make("cascade-research-6", one)["commission"] == "B001"
        # A branch that stands on an earlier tree comes forward: its Lean, instruments and data, and nothing else of that tree.
        four = {"commission": "B004", "participant_id": "lead"}
        made = make("cascade-research-7", four, branch="lab/b004")
        where, tip = C.WS_ROOT / "cascade-research-7/repo", git("rev-parse", "main")
        assert made["branch"] == "lab/b004-current" and made["changed_on_main_since"] == [rel] and made["head_at_creation"] == tip, made
        assert all((where / f).exists() for f in ("COMMISSIONS/B004/Own.lean", "CascadeLab/tool.py", "Data/x.json")) and "main_has_changed" in (where / rel).read_text()
        assert "PLANTED" not in C.git("cascade-research-7", "log", "-p", f"{tip}..HEAD") and store("cascade-research-7")[0][1:] == [tip] and len(store("cascade-research-7")[1]) == 2
        assert not (where / "CascadeMemory/subjects").exists()
        assert make("cascade-research-7", four, branch="lab/b004")["reused"]
        C.push_branch, pushed = lambda w, b, h: (C.git(w, "-c", "protocol.file.allow=always", "push", "-q", "origin", f"{h}:refs/heads/{b}"), {"pushed": True})[1], C.push_branch
        C.publish(who, "cascade-research-7", bound=dict(four, role="lead"))
        C.push_branch = pushed
        assert git("rev-parse", "lab/b004-current^") == tip
        again = make("cascade-research-8", four, branch="lab/b004")
        assert again["branch"] == "lab/b004-current" and "brought_forward" not in again and (C.WS_ROOT / "cascade-research-8/repo/COMMISSIONS/B004/Own.lean").exists()
        git("checkout", "-q", "--orphan", "lab/b005"); git("commit", "-qm", "no main under it"); git("checkout", "-q", "main")
        refused(lambda: make("cascade-research-9", {"commission": "B005", "participant_id": "lead"}, branch="lab/b005"), "give `branch` another name")
        # A draft of the Atlas page is that page at the tip of its branch, whatever branch of its name or its commission there is.
        git("checkout", "-q", "--orphan", "atlas"); git("rm", "-rfq", "."); (src / "Atlas/app").mkdir(parents=True)
        (src / C.ATLAS_PAGE).write_text("<html></html>\n"); (src / "Atlas/README.md").write_text("PLANTED-PROSE\n")
        git("add", "Atlas"); git("commit", "-qm", "page"); page = git("rev-parse", "HEAD"); git("checkout", "-q", "main"); git("branch", "lab/atlas-one", "lab/b004")
        for wide in (False, True):
            C.ENGINEERING.set(wide)
            for b in ("lab/b004", "lab/atlas-two", "atlas"):
                refused(lambda: make("atlas-two", four, base="atlas", branch=b), "leave it out")
        C.ENGINEERING.set(False)
        made, where = make("atlas-one", four, base="atlas"), C.WS_ROOT / "atlas-one/repo"
        assert made["head_at_creation"] == page == C.git("atlas-one", "rev-parse", "HEAD").strip() and made["branch"] == "lab/atlas-one"
        assert [str(p.relative_to(where)) for p in where.rglob("*") if p.is_file() and p.name != ".git"] == [C.ATLAS_PAGE], list(where.rglob("*"))
        C.write_file("atlas-one", C.ATLAS_PAGE, "<html>x</html>\n")
        for wide in (False, True):
            C.ENGINEERING.set(wide)
            for call in (*(lambda f=f: C.write_file("atlas-one", f, "PLANTED-NOTE") for f in ("NOTES.md", "Atlas/NOTES.md", "A.lean", "Atlas/app/x.json")), lambda: C.sync_from_remote(who, "atlas-one"),
                         lambda: C.publish(who, "atlas-one", push=False, bound=dict(four, role="lead")), lambda: C.BEAM.get("atlas-one"), lambda: asyncio.run(C.run_job("atlas-one", "python", ["x.py"]))):
                refused(call, "a draft of the Atlas page")
        C.ENGINEERING.set(False)
        # An engineering commission resumes its own as it stands.
        git("branch", "lab/ce-90", "lab/b004")
        assert (make("cascade-research-9", {"commission": "CE-90", "participant_id": "lead"}, branch="lab/ce-90")["branch"]) == "lab/ce-90"
        C.git = plain
        print("PASS one tree per workspace, own branches only, handed on fresh, resumed with its own commits alone")
        print("PASS persistent research, isolated test reuse, archive preservation and busy refusal")
