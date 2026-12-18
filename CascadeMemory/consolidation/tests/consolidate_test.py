#!/usr/bin/env python3
"""The consolidation routine (consolidate.py) on a synthetic checkout.

    python3 CascadeMemory/consolidation/tests/consolidate_test.py

`PartsTest` needs no Lean: where results go for each kind of build, and what the routine says where there is no
tree or no Lean.  `RoutineTest` makes a whole small checkout in a temporary directory (the tools copied beside a
tree of nine files, a foundation of one module compiled on the spot, a git repository of its own) and runs the
routine there as a caller does, one process per call, in portable mode.  It needs only a `lean` on the PATH or a
Lab foundation, and is skipped elsewhere.  Its steps are numbered because they are one history: plan, apply,
repeat, a failing file, a negative control, a blocked family, an interrupted round, a failed check, a resume,
declared history, pinned material, a checkout without git.
"""
import hashlib
import importlib.util
import json
import os
import pathlib
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

HERE = pathlib.Path(__file__).resolve().parent
TOOLS = HERE.parent
sys.path.insert(0, str(TOOLS))
import tree  # noqa: E402

PREFIX = "CascadeMemory/Successor/"
FOUNDATION = "namespace F\ndef double (n : Nat) : Nat := n + n\nend F\n"
FILES = {
    # A repeats three declarations of B, which it imports; D uses A's copies.
    "T/B.lean": """import F.Base
namespace B
def quad (n : Nat) : Nat := F.double (F.double n)
def IsEven (n : Nat) : Prop := ∃ k, n = k + k
theorem quad_even (n : Nat) : IsEven (quad n) := ⟨F.double n, rfl⟩
end B
""",
    "T/A.lean": """import T.B
namespace A
def quad (n : Nat) : Nat := F.double (F.double n)
def IsEven (n : Nat) : Prop := ∃ k, n = k + k
theorem quad_even (n : Nat) : IsEven (quad n) := ⟨F.double n, rfl⟩
def own (n : Nat) : Nat := quad n + 1
end A
""",
    "T/C.lean": """import T.B
namespace C
def further (n : Nat) : Nat := B.quad n + 2
end C
""",
    "T/D.lean": """import T.A
namespace D
theorem sum_even (n : Nat) : A.IsEven (A.quad n + A.quad n) := ⟨A.quad n, rfl⟩
def more (n : Nat) : Nat := A.own n + A.quad n + 3
end D
""",
    # G repeats one definition of E; H uses G's copy.
    "T/E.lean": """import F.Base
namespace E
def triple (n : Nat) : Nat := n + F.double n
end E
""",
    "T/G.lean": """import T.E
namespace G
def triple (n : Nat) : Nat := n + F.double n
def nine (n : Nat) : Nat := triple (triple n) + 4
end G
""",
    "T/H.lean": """import T.G
namespace H
theorem nine_eq (n : Nat) : G.nine n = G.triple (G.triple n) + 4 := rfl
end H
""",
    # Q states again what P proves, under another name: a family the engine leaves to a person.
    "T/P.lean": """import F.Base
namespace P
def IsOdd (n : Nat) : Prop := ∃ k, n = k + k + 1
theorem seven_odd : IsOdd 7 := ⟨3, rfl⟩
end P
""",
    "T/Q.lean": """import T.P
namespace Q
theorem again : P.IsOdd 7 := P.seven_odd
end Q
""",
}
FAILING = "theorem bad : (1 : Nat) = 2 := by decide\n"
EXPECTED_ERROR = "proved that the proposition"
# `migrate.py` with one planted fault, chosen by the file `fault` beside it: the engine itself is the real one.
FAULTY_ENGINE = '''import os, pathlib, signal, sys
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import migrate_real
from migrate_real import *            # noqa: F401,F403
from migrate_real import IDENT, rel_of, shown  # noqa: F401
if __name__ == "__main__":
    fault = (HERE / "fault").read_text().strip()
    if sys.argv[1] == "verify" and fault == "verify-fails":
        print("VERIFY FAILED: a surviving declaration changed (planted by the test)")
        sys.exit(1)
    code = migrate_real.main()
    if sys.argv[1] == "run" and fault == "killed-after-the-edits":
        os.kill(os.getppid(), signal.SIGKILL)
    sys.exit(code)
'''


def load_routine():
    spec = importlib.util.spec_from_file_location("consolidate", TOOLS / "consolidate.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def find_lean():
    """A directory holding `lean`: the Lab's or a portable environment's, else whatever the PATH has."""
    try:
        env = tree.lean_env()[0]
        found = shutil.which("lean", path=env["PATH"])
    except SystemExit:
        found = shutil.which("lean")
    return os.path.dirname(found) if found else None


class Checkout:
    """A checkout of the tools with a tree, outside any other repository."""

    def __init__(self, base, lean_dir=None, git=True):
        self.base = pathlib.Path(base).resolve()
        self.repo, self.found = self.base / "repo", self.base / "found"
        self.tools = self.repo / "CascadeMemory" / "consolidation"
        self.root = self.repo / "CascadeMemory" / "Successor"
        self.tools.mkdir(parents=True)
        for path in [*TOOLS.glob("*.py"), TOOLS / "Dump.lean"]:
            shutil.copyfile(path, self.tools / path.name)
        for name in ("population.workspaces.json", "alternates.json"):        # nothing is withheld here
            (self.tools / name).write_text('{"files": []}\n')
        (self.repo / ".gitignore").write_text(".work/\n__pycache__/\n")
        for rel, text in FILES.items():
            self.write(rel, text)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("CASCADE_")}
        if lean_dir:
            (self.found / "src" / "F").mkdir(parents=True)
            (self.found / "src" / "F" / "Base.lean").write_text(FOUNDATION)
            (self.found / "lean-toolchain").write_text("leanprover/lean4:test\n")
            (self.found / "lake-manifest.json").write_text("{}\n")
            lib = self.found / ".lake" / "build" / "lib" / "lean" / "F"
            lib.mkdir(parents=True)
            self.env["PATH"] = lean_dir + os.pathsep + self.env.get("PATH", "")
            subprocess.run(["lean", f"--root={self.found / 'src'}", "-o", str(lib / "Base.olean"),
                            str(self.found / "src" / "F" / "Base.lean")], env=self.env, check=True)
            self.env.update(CASCADE_CONSOLIDATION_PORTABLE="1", CASCADE_FOUNDATION=str(self.found))
        self.has_git = bool(git and shutil.which("git"))
        if self.has_git:
            self.git("init", "-q")
            self.commit("the synthetic tree")

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def read(self, rel):
        return (self.root / rel).read_text(encoding="utf-8")

    def git(self, *args):
        p = subprocess.run(["git", "-C", str(self.repo), "-c", "user.name=test", "-c", "user.email=test@example.invalid",
                            "-c", "commit.gpgsign=false", *args], capture_output=True, text=True)
        if p.returncode:
            raise AssertionError(f"git {' '.join(args)}: {p.stdout}{p.stderr}")
        return p.stdout

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD").strip()

    def call(self, *args, env=None):
        """One call of the routine, as a caller makes it.  Returns (exit status, the JSON result or the text)."""
        p = subprocess.run([sys.executable, "-I", "-B", str(self.tools / "consolidate.py"), *map(str, args)],
                           cwd=self.repo, env=env or self.env, capture_output=True, text=True)
        try:
            return p.returncode, json.loads(p.stdout)
        except ValueError:
            return p.returncode, p.stdout + p.stderr

    def tracked(self):
        """Every file of the checkout outside the scratch directory, by content."""
        out = {}
        for path in sorted(self.repo.rglob("*")):
            rel = path.relative_to(self.repo)
            if path.is_file() and rel.parts[0] not in (".work", ".git") and "__pycache__" not in rel.parts:
                out[rel.as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        return out

    def scratch(self):
        return self.repo / ".work" / "consolidation"

    def checkpoint(self, label):
        return json.loads((self.scratch() / "consolidate" / "apply" / label / "state.json").read_text())


class PartsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.routine = load_routine()

    def identity(self, kind):
        return {"build_id": f"{kind}-0123456789abcdef", "kind": kind}

    def test_only_the_ordinary_build_writes_the_live_account_and_index(self):
        r = self.routine
        live = r.destination(self.identity("server-ordinary"))
        self.assertTrue(live["live"])
        self.assertEqual((live["index"], live["account"]), (tree.INDEX, r.HERE))
        for kind in ("server-alternate", "portable"):
            dest = r.destination(self.identity(kind))
            self.assertFalse(dest["live"])
            self.assertIn(f"{kind}-0123456789abcdef", str(dest["index"]))
            self.assertTrue(dest["index"].is_relative_to(tree.DATA), dest)
            self.assertTrue(dest["account"].is_relative_to(tree.DATA), dest)
            for path in (dest["index"], dest["account"]):
                self.assertNotIn(path.resolve(), r.live_directories() | {tree.INDEX.resolve()})

    def test_a_candidate_writes_the_index_tree_gives_it_and_never_the_committed_one(self):
        r = self.routine
        with tempfile.TemporaryDirectory() as tmp:
            own = pathlib.Path(tmp).resolve() / "candidate" / "index"
            with unittest.mock.patch.object(tree, "INDEX", own):
                dest = r.destination(self.identity("server-candidate"))
                self.assertEqual((dest["live"], dest["index"], dest["account"]), (False, own, own.parent / "account"))
            # were the settings ever to hand a candidate the committed index, the routine refuses it too
            with unittest.mock.patch.object(tree, "INDEX", TOOLS / "index"):
                with self.assertRaises(r.Halt) as refused:
                    r.destination(self.identity("server-candidate"))
                self.assertEqual(refused.exception.verdict, "refused")

    def test_out_cannot_name_the_live_directories_for_another_build(self):
        r = self.routine
        with tempfile.TemporaryDirectory() as tmp:
            dest = r.destination(self.identity("portable"), tmp)
            self.assertEqual(dest["index"], pathlib.Path(tmp).resolve() / "index")
            self.assertFalse(r.destination(self.identity("server-ordinary"), tmp)["live"])
        for kind in ("portable", "server-alternate", "server-candidate"):
            with self.assertRaises(r.Halt) as refused:
                r.destination(self.identity(kind), TOOLS)             # TOOLS/index is the committed index
            self.assertEqual(refused.exception.verdict, "refused")

    def test_exit_statuses_are_distinct_and_only_clean_is_zero(self):
        codes = self.routine.EXIT
        self.assertEqual(len(set(codes.values())), len(codes))
        self.assertEqual([v for v, code in codes.items() if code == 0], ["clean"])

    def test_without_a_tree_or_without_lean_it_says_so(self):
        with tempfile.TemporaryDirectory(prefix="consolidate-parts-") as tmp:
            co = Checkout(tmp, lean_dir=None, git=False)
            before = co.tracked()
            code, text = co.call("plan", PREFIX + "T/A.lean")
            self.assertEqual(code, 3, text)
            self.assertIn("no Lean environment", text)
            self.assertIn("python_script", text)
            code, doc = co.call("plan", PREFIX + "T/A.lean", "--no-build", "--json")
            self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
            self.assertEqual(doc["survey"]["coverage"]["counts"], {"missing": 3})
            code, text = co.call("apply", "--whole-tree", "--label", "x")
            self.assertEqual(code, 14, text)
            self.assertIn("commission", text)
            code, text = co.call("status")
            self.assertEqual(code, 0, text)
            code, text = co.call("frobnicate.lean")
            self.assertEqual(code, 2, text)
            self.assertEqual(co.tracked(), before)
            shutil.rmtree(co.root)
            code, text = co.call("--whole-tree")
            self.assertEqual(code, 3, text)
            self.assertIn("no Lean tree", text)


class RoutineTest(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        lean_dir = find_lean()
        if not lean_dir:
            raise unittest.SkipTest("no Lean here: the routine's own run is tested where the tools run")
        if not shutil.which("git"):
            raise unittest.SkipTest("no git here: the synthetic checkout is a git repository")
        cls.tmp = tempfile.mkdtemp(prefix="consolidate-test-")
        cls.co = Checkout(cls.tmp, lean_dir)
        cls.live_index = cls.co.tools / "index"

    @classmethod
    def tearDownClass(cls):
        if os.environ.get("CONSOLIDATE_TEST_KEEP"):
            print(f"kept: {cls.tmp}", file=sys.stderr)
        else:
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def plan(self, *args):
        return self.co.call("plan", *args, "-j", "2", "--json")

    def apply(self, *args):
        return self.co.call("apply", *args, "-j", "2", "--json")

    def test_01_plan_edits_nothing_and_sees_the_dependents_of_a_changed_file(self):
        co = self.co
        before = co.tracked()
        code, doc = self.plan(PREFIX + "T/A.lean")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        self.assertEqual(doc["survey"]["affected_set"]["files"], ["T/A.lean", "T/B.lean", "T/D.lean"])   # D imports A
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 3})
        self.assertTrue(doc["survey"]["coverage"]["compared_with"]["partial"])
        merges = {m["delete"]: m for m in doc["survey"]["merges"]}
        self.assertEqual(sorted(merges), ["A.IsEven", "A.quad", "A.quad_even"])
        self.assertEqual(merges["A.quad"]["survivor"], "B.quad")
        self.assertEqual(merges["A.quad"]["callers_moved_in"], [PREFIX + "T/D.lean"])
        self.assertEqual(co.tracked(), before)
        self.assertEqual(co.git("status", "--porcelain"), "")
        self.assertFalse((co.tools / "ledger").exists())
        # the default action is the plan, and a module name or a declaration names the same files
        code, text = co.call("T.A", "-j", "2")
        self.assertEqual(code, 10, text)
        self.assertIn("VERDICT actionable (exit 10)", text.strip().splitlines()[-1])
        code, doc = self.plan("A.own")
        self.assertEqual((code, doc["target"]["resolved"][0]["kind"]), (10, "declaration"), doc)
        self.assertEqual(doc["target"]["resolved"][0]["files"], ["T/A.lean"])
        self.assertEqual(co.tracked(), before)

    def test_02_what_is_not_built_is_missing_and_never_clean(self):
        code, doc = self.plan(PREFIX + "T/E.lean", "--no-build")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual(doc["survey"]["coverage"]["missing"], ["T/E.lean", "T/G.lean", "T/H.lean"])
        self.assertEqual(doc["survey"]["steps"], [])                       # and it built nothing
        code, doc = self.plan(PREFIX + "T/A.lean", "--no-build")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)   # what is there is read as it stands
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 9})
        self.assertEqual(sorted(m["delete"] for m in doc["survey"]["merges"]), ["A.IsEven", "A.quad", "A.quad_even", "G.triple"])
        self.assertEqual(len(doc["survey"]["families"]["unsettled"]), 1)   # and one family it cannot merge

    def test_03_apply_is_refused_without_a_commission_or_on_unknown_changes(self):
        co = self.co
        before = co.tracked()
        code, doc = self.apply(PREFIX + "T/A.lean", "--label", "one")
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        co.write("T/C.lean", co.read("T/C.lean") + "\n")
        code, doc = self.apply(PREFIX + "T/A.lean", "--label", "one", "--commission", "TEST-1")
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("uncommitted", doc["reasons"][0])
        co.git("checkout", "--", ".")
        self.assertEqual(co.tracked(), before)

    def test_04_apply_merges_the_duplicates_moves_the_callers_and_keeps_the_build(self):
        co = self.co
        head = co.git("rev-parse", "HEAD")
        code, doc = self.apply(PREFIX + "T/A.lean", "--label", "one", "--commission", "TEST-1", "--participant", "tester")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        a, d = co.read("T/A.lean"), co.read("T/D.lean")
        for gone in ("def quad", "def IsEven", "theorem quad_even"):
            self.assertNotIn(gone, a)
        self.assertIn("def own", a)
        self.assertNotIn("A.quad", d)
        self.assertNotIn("A.IsEven", d)
        self.assertIn("B.IsEven (B.quad n + B.quad n)", d)
        self.assertIn("A.own n", d)
        for text in (a, d):
            for forbidden in ("abbrev", "export", "deprecated", "sorry", "axiom"):
                self.assertNotIn(forbidden, text)
        self.assertEqual(co.read("T/B.lean"), FILES["T/B.lean"])
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 3})    # every file that compiled still does
        rounds = [r for r in doc["rounds"] if r["status"] == "completed"]
        self.assertEqual([(r["declarations_deleted"], r["changed_files"]) for r in rounds], [(3, ["T/A.lean", "T/D.lean"])])
        ledger = json.loads((co.tools / "ledger" / "one-r1.json").read_text())
        self.assertEqual(ledger["authority"]["commission"], "TEST-1")
        self.assertEqual(ledger["authority"]["participant"], "tester")
        self.assertEqual(ledger["result"]["declarations_changed"], 0)
        state = co.checkpoint("one")
        self.assertEqual((state["commission"], state["status"], len(state["deleted"])), ("TEST-1", "clean", 3))
        self.assertIsNone(state["in_progress"])
        prior = co.scratch() / "consolidate" / "apply" / "one" / "rounds" / "r1" / "pre"
        self.assertEqual((prior / "T" / "A.lean").read_text(), FILES["T/A.lean"])     # what an undo needs is kept
        # it commits nothing, and the build is not the ordinary one, so the live index is not written
        self.assertEqual(co.git("rev-parse", "HEAD"), head)
        self.assertFalse(self.live_index.exists())
        self.assertFalse(any((co.tools / name).exists() for name in ("ACCOUNT.md", "account.json", "RESIDUALS.md")))
        index = co.repo / doc["refresh"]["index"]
        self.assertTrue(index.is_relative_to(co.scratch() / "candidates"), index)
        self.assertIn(doc["foundation"]["build_id"], str(index))
        meta = json.loads((index / "META.json").read_text())
        self.assertEqual(meta["source"]["foundation"], doc["foundation"]["build_id"])
        self.assertEqual(meta["source"]["revision"], head.strip())
        self.assertIn("not yet committed", meta["source"]["revision_note"])
        self.assertEqual((meta["routine"]["label"], meta["routine"]["commission"]), ("one", "TEST-1"))
        self.assertEqual(meta["routine"]["coverage"], {"ok": 9})            # the index describes the whole tree
        self.assertIn("consolidation routine's last result", (index / "REPORT.md").read_text())

    def test_05_a_second_apply_and_a_second_plan_change_nothing_and_reuse_the_result(self):
        co = self.co
        before = co.tracked()
        scratch = co.scratch()
        index = next((scratch / "candidates").glob("*/index/META.json"))
        stamp, build = index.stat().st_mtime_ns, (scratch / "consolidate" / "logs" / "build.log").stat().st_mtime_ns
        code, doc = self.apply("--label", "one", "--resume")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertIn("unchanged", doc)
        code, doc = self.plan(PREFIX + "T/A.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertIn("unchanged", doc)
        self.assertNotIn("survey", doc)                                   # nothing was rebuilt or read again
        self.assertEqual((scratch / "consolidate" / "logs" / "build.log").stat().st_mtime_ns, build)
        self.assertEqual(index.stat().st_mtime_ns, stamp)
        self.assertEqual(co.tracked(), before)
        code, text = co.call("status")
        self.assertEqual(code, 0, text)
        self.assertIn("Checkpoint one (commission TEST-1): clean; 3 declaration(s) deleted", text)
        # once the edits are committed the index is written again, for the revision that now names the tree
        head = co.commit("label one")
        code, doc = self.apply(PREFIX + "T/A.lean", "--label", "one", "--commission", "TEST-1")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual((doc["refresh"]["revision"], doc["refresh"]["note"], doc["refresh"]["rewritten"]), (head, None, True))
        self.assertEqual([r["status"] for r in doc["rounds"]], ["completed"])   # and no new round
        self.assertEqual(co.git("status", "--porcelain"), "")
        # a changed dependency is seen: the recorded result is not reused when a file of the set changes
        co.write("T/B.lean", FILES["T/B.lean"].replace("end B", "def extra (n : Nat) : Nat := n + 5\nend B"))
        code, doc = self.plan(PREFIX + "T/A.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertNotIn("unchanged", doc)
        self.assertEqual(doc["survey"]["steps"][0]["compiled"], 3)             # B, and A and D that rest on it
        co.git("checkout", "--", ".")
        # put back, B and everything resting on it is stale until built again; the whole tree still has one
        # family nobody has settled
        code, doc = self.plan("--whole-tree", "--no-build")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual(doc["survey"]["coverage"]["stale"], ["T/A.lean", "T/B.lean", "T/D.lean"])
        self.assertEqual(doc["survey"]["coverage"]["missing"], ["T/C.lean"])
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)      # G's copy is still to merge
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 9})
        self.assertEqual(len(doc["survey"]["families"]["unsettled"]), 1)

    def test_06_a_failing_file_is_incomplete_and_a_negative_control_is_counted_apart(self):
        co = self.co
        co.write("T/Bad.lean", FAILING)
        code, doc = self.plan(PREFIX + "T/Bad.lean")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual([row["file"] for row in doc["survey"]["coverage"]["failed"]], ["T/Bad.lean"])
        controls = {"schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1",
                    "controls": [{"file": "T/Bad.lean", "reason": "asserts the opposite of a true statement",
                                  "expected_error": EXPECTED_ERROR}]}
        (co.tools / "negative_controls.json").write_text(json.dumps(controls))
        code, doc = self.plan(PREFIX + "T/Bad.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)          # it fails as recorded: expected
        cov = doc["survey"]["coverage"]
        self.assertEqual((cov["counts"], cov["negative_controls"]["failed_as_expected"]), ({}, ["T/Bad.lean"]))
        controls["controls"][0]["expected_error"] = "some other error"
        (co.tools / "negative_controls.json").write_text(json.dumps(controls))
        code, doc = self.plan(PREFIX + "T/Bad.lean")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # failing for another reason is a failure
        controls["controls"][0]["expected_error"] = EXPECTED_ERROR
        (co.tools / "negative_controls.json").write_text(json.dumps(controls))
        co.write("T/Bad.lean", "theorem bad : (1 : Nat) = 1 := by decide\n")
        code, doc = self.plan(PREFIX + "T/Bad.lean")
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)        # a control that compiles is a failed check
        self.assertEqual(doc["survey"]["coverage"]["negative_controls"]["compiled"], ["T/Bad.lean"])
        (co.root / "T" / "Bad.lean").unlink()
        (co.tools / "negative_controls.json").unlink()
        self.assertEqual(co.git("status", "--porcelain"), "")

    def test_07_a_family_the_engine_cannot_merge_is_blocked_until_a_ledger_settles_it(self):
        co = self.co
        code, doc = self.plan(PREFIX + "T/Q.lean")
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 2})
        self.assertEqual(doc["survey"]["merges"], [])
        left = doc["survey"]["families"]["unsettled"]
        self.assertEqual(len(left), 1, left)
        self.assertEqual(sorted(m["name"] for m in left[0]["members"]), ["P.seven_odd", "Q.again"])
        self.assertTrue(left[0]["why"])
        (co.tools / "ledger" / "kept.json").write_text(json.dumps({"kept": [{"name": "Q.again", "why": "kept by the test"}]}))
        code, doc = self.plan(PREFIX + "T/Q.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual(doc["survey"]["families"]["by_standing"], {"settled": 1})
        co.commit("a recorded difference")

    def test_08_an_interrupted_round_and_a_failed_check_stop_with_a_checkpoint_and_resume_continues(self):
        co = self.co
        shutil.copyfile(co.tools / "migrate.py", co.tools / "migrate_real.py")
        real = (co.tools / "migrate.py").read_text()
        try:
            (co.tools / "migrate.py").write_text(FAULTY_ENGINE)
            # the routine is killed after the engine's edits and before its checks
            (co.tools / "fault").write_text("killed-after-the-edits")
            code, text = self.apply(PREFIX + "T/G.lean", "--label", "two", "--commission", "TEST-2")
            self.assertEqual(code, -signal.SIGKILL, text)
            self.assertNotIn("def triple", co.read("T/G.lean"))               # the edits are there, unverified
            self.assertEqual(co.checkpoint("two")["in_progress"]["n"], 1)
            code, doc = self.apply(PREFIX + "T/G.lean", "--label", "two", "--commission", "TEST-2")
            self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
            self.assertIn("--resume", " ".join(doc["lines"]))
            # --resume rolls that round back, tries again, and this time a check fails
            (co.tools / "fault").write_text("verify-fails")
            code, doc = self.apply("--label", "two", "--resume")
            self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
            self.assertIn("migrate.py verify", doc["reasons"][0])
            self.assertIn("apply --label two --commission TEST-2 --resume", " ".join(doc["lines"]))
            self.assertEqual((co.read("T/G.lean"), co.read("T/H.lean")), (FILES["T/G.lean"], FILES["T/H.lean"]))
            self.assertEqual(sorted(p.name for p in (co.tools / "ledger").glob("two-*")), [])
            state = co.checkpoint("two")
            self.assertEqual([(r["n"], r["status"]) for r in state["rounds"]], [(1, "rolled-back"), (2, "rolled-back")])
            self.assertEqual((state["status"], state["in_progress"], state["deleted"]), ("stopped", None, []))
            kept = co.scratch() / "consolidate" / "apply" / "two" / "rounds" / "r2" / "ledger.two-r2.not-applied.json"
            self.assertTrue(kept.is_file())
            self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
            # the same plan on the same tree with the same tools would fail the same way: no progress, said at once
            code, doc = self.apply("--label", "two", "--resume")
            self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
            self.assertIn("no progress", doc["reasons"][0])
            self.assertEqual(co.read("T/G.lean"), FILES["T/G.lean"])
        finally:
            (co.tools / "migrate.py").write_text(real)
            (co.tools / "migrate_real.py").unlink()
            (co.tools / "fault").unlink(missing_ok=True)
        # with the fault gone, the resume carries the round out
        code, doc = self.apply("--label", "two", "--resume")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertNotIn("def triple", co.read("T/G.lean"))
        self.assertIn("E.triple (E.triple n) + 4", co.read("T/H.lean"))
        state = co.checkpoint("two")
        self.assertEqual([r["status"] for r in state["rounds"]], ["rolled-back", "rolled-back", "completed"])
        self.assertEqual(state["rounds"][-1]["ledger"], "CascadeMemory/consolidation/ledger/two-r3.json")
        self.assertEqual([d["name"] for d in state["deleted"]], ["G.triple"])
        co.commit("label two")

    def test_09_the_whole_tree_and_a_round_limit(self):
        co = self.co
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 9})
        self.assertFalse(doc["survey"]["coverage"]["compared_with"]["partial"])
        # a new copy, and a limit of no rounds: stopped, visibly, with the command that continues
        co.write("T/N.lean", "import T.E\nnamespace N\ndef triple (n : Nat) : Nat := n + F.double n\n"
                             "def six (n : Nat) : Nat := triple n + triple n\nend N\n")
        co.commit("a new file with a copy")
        code, doc = self.apply("--whole-tree", "--label", "three", "--commission", "TEST-3", "--max-rounds", "0")
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("--max-rounds", doc["reasons"][0])
        self.assertIn("def triple", co.read("T/N.lean"))
        code, doc = self.apply("--label", "three", "--resume")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertNotIn("def triple", co.read("T/N.lean"))
        self.assertIn("open E (triple)", co.read("T/N.lean"))             # the copy's own file now reads the survivor
        self.assertFalse(self.live_index.exists())
        co.commit("label three")

    def test_10_declared_history_is_named_counted_apart_and_never_called_compared(self):
        co = self.co
        co.write("T/Old.lean", FAILING)
        co.write("T/OnOld.lean", "import T.Old\nnamespace OnOld\ndef a (n : Nat) : Nat := n + 31\nend OnOld\n")
        co.write("T/OnOld2.lean", "import T.OnOld\nnamespace OnOld2\ndef b (n : Nat) : Nat := OnOld.a n + 32\nend OnOld2\n")
        code, doc = self.plan(PREFIX + "T/Old.lean")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # undeclared, it is a failure
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"blocked": 2, "failed": 1})
        declared = {"schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1", "controls": [],
                    "history": [{"file": "T/Old.lean", "reason": "a snapshot kept as it was; not maintained"}]}
        (co.tools / "negative_controls.json").write_text(json.dumps(declared))
        code, doc = self.plan(PREFIX + "T/Old.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        cov = doc["survey"]["coverage"]
        self.assertEqual(cov["counts"], {"excluded": 3})                      # not ok, not covered: excluded
        self.assertEqual((cov["excluded_history"]["failed"], cov["excluded_history"]["blocked_only_behind_them"]),
                         (["T/Old.lean"], ["T/OnOld.lean", "T/OnOld2.lean"]))
        self.assertIn("3 file(s) excluded as declared history (not compared)", doc["reasons"])
        for args in (("plan", PREFIX + "T/Old.lean", "-j", "2"), ("status",)):   # the second plan reuses the result
            code, text = co.call(*args)
            self.assertEqual(code, 0, text)
            verdict = [ln for ln in text.splitlines() if ln.strip().startswith("VERDICT")][-1]
            self.assertIn("clean (exit 0)", verdict)
            self.assertIn("3 file(s) excluded as declared history (not compared)", verdict)
            for name in ("T/Old.lean", "T/OnOld.lean", "T/OnOld2.lean"):
                self.assertIn(name, text)
            self.assertIn("NOT COMPARED", text)
        self.assertIn("Unchanged since the clean result", text)
        # blocked behind declared history and behind an ordinary failure as well: incomplete
        co.write("T/Bad2.lean", FAILING.replace("bad", "bad2"))
        co.write("T/Both.lean", "import T.OnOld\nimport T.Bad2\nnamespace Both\ndef c (n : Nat) : Nat := n + 33\nend Both\n")
        code, doc = self.plan(PREFIX + "T/Both.lean")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"blocked": 1, "excluded": 2, "failed": 1})
        self.assertEqual([row["file"] for row in doc["survey"]["coverage"]["blocked"]], ["T/Both.lean"])
        self.assertIn("2 file(s) excluded as declared history (not compared)", doc["reasons"])
        (co.root / "T" / "Bad2.lean").unlink()
        (co.root / "T" / "Both.lean").unlink()
        # a declared history file that compiles after all is compared like any file, with a notice
        co.write("T/Old.lean", "theorem old : (1 : Nat) = 1 := by decide\n")
        code, doc = self.plan(PREFIX + "T/Old.lean")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 3})
        self.assertEqual(doc["survey"]["coverage"]["excluded_history"]["now_compile"], ["T/Old.lean"])
        self.assertIn("1 declared history file(s) now compile: remove the exclusion", doc["reasons"])
        for name in ("Old", "OnOld", "OnOld2"):
            (co.root / "T" / f"{name}.lean").unlink()
        (co.tools / "negative_controls.json").unlink()
        self.assertEqual(co.git("status", "--porcelain"), "")

    def test_11_pinned_material_is_never_deleted_from_rewritten_or_made_a_survivor(self):
        co = self.co
        # K is pinned and UK repeats it; L is pinned and repeats E's definition, which G's users already read
        k = "import F.Base\nnamespace K\ndef penta (n : Nat) : Nat := n + F.double (F.double n)\nend K\n"
        l = "import T.E\nnamespace L\ndef triple (n : Nat) : Nat := n + F.double n\ndef uses (n : Nat) : Nat := triple n + 41\nend L\n"
        uk = ("import Pinned.Src.K\nnamespace UK\ndef penta (n : Nat) : Nat := n + F.double (F.double n)\n"
              "def ten (n : Nat) : Nat := penta n + penta n + 42\nend UK\n")
        co.write("Pinned/Src/K.lean", k)
        co.write("Pinned/Src/L.lean", l)
        co.write("T/UK.lean", uk)
        co.commit("pinned material and a file that repeats it")
        # were nothing pinned, the engine would delete from L and move UK onto K
        (co.tools / "settings.json").write_text(json.dumps({"pinned": []}))
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        self.assertEqual(sorted(m["delete"] for m in doc["survey"]["merges"]), ["L.triple", "UK.penta"])
        (co.tools / "settings.json").unlink()                                 # the default: Pinned/ is pinned
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual(doc["survey"]["merges"], [])
        self.assertEqual(doc["survey"]["families"]["unsettled"], [])
        self.assertEqual(doc["survey"]["families"]["by_standing"].get("settled"), 3)   # the two, and P/Q kept earlier
        self.assertEqual(doc["survey"]["engine"]["left_to_judgment"].get("also in pinned material of the tree (kept as it came)"), 2)
        residuals = json.loads((co.scratch() / "account" / "residuals.json").read_text())
        pinned = [r for r in residuals if r["status"] == "pinned history"]
        self.assertEqual(sorted(m["name"] for r in pinned for m in r["members"]),
                         ["E.triple", "K.penta", "L.triple", "UK.penta"])
        code, doc = self.apply("--whole-tree", "--label", "five", "--commission", "TEST-5")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual((co.read("Pinned/Src/K.lean"), co.read("Pinned/Src/L.lean"), co.read("T/UK.lean")), (k, l, uk))
        self.assertEqual([r for r in doc["rounds"] if r["status"] == "completed"], [])
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")

    def test_12_without_git_and_without_the_whole_build_the_index_is_not_claimed(self):
        co = self.co
        shutil.rmtree(co.repo / ".git")
        co.write("T/M.lean", "import T.E\nnamespace M\ndef triple (n : Nat) : Nat := n + F.double n\n"
                             "def twelve (n : Nat) : Nat := triple n + 12\nend M\n")
        co.write("T/Z.lean", "import F.Base\nnamespace Z\ndef apart (n : Nat) : Nat := F.double n + 21\nend Z\n")
        code, doc = self.apply(PREFIX + "T/M.lean", "--label", "four", "--commission", "TEST-4")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # merged and verified; the index is stale
        self.assertNotIn("def triple", co.read("T/M.lean"))
        self.assertIn("were not refreshed", " ".join(doc["reasons"]))
        self.assertIn("--resume --whole-tree", " ".join(doc["lines"]))
        state = co.checkpoint("four")
        self.assertEqual((state["git"], len(state["start"]["tree_digest"])), (False, 64))
        code, doc = self.apply("--label", "four", "--resume", "--whole-tree")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # built; no revision names the tree
        self.assertIn("--source-revision", " ".join(doc["reasons"]))
        code, doc = self.apply("--label", "four", "--resume", "--source-revision", "0" * 40)
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertEqual(doc["refresh"]["revision"], "0" * 40)
        self.assertIn("identified by content", doc["refresh"]["note"])
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 15})


if __name__ == "__main__":
    unittest.main(verbosity=1)
