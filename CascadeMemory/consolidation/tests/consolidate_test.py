#!/usr/bin/env python3
"""The consolidation routine (consolidate.py) on a synthetic checkout.

    python3 CascadeMemory/consolidation/tests/consolidate_test.py

`PartsTest` needs no Lean: where results go for each kind of build, and what the routine says where there is no
tree or no Lean.  `RoutineTest` makes a whole small checkout in a temporary directory (the tools copied beside a
tree of nine files, a foundation of one module compiled on the spot, a git repository of its own) and runs the
routine there as a caller does, one process per call, in portable mode.  It needs only a `lean` on the PATH or a
Lab foundation, and is skipped elsewhere.  Its steps are numbered because they are one history: plan, apply,
repeat, a failing file, a negative control, a blocked family, an interrupted round, a failed check, a resume,
declared history, pinned material, each check of a round failing in turn, an engine that outlives the routine,
another label, a hand edit before a resume, what ends a reused result, an unread file, an absent control, a git
that cannot answer, a checkout without git, stale account files.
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
import time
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
FAULTY_ENGINE = '''import json, os, pathlib, signal, sys, time
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import migrate_real
from migrate_real import *            # noqa: F401,F403
from migrate_real import IDENT, rel_of, shown  # noqa: F401
import tree
if __name__ == "__main__":
    fault = (HERE / "fault").read_text().strip() if (HERE / "fault").is_file() else ""
    cmd = sys.argv[1]
    if cmd == "verify" and fault == "verify-fails":
        print(json.dumps({"before": 1, "after": 1, "in_both": 1, "changed": 1, "first": ["planted by the test"]}, indent=1))
        sys.exit(1)
    if cmd == "verify" and fault == "verify-crashes":
        raise RuntimeError("planted by the test: the comparison crashed")
    if cmd == "run" and fault == "run-refuses":
        sys.exit("planted by the test: the engine refuses")
    code = migrate_real.main()
    if cmd == "run":
        ledger = HERE / "ledger" / (sys.argv[sys.argv.index("--label") + 1] + ".json")
        if fault == "killed-after-the-edits":
            os.kill(os.getppid(), signal.SIGKILL)
        elif fault == "outlives-the-routine":
            os.kill(os.getppid(), signal.SIGKILL)
            time.sleep(8)
        elif fault == "garbles-the-ledger":
            ledger.write_text("{ not json")
        elif fault == "deletes-nothing":
            doc = json.loads(ledger.read_text())
            for f in doc["families"]:
                f["taken_back"] += [dict(d, why={"error": "planted by the test"}) for d in f["deleted"]]
                f["deleted"] = []
            ledger.write_text(json.dumps(doc))
        elif fault == "leaves-a-name":
            doc = json.loads(ledger.read_text())
            d = doc["families"][0]["deleted"][0]
            doc["result"]["deleted_names_still_declared"] = [{"file": d["file"], "name": d["name"]}]
            ledger.write_text(json.dumps(doc))
        elif fault.startswith("writes:"):                   # writes:REL:TEXT, after the engine's own build
            _, rel, text = fault.split(":", 2)
            (tree.ROOT / rel).write_text(text + "\\n")
        elif fault.startswith("unreads:"):                  # the reader "failed" on this file after the round
            index = tree.DATA / "dump" / "INDEX.json"
            doc = json.loads(index.read_text())
            for row in doc["units"].values():
                if row.get("file", "").endswith(fault.split(":", 1)[1]):
                    row.update(state="read failed", read_error="stack overflow (planted by the test)")
                    row.pop("dump", None)
            index.write_text(json.dumps(doc))
    sys.exit(code)
'''
COPY_X = ("import T.E\nnamespace X\ndef triple (n : Nat) : Nat := n + F.double n\n"
          "def fifteen (n : Nat) : Nat := triple n + 15\nend X\n")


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
            # TOOLS/index is the committed index; a directory inside it, or inside the tools, is no better
            for out in (TOOLS, TOOLS / "index", TOOLS / "index" / "mine", TOOLS / "somewhere" / "deep"):
                with self.assertRaises(r.Halt) as refused:
                    r.destination(self.identity(kind), out)
                self.assertEqual(refused.exception.verdict, "refused", out)

    def test_a_rollback_restores_only_what_the_round_could_rewrite_removes_nothing_and_keeps_what_it_replaces(self):
        r = self.routine
        with tempfile.TemporaryDirectory() as tmp:
            root, rdir = pathlib.Path(tmp) / "tree", pathlib.Path(tmp) / "round"
            for rel, text in (("T/A.lean", "a0\n"), ("T/B.lean", "b0\n"), ("T/C.lean", "c0\n"), ("Pinned/K.lean", "k0\n")):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(text)
            rdir.mkdir()
            with unittest.mock.patch.object(tree, "ROOT", root):
                tree.write_json(rdir / "tree-before.json", {rel: tree.file_sha(root / rel) for rel in tree.files(root)})
                hashes = r.snapshot_sources(rdir / "pre", {"T/A.lean", "T/B.lean"})      # the round's reach
                (root / "T" / "A.lean").write_text("a1: the engine's edit, then a hand edit\n")
                (root / "T" / "B.lean").unlink()                                        # the engine emptied it
                (root / "T" / "C.lean").write_text("c1: a hand fix elsewhere\n")
                (root / "T" / "Hand.lean").write_text("written by hand after the stop\n")
                (root / "Pinned" / "New.lean").write_text("pinned material brought in after the stop\n")
                present = sorted(p.relative_to(root).as_posix() for p in root.rglob("*.lean"))
                with unittest.mock.patch.object(tree, "files", lambda: present):
                    touched = r.restore_sources(rdir, hashes)
                    elsewhere = r.changed_elsewhere(rdir, hashes)
            self.assertEqual(touched, ["T/A.lean", "T/B.lean"])
            self.assertEqual(((root / "T" / "A.lean").read_text(), (root / "T" / "B.lean").read_text()), ("a0\n", "b0\n"))
            self.assertEqual((rdir / "overwritten" / "T" / "A.lean").read_text(), "a1: the engine's edit, then a hand edit\n")
            self.assertEqual((root / "T" / "C.lean").read_text(), "c1: a hand fix elsewhere\n")       # left as it is
            self.assertTrue((root / "T" / "Hand.lean").is_file())                                    # nothing is removed
            self.assertTrue((root / "Pinned" / "New.lean").is_file())
            self.assertEqual(elsewhere, ["Pinned/New.lean", "T/C.lean", "T/Hand.lean"])               # and they are named

    def test_the_engine_writes_nothing_when_a_pinned_file_would_change(self):
        import migrate
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for rel, text in (("Pinned/K.lean", "k0\n"), ("T/A.lean", "a0\n")):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(text)
            rendered = ({"Pinned/K.lean": "k1\n", "T/A.lean": "a1\n"}, {}, {}, {})
            with unittest.mock.patch.object(tree, "ROOT", root), \
                    unittest.mock.patch.object(migrate, "write_tree", lambda plan, rnd, off: rendered):
                with self.assertRaises(SystemExit) as refused:
                    migrate.flush(None, None, set())
            self.assertIn("pinned", str(refused.exception))
            self.assertEqual(((root / "Pinned" / "K.lean").read_text(), (root / "T" / "A.lean").read_text()), ("k0\n", "a0\n"))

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
            self.assertIn("Round 1 was rolled back: 2 file(s) put back as they were before it: T/G.lean, T/H.lean",
                          " ".join(doc["lines"]))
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

    def faulty(self, fault, *args):
        """One apply with the real engine and one planted fault."""
        co = self.co
        shutil.copyfile(co.tools / "migrate.py", co.tools / "migrate_real.py")
        real = (co.tools / "migrate.py").read_text()
        try:
            (co.tools / "migrate.py").write_text(FAULTY_ENGINE)
            (co.tools / "fault").write_text(fault)
            return self.apply(*args)
        finally:
            (co.tools / "migrate.py").write_text(real)
            (co.tools / "migrate_real.py").unlink()
            (co.tools / "fault").unlink(missing_ok=True)

    def round_dir(self, label, n):
        return self.co.scratch() / "consolidate" / "apply" / label / "rounds" / f"r{n}"

    def test_12_each_check_of_a_round_stops_it_says_what_is_kept_and_puts_the_tree_back(self):
        co = self.co
        co.write("T/X.lean", COPY_X)
        co.write("T/UX.lean", "import T.X\nnamespace UX\ndef thirty (n : Nat) : Nat := X.triple n + X.fifteen n\nend UX\n")
        co.commit("a copy, and a file that uses it")
        target = PREFIX + "T/X.lean"

        def stopped(fault, label, code, verdict, said):
            got, doc = self.faulty(fault, target, "--label", label, "--commission", "TEST-F")
            self.assertEqual((got, doc["verdict"]), (code, verdict), (fault, doc))
            self.assertIn(said, doc["reasons"][0], fault)
            lines = " ".join(doc["lines"])
            self.assertIn("Kept: 0 verified round(s), 0 declaration(s) deleted.", lines, fault)
            self.assertIn("The tree holds no edit of this label.", lines, fault)
            self.assertIn(f"apply --label {label} --commission TEST-F --resume", lines, fault)
            self.assertEqual((co.read("T/X.lean"), co.checkpoint(label)["in_progress"]), (COPY_X, None), fault)
            self.assertEqual(sorted(q.name for q in (co.tools / "ledger").glob(label + "-*")), [], fault)
            self.assertEqual(co.checkpoint(label)["status"], verdict, fault)
            return doc

        # the engine refuses, or ends otherwise than well
        stopped("run-refuses", "f1", 13, "stopped", "the engine did not complete")
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
        # the comparison crashes: a tool that failed, never "a declaration changed"; the round may be tried again
        doc = stopped("verify-crashes", "f2", 3, "tool-failure", "did not finish")
        self.assertNotIn("changed", doc["reasons"][0].replace("unchanged", ""))
        self.assertTrue(co.checkpoint("f2")["rounds"][-1]["retry"])
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
        # the comparison finds a surviving declaration changed
        stopped("verify-fails", "f3", 13, "stopped", "surviving declaration(s) changed")
        # a file that compiled does not compile after the round
        doc = stopped("writes:T/UX.lean:theorem broken : (1 : Nat) = 2 := rfl", "f4", 13, "stopped", "compiled before it do not now")
        self.assertIn("T/UX.lean", " ".join(doc["lines"]))
        self.assertIn("theorem broken", (self.round_dir("f4", 1) / "overwritten" / "T" / "UX.lean").read_text())
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
        # a deleted name is still declared
        doc = stopped("leaves-a-name", "f5", 13, "stopped", "deleted name(s) are still there")
        self.assertIn("X.triple is still declared", " ".join(doc["lines"]))
        # the finder cannot read a rewritten file nothing else uses: the comparison passes, with that file not compared
        doc = stopped("unreads:T/UX.lean", "f6", 13, "stopped", "the finder could not read 1 file(s) after the round")
        self.assertIn("T/UX.lean (read failed)", " ".join(doc["lines"]))
        # an error of the routine itself: no traceback as the only output, the tree put back, the log kept
        doc = stopped("garbles-the-ledger", "f7", 13, "stopped", "an error the routine did not expect (JSONDecodeError")
        self.assertIn("Traceback", (co.scratch() / "consolidate" / "logs" / "error-f7.log").read_text())
        self.assertTrue((self.round_dir("f7", 1) / "ledger.f7-r1.not-applied.json").is_file())
        # the engine keeps none of its merges: no progress, and the same plan is not tried twice
        stopped("deletes-nothing", "f8", 13, "stopped", "no progress: round 1 deleted nothing")
        self.assertEqual(co.checkpoint("f8")["rounds"][-1]["status"], "no-deletion")
        code, doc = self.faulty("deletes-nothing", "--label", "f8", "--resume")     # (the same tools: the same engine)
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("no progress: round 1 had this same plan", doc["reasons"][0])
        self.assertEqual(len(co.checkpoint("f8")["rounds"]), 1)
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
        # a negative control that the round leaves no longer failing as recorded
        co.write("T/Ctl.lean", "import T.X\n" + FAILING)
        (co.tools / "negative_controls.json").write_text(json.dumps({
            "schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1",
            "controls": [{"file": "T/Ctl.lean", "reason": "must fail", "expected_error": EXPECTED_ERROR}]}))
        co.commit("a negative control resting on the copy")
        doc = stopped("writes:T/Ctl.lean:import T.X", "f9", 13, "stopped", "negative control(s) no longer fail as recorded: T/Ctl.lean")
        self.assertEqual(co.read("T/Ctl.lean"), "import T.X\n" + FAILING)
        (co.root / "T" / "Ctl.lean").unlink()
        (co.tools / "negative_controls.json").unlink()
        co.commit("the control goes")
        # a pinned file changed during the round: stopped; it is beyond the round's reach, so it is named and left
        doc = stopped("writes:Pinned/Src/K.lean:-- changed during the round", "f10", 13, "stopped",
                      "pinned material of the tree was changed: Pinned/Src/K.lean")
        self.assertIn("left as they are", " ".join(doc["lines"]))
        self.assertIn("Pinned/Src/K.lean", " ".join(doc["lines"]))
        co.git("checkout", "--", ".")
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")

    def test_13_a_surviving_engine_another_label_and_a_hand_edit_before_the_resume(self):
        co = self.co
        target = PREFIX + "T/X.lean"
        code, text = self.faulty("outlives-the-routine", target, "--label", "g1", "--commission", "TEST-G")
        self.assertEqual(code, -signal.SIGKILL, text)
        # the engine is still at work: nothing is rolled back under it
        code, doc = self.apply("--label", "g1", "--resume")
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("an apply is at work", doc["reasons"][0])
        self.assertNotIn("def triple", co.read("T/X.lean"))                    # the unverified edits are still there
        time.sleep(9)
        # another label is not started over the interrupted round
        code, doc = self.apply(target, "--label", "g2", "--commission", "TEST-G")
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("label g1 was interrupted", doc["reasons"][0])
        self.assertIn("apply --label g1 --resume", " ".join(doc["lines"]))
        # edits made by hand before the resume: a new file, a fix elsewhere, a fix in a file of the round
        co.write("T/Hand.lean", "namespace Hand\ndef x (n : Nat) : Nat := n + 51\nend Hand\n")
        co.write("T/C.lean", FILES["T/C.lean"] + "-- a note made by hand\n")
        by_hand = co.read("T/UX.lean") + "-- a fix made by hand\n"
        co.write("T/UX.lean", by_hand)
        code, doc = self.apply("--label", "g1", "--resume")
        self.assertIn(code, (0, 11), doc)
        lines = " ".join(doc["lines"])
        self.assertIn("Round 1 was rolled back: 2 file(s) put back as they were before it: T/UX.lean, T/X.lean", lines)
        self.assertEqual((self.round_dir("g1", 1) / "overwritten" / "T" / "UX.lean").read_text(), by_hand)   # kept
        self.assertIn("2 other file(s) changed since the round began and are left as they are", lines)
        self.assertIn("T/C.lean, T/Hand.lean", lines)
        self.assertTrue((co.root / "T" / "Hand.lean").is_file())               # nothing was removed
        self.assertIn("-- a note made by hand", co.read("T/C.lean"))           # nor overwritten
        self.assertNotIn("def triple", co.read("T/X.lean"))                    # and the round was then carried out
        state = co.checkpoint("g1")
        self.assertEqual([r["status"] for r in state["rounds"]], ["rolled-back", "completed"])
        self.assertEqual(state["rounds"][0]["changed_elsewhere"], ["T/C.lean", "T/Hand.lean"])
        (co.root / "T" / "Hand.lean").unlink()
        co.write("T/C.lean", FILES["T/C.lean"])
        co.commit("label g1")

    def test_14_a_reused_result_ends_with_a_tool_a_file_elsewhere_or_the_foundation(self):
        co = self.co
        target = PREFIX + "T/P.lean"
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", True), doc)
        # a tool changed
        account = (co.tools / "account.py").read_text()
        (co.tools / "account.py").write_text(account + "\n# a changed tool\n")
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", False), doc)
        (co.tools / "account.py").write_text(account)
        code, doc = self.plan(target)
        self.assertEqual((code, "unchanged" in doc), (0, False), doc)           # (recorded with the changed tool)
        code, doc = self.plan(target)
        self.assertEqual((code, "unchanged" in doc), (0, True), doc)
        # a file outside the affected set gains a copy of one of its declarations, and is built
        co.write("T/P2.lean", "import F.Base\nnamespace P2\ndef IsOdd (n : Nat) : Prop := ∃ k, n = k + k + 1\nend P2\n")
        code, doc = self.plan(PREFIX + "T/P2.lean")
        self.assertNotEqual(code, 0, doc)
        code, doc = self.plan(target)
        self.assertNotIn("unchanged", doc)
        self.assertNotEqual((code, doc["verdict"]), (0, "clean"), doc)          # a fresh plan sees the copy
        (co.root / "T" / "P2.lean").unlink()
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        # another foundation build: nothing recorded on the first is reused, and a label of the first is refused
        toolchain = co.found / "lean-toolchain"
        toolchain.write_text("leanprover/lean4:another\n")
        try:
            code, doc = self.plan(target)
            self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", False), doc)
            self.assertEqual(doc["survey"]["steps"][0]["compiled"], 2)         # P and Q again, on this build
            before = co.tracked()
            code, doc = self.apply("--label", "g1", "--resume")
            self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
            self.assertIn("another foundation build", doc["reasons"][0])
            self.assertEqual(co.tracked(), before)
        finally:
            toolchain.write_text("leanprover/lean4:test\n")
        self.assertEqual(co.git("status", "--porcelain"), "")

    def test_15_a_file_the_finder_did_not_read_and_an_absent_control_are_never_clean(self):
        co = self.co
        target = PREFIX + "T/P.lean"
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        index = co.scratch() / "dump" / "INDEX.json"
        kept = index.read_text()
        dump = json.loads(kept)
        unit = next(row for row in dump["units"].values() if row.get("file") == PREFIX + "T/P.lean")
        unit.update(state="read failed", read_error="stack overflow (planted by the test)")
        del unit["dump"]
        index.write_text(json.dumps(dump))
        code, doc = self.plan(target, "--no-build")                           # P compiles; its declarations were not read
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 2})
        self.assertEqual([row["file"] for row in doc["survey"]["coverage"]["not_read_by_finder"]], ["T/P.lean"])
        self.assertIn("1 compiled file(s) the finder could not read", doc["reasons"][0])
        code, text = co.call("plan", target, "--no-build")
        self.assertIn("not read by the finder: T/P.lean (read failed): stack overflow", text)
        index.write_text(kept)
        code, doc = self.plan(target, "--no-build")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        # a negative control that is recorded and is not in the tree: said for any target, and never clean
        (co.tools / "negative_controls.json").write_text(json.dumps({
            "schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1",
            "controls": [{"file": "T/Gone.lean", "reason": "renamed away", "expected_error": EXPECTED_ERROR}]}))
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("recorded and not in the tree", doc["reasons"][0])
        code, text = co.call("plan", "--whole-tree", "--no-build")
        self.assertEqual(code, 13, text)
        self.assertIn("FAILED CHECK: negative control T/Gone.lean is recorded", text)
        (co.tools / "negative_controls.json").unlink()
        self.assertEqual(co.git("status", "--porcelain"), "")

    def test_16_a_git_that_cannot_answer_is_a_refusal_and_never_no_git(self):
        co = self.co
        head = co.repo / ".git" / "HEAD"
        kept = head.read_text()
        before = co.tracked()
        head.write_text("garbage\n")
        try:
            code, doc = self.apply(PREFIX + "T/P.lean", "--label", "h1", "--commission", "TEST-H")
        finally:
            head.write_text(kept)
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("git cannot say", doc["reasons"][0])
        self.assertEqual(co.tracked(), before)
        self.assertFalse((co.scratch() / "consolidate" / "apply" / "h1").exists())

    def test_18_without_git_and_without_the_whole_build_the_index_is_not_claimed(self):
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
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 17})

    def test_19_without_git_the_checkpoint_is_the_witness_and_only_what_a_refresh_made_is_copied(self):
        co = self.co
        resume = ("--label", "four", "--resume", "--source-revision", "0" * 40)
        code, doc = self.apply(*resume)
        self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", True), doc)
        # another destination is not answered by the result recorded for the first
        other = co.base / "elsewhere"
        code, doc = self.apply(*resume, "--out", other)
        self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", False), doc)
        self.assertTrue((other / "index" / "META.json").is_file())
        code, doc = self.apply(*resume)
        self.assertEqual((code, "unchanged" in doc), (0, False), doc)           # (the record names the other place now)
        self.assertEqual((doc["refresh"]["rewritten"], doc["refresh"]["index"].startswith(".work/")), (False, True), doc)
        # a list that cuts the index changed: the index is written again
        (co.tools / "population.workspaces.json").write_text(json.dumps({"files": [{"successor": "T/Z.lean"}]}))
        code, doc = self.apply(*resume)
        self.assertEqual((code, "unchanged" in doc, doc["refresh"]["rewritten"]), (0, False, True), doc)
        # account files an earlier run left in the shared scratch directory are not this tree's account
        scratch = co.scratch() / "account"
        for name in ("ACCOUNT.md", "account.json", "account.names.json"):
            (scratch / name).write_text('{"base": "STALE: left by another build"}\n')
        code, doc = self.apply(*resume, "--workspace", "w1")
        self.assertEqual((code, doc["verdict"], doc["refresh"]["rewritten"]), (0, "clean", True), doc)
        dest = co.repo / doc["refresh"]["account"]
        self.assertEqual(sorted(p.name for p in dest.iterdir()), ["RESIDUALS.md", "mapping.json", "residuals.json"])
        self.assertEqual(doc["refresh"]["account_files_made"], ["RESIDUALS.md", "mapping.json", "residuals.json"])
        self.assertTrue((scratch / "not-current" / "ACCOUNT.md").is_file())
        self.assertNotIn("STALE", (co.repo / doc["refresh"]["index"] / "META.json").read_text())
        # no git: a run of the label without --resume on a tree its checkpoint does not know is refused
        z = co.read("T/Z.lean")
        co.write("T/Z.lean", z.replace("+ 21", "+ 22"))
        before = co.tracked()
        code, doc = self.apply("--whole-tree", "--label", "four", "--commission", "TEST-4", "--source-revision", "0" * 40)
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("not as it left them", doc["reasons"][0])
        self.assertIn("T/Z.lean", " ".join(doc["lines"]))
        self.assertEqual(co.tracked(), before)
        code, doc = self.apply(*resume, "--workspace", "w1")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertIn("Since the checkpoint, 1 tree file(s) changed: T/Z.lean", " ".join(doc["lines"]))


if __name__ == "__main__":
    unittest.main(verbosity=1)
