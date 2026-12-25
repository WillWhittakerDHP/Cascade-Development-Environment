#!/usr/bin/env python3
"""The consolidation routine (consolidate.py) on a synthetic checkout.

    python3 CascadeMemory/consolidation/tests/consolidate_test.py

`PartsTest` needs no Lean: where results go for each kind of build, and what the routine says where there is no
tree or no Lean.  `RoutineTest` makes a whole small checkout in a temporary directory (the tools copied beside a
tree of nine files, a foundation of one module compiled on the spot, a git repository of its own) and runs the
routine there as a caller does, one process per call, in portable mode.  It needs only a `lean` on the PATH or a
Lab foundation, and is skipped elsewhere.  Its steps are numbered because they are one history: plan, apply,
repeat, a failing file, a negative control, a blocked family, an interrupted round, a failed check, a resume,
declared history, each check of a round failing in turn, an engine that outlives the routine,
another label, a hand edit before a resume, what ends a reused result, an unread file, an absent control, a git
that cannot answer, a checkout without git.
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
# The in-process tests load the tools with the fixtures' layout, the legacy one (a module named by its path under
# CascadeMemory/Successor), pinned here rather than read from settings.json.  The
# checkouts below copy the tools without settings.json and clear CASCADE_*, so they run in that layout as well.
os.environ["CASCADE_CONSOLIDATION_TREE"] = "CascadeMemory/Successor"
os.environ["CASCADE_CONSOLIDATION_EXCLUDE"] = ""
os.environ["CASCADE_CONSOLIDATION_COMPILED"] = ""
os.environ.pop("CASCADE_CONSOLIDATION_MODULE_ROOT", None)
import tree  # noqa: E402
tree.SETTINGS["module_root"] = ""          # legacy: the tree root names its own files, wherever a test points ROOT
tree.LAYOUTS.clear()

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
        record = migrate_real.RUNS / (sys.argv[sys.argv.index("--label") + 1] + ".json")
        if fault == "killed-after-the-edits":
            os.kill(os.getppid(), signal.SIGKILL)
        elif fault == "outlives-the-routine":
            os.kill(os.getppid(), signal.SIGKILL)
            time.sleep(14)
        elif fault == "garbles-the-record":
            record.write_text("{ not json")
        elif fault == "deletes-nothing":
            doc = json.loads(record.read_text())
            for f in doc["families"]:
                f["taken_back"] += [dict(d, why={"error": "planted by the test"}) for d in f["deleted"]]
                f["deleted"] = []
            record.write_text(json.dumps(doc))
        elif fault == "leaves-a-name":
            doc = json.loads(record.read_text())
            d = doc["families"][0]["deleted"][0]
            doc["result"]["deleted_names_still_declared"] = [{"file": d["file"], "name": d["name"]}]
            record.write_text(json.dumps(doc))
        elif fault.startswith("writes:"):                   # writes:REL:TEXT, after the engine's own build
            _, rel, text = fault.split(":", 2)
            (tree.ROOT / rel).write_text(text + "\\n")
        elif fault.startswith("forgets:"):                  # a declaration no merge names is gone after the round
            name = fault.split(":", 1)[1]
            for path in (tree.DATA / "dump").rglob("*.jsonl"):
                lines = path.read_text().splitlines()
                kept = [l for l in lines if json.loads(l).get("name") != name]
                if len(kept) != len(lines):          # a new file: the round's snapshot may share the old one
                    path.unlink()
                    path.write_text("".join(l + "\\n" for l in kept))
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


# A process that holds a run as the routine does: the lock, the marker, a stage; `tool` also starts a child that
# inherits the lock as a tool of the run would, and prints its pid.
HOLDER = '''import os, subprocess, sys, time
sys.path.insert(0, sys.argv[1])
import consolidate as c
action, label, tool = sys.argv[2], sys.argv[3] or None, sys.argv[4] == "tool"
if action == "apply":
    c.hold_apply()
c.hold_run(action, label, [action, "--whole-tree"])
c.RUN["prefix"] = "round 1: " if action == "apply" else ""
c.stage("the engine at work on the tree (migrate.py run)" if action == "apply" else c.STAGES["build"])
child = subprocess.Popen(["sleep", "30"], pass_fds=[f.fileno() for f in c.HELD]) if tool else None
print(child.pid if child else 0, flush=True)
time.sleep(60)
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

    def __init__(self, base, lean_dir=None, git=True, files=None):
        self.base = pathlib.Path(base).resolve()
        self.repo, self.found = self.base / "repo", self.base / "found"
        self.tools = self.repo / "CascadeMemory" / "consolidation"
        self.root = self.repo / "CascadeMemory" / "Successor"
        self.tools.mkdir(parents=True)
        for path in [*TOOLS.glob("*.py"), TOOLS / "Dump.lean"]:
            shutil.copyfile(path, self.tools / path.name)
        # Say where this synthetic tree is rather than leaning on tree.py's default, so the fixture does not break
        # when that default follows the real tree. Every other setting keeps its default, as before.
        (self.tools / "settings.json").write_text(json.dumps(
            {"tree_root": "CascadeMemory/Successor", "compiled": {"CascadeMemory/bridges": "CascadeMemory/bridges"}}) + "\n")
        finder = self.tools / "finder.py"                 # and which folder outside it is read with it
        text = finder.read_text(encoding="utf-8")
        line = next(row for row in text.splitlines() if row.startswith("MAINTAINED_DIRS = "))
        finder.write_text(text.replace(line, 'MAINTAINED_DIRS = ["CascadeMemory/bridges"]'), encoding="utf-8")
        (self.repo / ".gitignore").write_text(".work/\n__pycache__/\n")
        for rel, text in (files or FILES).items():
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

    def test_only_the_ordinary_build_writes_the_live_index(self):
        r = self.routine
        live = r.destination(self.identity("server-ordinary"))
        self.assertTrue(live["live"])
        self.assertEqual(live["index"], tree.INDEX)
        for kind in ("server-alternate", "portable"):
            dest = r.destination(self.identity(kind))
            self.assertFalse(dest["live"])
            self.assertIn(f"{kind}-0123456789abcdef", str(dest["index"]))
            self.assertTrue(dest["index"].is_relative_to(tree.DATA), dest)
            self.assertNotIn(dest["index"].resolve(), r.live_directories() | {tree.INDEX.resolve()})

    def test_a_candidate_writes_the_index_tree_gives_it_and_never_the_committed_one(self):
        r = self.routine
        with tempfile.TemporaryDirectory() as tmp:
            own = pathlib.Path(tmp).resolve() / "candidate" / "index"
            with unittest.mock.patch.object(tree, "INDEX", own):
                dest = r.destination(self.identity("server-candidate"))
                self.assertEqual((dest["live"], dest["index"]), (False, own))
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
            for rel, text in (("T/A.lean", "a0\n"), ("T/B.lean", "b0\n"), ("T/C.lean", "c0\n"), ("U/K.lean", "k0\n")):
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
                (root / "U" / "New.lean").write_text("brought in after the stop\n")
                present = sorted(p.relative_to(root).as_posix() for p in root.rglob("*.lean"))
                with unittest.mock.patch.object(tree, "files", lambda: present):
                    touched = r.restore_sources(rdir, hashes)
                    elsewhere = r.changed_elsewhere(rdir, hashes)
            self.assertEqual(touched, ["T/A.lean", "T/B.lean"])
            self.assertEqual(((root / "T" / "A.lean").read_text(), (root / "T" / "B.lean").read_text()), ("a0\n", "b0\n"))
            self.assertEqual((rdir / "overwritten" / "T" / "A.lean").read_text(), "a1: the engine's edit, then a hand edit\n")
            self.assertEqual((root / "T" / "C.lean").read_text(), "c1: a hand fix elsewhere\n")       # left as it is
            self.assertTrue((root / "T" / "Hand.lean").is_file())                                    # nothing is removed
            self.assertTrue((root / "U" / "New.lean").is_file())
            self.assertEqual(elsewhere, ["T/C.lean", "T/Hand.lean", "U/New.lean"])                    # and they are named

    def test_an_imported_file_outside_the_population_is_not_reported_as_changed_when_it_is_not(self):
        """The round's start records what the graph reads, `Inherited/` files included, which `tree.files`
        leaves out."""
        r = self.routine
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for rel in ("T/A.lean", "Inherited/K.lean", "Inherited/L.lean", "Inherited/M.lean"):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(rel)
            tree.write_json(root / "tree-before.json", {rel: tree.file_sha(root / rel) for rel in
                                                        ("T/A.lean", "Inherited/K.lean", "Inherited/L.lean", "Inherited/M.lean")})
            (root / "Inherited/L.lean").write_text("changed by hand")
            (root / "Inherited/M.lean").unlink()
            with unittest.mock.patch.object(tree, "ROOT", root), \
                 unittest.mock.patch.object(tree, "files", lambda: ["T/A.lean"]):
                self.assertEqual(r.changed_elsewhere(root, {}), ["Inherited/L.lean", "Inherited/M.lean"])

    def holder(self, co, action, label="", tool=""):
        script = co.base / "holder.py"
        script.write_text(HOLDER)
        p = subprocess.Popen([sys.executable, "-I", "-B", str(script), str(co.tools), action, label, tool],
                             cwd=co.repo, env=co.env, stdout=subprocess.PIPE, text=True)
        child = int(p.stdout.readline())
        self.addCleanup(p.stdout.close)
        return p, child

    def test_status_tells_a_running_job_from_a_finished_and_an_interrupted_one(self):
        with tempfile.TemporaryDirectory(prefix="consolidate-status-") as tmp:
            co = Checkout(tmp, lean_dir=None, git=False)
            work = co.scratch() / "consolidate"
            code, text = co.call("status")
            self.assertEqual(code, 0, text)
            self.assertIn("No plan or apply has been run in this workspace.", text)
            # a plan at work: said as running, with since when and the stage, and nothing else starts beside it
            p, _ = self.holder(co, "plan")
            try:
                code, text = co.call("status")
                self.assertEqual(code, 0, text)
                self.assertIn("RUNNING: plan has been running since ", text)
                self.assertIn("stage: building the affected files (tree.py build)", text)
                self.assertIn("No plan or apply has finished in this workspace yet.", text)
                self.assertNotIn("INTERRUPTED", text)
                code, doc = co.call("status", "--json")
                self.assertEqual(doc["running"]["action"], "plan")
                self.assertEqual(doc["running"]["args"], ["plan", "--whole-tree"])
                self.assertIsNone(doc["interrupted"])
                code, doc = co.call("plan", PREFIX + "T/A.lean", "--no-build", "--json")
                self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
                self.assertIn("a run is at work in this workspace: plan has been running since", doc["reasons"][0])
                self.assertFalse((work / "last.json").exists())           # a refusal is not this workspace's result
            finally:
                p.kill()
                p.wait()
            # killed: the marker is there and no process holds the lock, which is what an interruption leaves
            code, text = co.call("status")
            self.assertEqual(code, 0, text)
            self.assertIn("INTERRUPTED: the plan started ", text)
            self.assertIn("ended without a result, at stage: building the affected files", text)
            self.assertIn("Run the plan again.", text)
            self.assertNotIn("RUNNING", text)
            code, doc = co.call("status", "--json")
            self.assertEqual((doc["running"], doc["interrupted"]["action"]), (None, "plan"))
            # the next run takes the lock, and when it has ended there is a result and no marker
            code, doc = co.call("plan", PREFIX + "T/A.lean", "--no-build", "--json")
            self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
            self.assertFalse((work / "running.json").exists())
            code, text = co.call("status")
            self.assertNotIn("RUNNING", text)
            self.assertNotIn("INTERRUPTED", text)
            self.assertIn("Last result (plan, ", text)
            self.assertIn("VERDICT incomplete (exit 11)", text)
            # an apply in its first round, its routine killed while the engine it started is still at work: running
            (work / "apply" / "one").mkdir(parents=True)
            (work / "apply" / "one" / "state.json").write_text(json.dumps({
                "schema": "CASCADE-CONSOLIDATION-CHECKPOINT-1", "label": "one", "commission": "TEST-1", "status": "running",
                "started_at": "t0", "updated_at": "t1", "target": {"whole": True, "targets": []},
                "foundation": {"build_id": "b", "kind": "portable"}, "rounds": [], "deleted": [],
                "in_progress": {"n": 1, "label": "one-r1"}}))
            p, child = self.holder(co, "apply", "one", "tool")
            try:
                p.kill()
                p.wait()
                code, text = co.call("status")
                self.assertIn("RUNNING: apply --label one has been running since ", text)
                self.assertIn("stage: round 1: the engine at work on the tree (migrate.py run)", text)
                self.assertIn("round 1 is running now", text)
                self.assertNotIn("was interrupted", text)
                self.assertIn("Last finished result (plan, ", text)
                code, doc = co.call("status", "--json")
                self.assertEqual((doc["checkpoints"][0]["round_running"], doc["checkpoints"][0]["interrupted_round"]), (True, None))
                code, doc = co.call("apply", "--whole-tree", "--label", "one", "--commission", "TEST-1", "--resume", "--json")
                self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
                self.assertIn("an apply is at work", doc["reasons"][0])
            finally:
                os.kill(child, signal.SIGKILL)
            for _ in range(50):                                             # (the lock goes with its last holder)
                code, doc = co.call("status", "--json")
                if not doc["running"]:
                    break
                time.sleep(0.1)
            code, text = co.call("status")
            self.assertIn("INTERRUPTED: the apply --label one started ", text)
            self.assertIn("Continue with: consolidate.py apply --label one --resume", text)
            self.assertIn("round 1 was interrupted: apply --label one --resume rolls it back and continues", text)
            self.assertNotIn("RUNNING", text)
            # status asked for a build this place cannot be shown to be on: said in words, exit 3, nothing reported
            code, text = co.call("status", "--expect-build", "1.0.1+lean4.36.0-0123456789abcdef")
            self.assertEqual(code, 3, text)
            self.assertIn("status was asked for foundation build 1.0.1+lean4.36.0-0123456789abcdef", text)
            self.assertIn("Nothing under", text)
            self.assertNotIn("Checkpoint one", text)
            code, doc = co.call("status", "--expect-build", "1.0.1+lean4.36.0-0123456789abcdef", "--json")
            self.assertEqual((code, doc["expected_build"], "checkpoints" in doc), (3, "1.0.1+lean4.36.0-0123456789abcdef", False))

    def fake_tree(self, states):
        import types
        files = sorted(rel for rel in states if not rel.startswith("../"))
        return types.SimpleNamespace(files=files, g={rel: [] for rel in states})

    def maintained(self, tmp, states, units, declared=None, built=None):
        """`maintained_coverage` and `coverage` on a made-up repository: a tree of the files in `states`, maintained
        files with the given dump units, and what negative_controls.json declares."""
        import finder
        r = self.routine
        repo = pathlib.Path(tmp)
        texts = {"CascadeMemory/bridges/Br.lean": "import T.A\nimport CascadeMemory.Corpus.K\nexample : A.x = K.x := rfl\n",
                 "CascadeMemory/Corpus/K.lean": "def K.x := 1\n", "CascadeMemory/Inherited/Old.lean": "def Old.x := gone\n",
                 "CascadeMemory/Inherited/Dep.lean": "import CascadeMemory.Inherited.Old\n"}
        for rel, text in texts.items():
            (repo / rel).parent.mkdir(parents=True, exist_ok=True)
            (repo / rel).write_text(text)
        (repo / "data" / "dump").mkdir(parents=True, exist_ok=True)
        (repo / "data" / "dump" / "INDEX.json").write_text(json.dumps({"units": {
            "maintained:" + rel[:-5]: dict(row, file=rel, tier="maintained") for rel, row in units.items()}}))
        controls = repo / "negative_controls.json"
        controls.write_text(json.dumps({"schema": r.CONTROLS_SCHEMA, "controls": [], **(declared or {})}))
        T = self.fake_tree(states)
        with unittest.mock.patch.object(tree, "REPO", repo), unittest.mock.patch.object(r, "DATA", repo / "data"), \
                unittest.mock.patch.object(finder, "MAINTAINED_BUILD", repo / "data" / "maintained-build"), \
                unittest.mock.patch.object(r, "maintained_files", lambda: sorted(texts)), \
                unittest.mock.patch.object(r, "CONTROLS", controls), \
                unittest.mock.patch.object(r, "row_states", lambda T, identity: (states, {}, {}, True)):
            cov = r.coverage(T, set(T.g), None)[0]
            cov["maintained"] = r.maintained_coverage(T, states)
        cov["not_read_by_finder"] = []
        sv = {"coverage": cov, "results": {"build": "fresh", "dump": "fresh", "families": "fresh"}, "merges": [],
              "families": {"standing": [], "cannot_merge": 0}, "lookup": {"made": False, "asked": False, "why": "the whole tree"}}
        return cov, r.judge(sv)

    def test_a_maintained_file_outside_the_tree_is_counted_named_and_declared_like_a_tree_file(self):
        r = self.routine
        ok = {"state": "ok", "dump": "maintained/k/x.jsonl"}
        bad = {"state": "failed", "first_error": {"line": 3, "text": "Unknown identifier `A.x`"}}
        units = {"CascadeMemory/bridges/Br.lean": bad, "CascadeMemory/Corpus/K.lean": ok,
                 "CascadeMemory/Inherited/Old.lean": dict(bad, first_error={"line": 1, "text": "Unknown identifier `gone`"}),
                 "CascadeMemory/Inherited/Dep.lean": {"state": "blocked", "blocked_by": ["CascadeMemory/Inherited/Old.lean"]}}
        built = {"T/A.lean": "ok", "T/B.lean": "ok"}
        # nothing declared: the failing bridge and inherited copy, and the file blocked behind one, keep it from clean
        with tempfile.TemporaryDirectory() as tmp:
            cov, (verdict, reasons) = self.maintained(tmp, built, units)
        mt = cov["maintained"]
        self.assertEqual((mt["files"], mt["counts"]), (4, {"blocked": 1, "failed": 2, "ok": 1}))
        self.assertEqual([row["file"] for row in mt["failed"]], ["CascadeMemory/Inherited/Old.lean", "CascadeMemory/bridges/Br.lean"])
        self.assertEqual(verdict, "incomplete")
        self.assertIn("2 maintained file(s) outside the tree fail: CascadeMemory/Inherited/Old.lean, CascadeMemory/bridges/Br.lean",
                      " | ".join(reasons))
        self.assertIn("1 maintained file(s) outside the tree are blocked by a failing import: CascadeMemory/Inherited/Dep.lean",
                      " | ".join(reasons))
        text = "\n".join(r.maintained_lines(mt, True))
        self.assertIn("4 file(s): blocked 1, failed 2, ok 1", text)
        self.assertIn("maintained failed  CascadeMemory/bridges/Br.lean:3: Unknown identifier `A.x`", text)
        # the count `tree.py status` gives is said beside the tree's own
        self.assertEqual((cov["compared_with"]["tree_files"], cov["compared_with"]["files_tree_status_counts"]), (2, 2))
        # declared as history by their paths in the repository: excluded, named, said to be not compared; a path
        # outside the tree is a file the declaration may name, and one that is nowhere is still said
        history = {"history": [{"file": "CascadeMemory/bridges/Br.lean", "reason": "checked against the inherited names"},
                               {"file": "CascadeMemory/Inherited/Old.lean", "reason": "a snapshot"},
                               {"file": "CascadeMemory/bridges/Nowhere.lean", "reason": "a typing mistake"}]}
        with tempfile.TemporaryDirectory() as tmp:
            cov, (verdict, reasons) = self.maintained(tmp, built, units, history)
        mt = cov["maintained"]
        self.assertEqual(mt["counts"], {"excluded": 3, "ok": 1})
        self.assertEqual(mt["excluded_history"]["failed"], ["CascadeMemory/Inherited/Old.lean", "CascadeMemory/bridges/Br.lean"])
        self.assertEqual(mt["excluded_history"]["blocked_only_behind_them"], ["CascadeMemory/Inherited/Dep.lean"])
        self.assertEqual(cov["excluded_history"]["not_in_tree"], ["CascadeMemory/bridges/Nowhere.lean"])
        self.assertEqual(verdict, "clean")
        self.assertIn("3 file(s) excluded as declared history (not compared), 3 of them maintained files outside the tree",
                      " | ".join(reasons))
        self.assertIn("NOT COMPARED (3 file(s)", "\n".join(r.maintained_lines(mt, True)))
        self.assertEqual(r.all_excluded(cov)["failed"], mt["excluded_history"]["failed"])     # and a reused result names them
        # a bridge whose tree import is not built here could not be compiled: said, and not held against it
        with tempfile.TemporaryDirectory() as tmp:
            cov, (verdict, reasons) = self.maintained(tmp, {"T/A.lean": "missing", "T/B.lean": "ok"},
                                                       {**units, "CascadeMemory/Inherited/Old.lean": ok,
                                                        "CascadeMemory/Inherited/Dep.lean": ok})
        mt = cov["maintained"]
        self.assertEqual(mt["counts"], {"not judged here": 1, "ok": 3})
        self.assertEqual(mt["tree_imports_not_built_here"], [{"file": "CascadeMemory/bridges/Br.lean", "imports": [PREFIX + "T/A.lean"]}])
        self.assertIn("1 maintained file(s) not judged: they import tree files not built here", " | ".join(reasons))
        self.assertNotIn("maintained file(s) outside the tree fail", " | ".join(reasons))
        # behind a tree file that fails it is blocked; behind one that is declared history it is excluded with it
        with tempfile.TemporaryDirectory() as tmp:
            cov, (verdict, reasons) = self.maintained(tmp, {"T/A.lean": "failed", "T/B.lean": "ok"},
                                                       {"CascadeMemory/bridges/Br.lean": bad, "CascadeMemory/Corpus/K.lean": ok,
                                                        "CascadeMemory/Inherited/Old.lean": ok, "CascadeMemory/Inherited/Dep.lean": ok})
        self.assertEqual(cov["maintained"]["blocked"], [{"file": "CascadeMemory/bridges/Br.lean", "blocked_by": [PREFIX + "T/A.lean"]}])
        with tempfile.TemporaryDirectory() as tmp:
            cov, (verdict, reasons) = self.maintained(tmp, {"T/A.lean": "failed", "T/B.lean": "ok"},
                                                       {"CascadeMemory/bridges/Br.lean": bad, "CascadeMemory/Corpus/K.lean": ok,
                                                        "CascadeMemory/Inherited/Old.lean": ok, "CascadeMemory/Inherited/Dep.lean": ok},
                                                       {"history": [{"file": PREFIX + "T/A.lean", "reason": "a snapshot"}]})
        self.assertEqual(cov["maintained"]["excluded_history"]["blocked_only_behind_them"], ["CascadeMemory/bridges/Br.lean"])
        self.assertEqual(verdict, "clean")
        # the dump that compiles them is not current: they are not judged, and the report says so
        self.assertIn("NOT JUDGED", "\n".join(r.maintained_lines(None, True)))

    def test_merges_already_tried_on_this_same_tree_are_not_supported_and_the_plan_is_blocked(self):
        r = self.routine
        merge = lambda name: {"file": PREFIX + "T/A.lean", "delete": name, "survivor": "B." + name.split(".")[1],   # noqa: E731
                              "kind": "definition", "lines": [3, 3], "survivor_file": PREFIX + "T/B.lean", "callers_moved_in": []}
        cov = {"counts": {"ok": 3}, "failed": [], "blocked": [], "stale": [], "missing": [], "cycle": [],
               "negative_controls": {"compiled": [], "not_in_tree": [], "failed_otherwise": [], "failed_as_expected": [],
                                     "not_read": []},
               "excluded_history": {"failed": [], "blocked_only_behind_them": [], "now_compile": [], "not_in_tree": []},
               "compared_with": {"partial": False, "compiled_here": 3, "tree_files": 3, "not_built_here": 0}}
        with tempfile.TemporaryDirectory() as tmp:
            work = pathlib.Path(tmp)
            (work / "apply" / "two").mkdir(parents=True)
            (work / "apply" / "two" / "state.json").write_text(json.dumps({
                "schema": r.CHECKPOINT_SCHEMA, "label": "two", "rounds": [
                    {"n": 1, "status": "completed", "tried_on": "HERE", "tried": [dict(merge("A.kept"), why="x")]},
                    {"n": 2, "status": "no-deletion", "why": "the engine took back", "tried_on": "HERE",
                     "tried": [{"file": PREFIX + "T/A.lean", "delete": "A.quad", "survivor": "B.quad",
                                "why": "T/D.lean does not compile after the edit"}]},
                    {"n": 3, "status": "rolled-back", "retry": True, "tried_on": "HERE", "tried": [dict(merge("A.again"))]},
                    {"n": 4, "status": "rolled-back", "retry": False, "tried_on": "ELSEWHERE", "tried": [dict(merge("A.other"))]}]}))

            def plan(names, standing="HERE"):
                sv = {"coverage": cov, "results": {"build": "fresh", "dump": "fresh", "families": "fresh"},
                      "merges": [merge(n) for n in names], "families": {"standing": [], "cannot_merge": 0}, "lookup": None}
                with unittest.mock.patch.object(r, "WORK", work), unittest.mock.patch.object(r, "standing", lambda T, b: standing):
                    r.set_tried_aside(sv, r.tried_before(None, "build"))
                return sv, r.judge(sv)
            # only a round that kept nothing, on this same tree and tools, speaks: not a kept round, not one
            # that may be tried again, not one made on another state
            sv, (verdict, reasons) = plan(["A.quad", "A.kept", "A.again", "A.other"])
            self.assertEqual([m["delete"] for m in sv["tried"]], ["A.quad"])
            self.assertEqual(verdict, "actionable")
            self.assertIn("3 supported merge(s)", reasons[0])
            sv, (verdict, reasons) = plan(["A.quad"])
            self.assertEqual((verdict, sv["merges"]), ("blocked", []))
            self.assertIn("1 merge(s) the engine already tried on this same tree", reasons[0])
            self.assertIn("two round 2", reasons[0])
            self.assertIn("apply/two/state.json", reasons[0])
            self.assertIn("they need a hand merge", reasons[0])
            text = r.text_report({"survey": r.brief(dict(sv, seeds=[], core=[], affected=[], steps=[], notes=[], states={},
                                                          rows_ok=[], would_rewrite=[],
                                                          families={"standing": [], "cannot_merge": 0, "touching": 0, "by_standing": {},
                                                                    "leads_to_read": 0})),
                                  "verdict": verdict, "exit": 12, "reasons": reasons})
            self.assertIn("Supported merges: none that has not been tried.", text)
            self.assertIn("A.quad (CascadeMemory/Successor/T/A.lean:3) -> B.quad: tried in two round 2 and taken back: "
                          "T/D.lean does not compile after the edit", text)
            # the tree or a tool changed since: they count as supported again
            sv, (verdict, reasons) = plan(["A.quad"], standing="NOW")
            self.assertEqual((verdict, sv["tried"]), ("actionable", []))

    def test_a_plan_names_the_families_that_stand(self):
        """A family the engine left for a reason, one it has nothing to say of and a lead: only the first blocks, and
        the report and the verdict line give each by where it stands and what relates it."""
        r = self.routine
        member = lambda n: {"name": f"A.m{n}", "file": PREFIX + "T/A.lean", "tier": "research"}  # noqa: E731
        fams = [{"id": f"E-{n:016x}", "class": "equivalence_proof", "digest": f"d{n}", "member_count": 2,
                 "members": [member(n), member(n + 10)], **({"rank": "lead"} if n == 3 else {})} for n in (1, 2, 3)]
        with tempfile.TemporaryDirectory() as tmp:
            data = pathlib.Path(tmp)
            (data / "families").mkdir()
            (data / "families" / "families.json").write_text(json.dumps({"families": fams}))
            with unittest.mock.patch.object(r, "DATA", data):
                got = r.family_rows(set(), True, {}, [{"digest": "d2", "why": "another universe"}])
        self.assertEqual([f["where"] for f in got], ["stands", "blocked", "lead"])
        self.assertEqual({f["standing"] for f in got}, {"not consolidated"})
        self.assertEqual([f["why"] for f in got], [None, "another universe", None])
        cov = {"counts": {"ok": 1}, "failed": [], "blocked": [], "stale": [], "missing": [], "cycle": [],
               "negative_controls": {"compiled": [], "not_in_tree": [], "failed_otherwise": [], "failed_as_expected": [], "not_read": []},
               "excluded_history": {"failed": [], "blocked_only_behind_them": [], "now_compile": [], "not_in_tree": []},
               "compared_with": {"partial": False, "compiled_here": 1, "tree_files": 1, "not_built_here": 0}}
        for f, verdict in ((got[0], "clean"), (got[1], "blocked")):
            families = r.families_of([f])
            sv = {"coverage": cov, "results": {"build": "fresh"}, "merges": [], "lookup": None, "families": families}
            said, reasons = r.judge(sv)
            self.assertEqual(said, verdict)
            self.assertIn(f"1 family(ies) not consolidated: {f['id']} (equivalence_proof)", reasons)
            text = r.text_report({"survey": r.brief(dict(sv, seeds=[], core=[], affected=[], steps=[], notes=[], would_rewrite=[])),
                                  "verdict": said, "exit": 0, "reasons": reasons})
            self.assertIn(f"not consolidated: {f['id']} equivalence_proof A.m", text)
            self.assertNotRegex(text + json.dumps(families), "settled|justified|examined")

    def test_the_report_is_short_enough_for_its_beginning_to_arrive_and_ends_with_the_verdict(self):
        r = self.routine
        long = "COMMISSIONS/B3-A01/repair/probes/r6_split_condition_INVERTED_%03d.lean"      # as long as the tree's longest
        cov = {"counts": {"ok": 746, "failed": 20, "blocked": 41, "excluded": 38, "missing": 60},
               "failed": [{"file": long % i, "line": 12, "error": "type mismatch " * 40} for i in range(20)],
               "blocked": [{"file": long % i, "blocked_by": [long % (i + 1), long % (i + 2)]} for i in range(41)],
               "stale": [], "missing": [long % i for i in range(60)], "cycle": [],
               "negative_controls": {"failed_as_expected": [long % i for i in range(4)], "compiled": [], "failed_otherwise": [],
                                     "not_read": [], "not_in_tree": []},
               "excluded_history": {"failed": [long % 1], "blocked_only_behind_them": [long % i for i in range(37)],
                                    "now_compile": [], "not_in_tree": []},
               "not_read_by_finder": [{"file": long % i, "unit": "read failed", "error": "stack overflow " * 30} for i in range(9)],
               "compared_with": {"tree_files": 807, "compiled_here": 746, "not_built_here": 0, "partial": False,
                                 "maintained_files_they_import": 5, "files_tree_status_counts": 812},
               "maintained": {"files": 20, "counts": {"failed": 1, "ok": 19},
                              "failed": [{"file": "CascadeMemory/bridges/B007Bridge.lean", "line": 21, "error": "Function expected " * 20}],
                              "blocked": [], "no_result": [], "tree_imports_not_built_here": [],
                              "excluded_history": {"failed": [], "blocked_only_behind_them": [], "now_compile": []},
                              "negative_controls": {"failed_as_expected": [], "compiled": [], "failed_otherwise": []}}}
        family = {"id": "M-e95b74f69c4e6fa7", "class": "definitional_copy_loose", "standing": "not consolidated",
                  "why": "the two names are in one file and the kept one comes later " * 6, "member_count": 9,
                  "members": [{"name": "Corpus.Withdrawal.Generated%d" % i, "file": long % i} for i in range(6)]}
        doc = {"action": "plan", "target": {"whole": True, "resolved": []}, "exit": 11, "verdict": "incomplete",
               "foundation": {"build_id": "1.0.1+lean4.36.0-1657eb89fad5eb75", "kind": "server-ordinary"},
               "reasons": ["60 file(s) have no result", "20 file(s) fail", "124 family(ies) the engine cannot merge"],
               "survey": {"affected_set": {"files_asked_for_and_their_dependents": 812, "with_what_they_import": 812, "files": []},
                          "steps": [{"stage": "build", "modules": 812, "compiled": 0, "reused": 751},
                                    {"stage": "dump", "units": 1112, "read_now": 0}, {"stage": "families", "reused": True}],
                          "coverage": cov, "lookup": {"made": False, "asked": False, "why": "the whole tree is built and compared"},
                          "results": {"build": "fresh", "dump": "fresh", "families": "fresh"}, "notes": [],
                          "families": {"touching": 310, "by_standing": {"not consolidated": 203, "foundation": 107},
                                       "leads_to_read": 40, "cannot_merge": 124, "standing": [dict(family)] * 124},
                          "merges": [], "would_rewrite": []}}
        text = r.text_report(doc)
        self.assertLess(len(text), 3000, text)
        self.assertTrue(text.split("\n")[-1].startswith("VERDICT incomplete (exit 11): "), text)
        self.assertTrue(text.startswith("Target: the whole tree\nFoundation build: 1.0.1+lean4.36.0-1657eb89fad5eb75"), text)
        for line in text.split("\n"):
            self.assertLessEqual(line.count(".lean"), 5, line)             # no list of names is written out whole
        self.assertIn("+36 more (--json)", text)                            # the 37 files behind the history, one shown
        self.assertIn("[+18 more (--json)]", text)                          # the 20 failing files, two shown
        # an apply over the whole tree that kept rounds and refreshed the index: its closing lines fit as well
        done = json.loads(json.dumps(doc))
        done["survey"]["coverage"].update(counts={"ok": 775, "excluded": 38}, failed=[], blocked=[], missing=[], not_read_by_finder=[])
        state = {"rounds": [{"status": "completed", "changed_files": [long % i for i in range(23)], "removed_files": []}]}
        done.update(action="apply", label="whole", lines=[
            "Rounds kept in this run: 5, 61 declaration(s) deleted in all (status --label whole --json lists every round); the last:",
            "Round 5 (whole-r5): 14 declaration(s) deleted, 23 file(s) rewritten, 0 removed; verified",
            "Index: refreshed in CascadeMemory/consolidation/index (the live index); index.py check passes; "
            "revision named 749fe2640b1c (noted in the index as: this commit with edits not yet committed).",
            "The edits of label whole are in the working tree, uncommitted and unpublished: review them, then commit them.",
            *r.rewritten_lines(state)])
        text = r.text_report(done)
        self.assertLess(len(text), 3000, text)
        self.assertIn("rewrote (23, under CascadeMemory/Successor/): " + long % 0 + ", " + long % 1 + " +21 more (--json)", text)
        self.assertIn("Their prose and headers were NOT edited and should be read", text)
        self.assertTrue(text.split("\n")[-1].startswith("VERDICT incomplete (exit 11): "), text)
        # with merges, tried merges and a lookup as well, it is still a report and not a listing
        merge = {"file": long % 1, "delete": "A.quad", "survivor": "B.quad", "kind": "definition", "lines": [3, 3],
                 "survivor_file": long % 2, "callers_moved_in": [long % 3]}
        doc["survey"].update(merges=[merge] * 74, would_rewrite=[long % i for i in range(90)],
                             tried=[dict(merge, tried={"label": "two", "round": 2, "checkpoint": ".work/x/state.json",
                                                       "why": "does not compile " * 30})] * 41,
                             lookup={"made": True, "asked": True, "declarations_read": 300, "added": [long % i for i in range(30)],
                                     "files": {long % i: {"exact": 3, "loose": 1, "of": ["A.quad", "A.IsEven"]} for i in range(30)},
                                     "target_files": [long % 0], "target_files_not_compiling": [],
                                     "restating_a_consolidated_declaration": 0,
                                     "index": {"at": "CascadeMemory/consolidation/index", "revision": "2a2724944b3f", "tree_is_as_indexed": False}})
        cov["compared_with"].update(partial=True, not_built_here=61)
        text = r.text_report(doc)
        self.assertLess(len(text), 5500, text)
        self.assertEqual(text.count("-> B.quad"), 3 + 2)                   # three supported merges, two tried ones
        # the note beside the index's revision is quoted for what it is
        import types
        revision, note = r.revision_for(types.SimpleNamespace(source_revision="a" * 40), None)
        self.assertEqual(r.note_words(note), "named by whoever ran the routine as the workspace's base")
        revision, note = r.revision_for(types.SimpleNamespace(source_revision=None),
                                        {"revision": "b" * 40, "tree_dirty": True, "dirty": ["M x"]})
        self.assertEqual(r.note_words(note), "this commit with edits not yet committed")
        self.assertEqual(r.revision_for(types.SimpleNamespace(source_revision=None),
                                        {"revision": "b" * 40, "tree_dirty": False, "dirty": []}), ("b" * 40, None))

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
        # nothing has written an index yet, so copies in the six files not built here were not looked for: said
        self.assertEqual((doc["survey"]["lookup"]["asked"], doc["survey"]["lookup"]["made"]), (True, False))
        self.assertIn("copies in the 6 tree file(s) not built here were not looked for", " ".join(doc["reasons"]))
        self.assertEqual(co.tracked(), before)
        self.assertEqual(co.git("status", "--porcelain"), "")
        self.assertFalse((co.scratch() / "migrate" / "runs").exists())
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
        self.assertEqual(doc["survey"]["families"]["cannot_merge"], 1)   # and one family it cannot merge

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
        record = json.loads((co.scratch() / "migrate" / "runs" / "one-r1.json").read_text())
        self.assertEqual(record["result"]["declarations_changed"], 0)
        state = co.checkpoint("one")
        self.assertEqual((state["commission"], state["participant"], state["status"], len(state["deleted"])),
                         ("TEST-1", "tester", "clean", 3))
        self.assertIsNone(state["in_progress"])
        prior = co.scratch() / "consolidate" / "apply" / "one" / "rounds" / "r1" / "pre"
        self.assertEqual((prior / "T" / "A.lean").read_text(), FILES["T/A.lean"])     # what an undo needs is kept
        # it commits nothing, and the build is not the ordinary one, so the live index is not written
        self.assertEqual(co.git("rev-parse", "HEAD"), head)
        self.assertFalse(self.live_index.exists())
        index = co.repo / doc["refresh"]["index"]
        self.assertTrue(index.is_relative_to(co.scratch() / "candidates"), index)
        self.assertIn(doc["foundation"]["build_id"], str(index))
        meta = json.loads((index / "META.json").read_text())
        self.assertEqual(meta["source"]["foundation"], doc["foundation"]["build_id"])
        self.assertEqual(meta["source"]["revision"], head.strip())
        self.assertIn("not yet committed", meta["source"]["revision_note"])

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
        # family the engine cannot merge
        code, doc = self.plan("--whole-tree", "--no-build")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual(doc["survey"]["coverage"]["stale"], ["T/A.lean", "T/B.lean", "T/D.lean"])
        self.assertEqual(doc["survey"]["coverage"]["missing"], ["T/C.lean"])
        code, doc = self.plan("--whole-tree")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)      # G's copy is still to merge
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 9})
        self.assertEqual(doc["survey"]["families"]["cannot_merge"], 1)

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

    def test_07_a_family_the_engine_cannot_merge_is_blocked_until_the_tree_holds_it_once(self):
        co = self.co
        code, doc = self.plan(PREFIX + "T/Q.lean")
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 2})
        self.assertEqual(doc["survey"]["merges"], [])
        left = doc["survey"]["families"]["standing"]
        self.assertEqual(len(left), 1, left)
        self.assertEqual(sorted(m["name"] for m in left[0]["members"]), ["P.seven_odd", "Q.again"])
        self.assertTrue(left[0]["why"])
        self.assertEqual(doc["survey"]["families"]["by_standing"], {"not consolidated": 1})
        self.assertIn("1 family(ies) not consolidated: " + left[0]["id"], " ".join(doc["reasons"]))
        co.write("T/Q.lean", FILES["T/Q.lean"].replace("P.IsOdd 7 := P.seven_odd", "P.IsOdd 9 := ⟨4, rfl⟩"))
        code, doc = self.plan(PREFIX + "T/Q.lean")
        self.assertEqual((code, doc["verdict"], doc["survey"]["families"]["standing"]), (0, "clean", []), doc)
        co.commit("Q states another number")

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
            self.assertEqual(sorted(p.name for p in (co.scratch() / "migrate" / "runs").glob("two-*")), [])
            state = co.checkpoint("two")
            self.assertEqual([(r["n"], r["status"]) for r in state["rounds"]], [(1, "rolled-back"), (2, "rolled-back")])
            self.assertEqual((state["status"], state["in_progress"], state["deleted"]), ("stopped", None, []))
            kept = co.scratch() / "consolidate" / "apply" / "two" / "rounds" / "r2" / "run.two-r2.not-applied.json"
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
        self.assertEqual(state["rounds"][-1]["label"], "two-r3")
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
            for name in ("T/Old.lean", "T/OnOld.lean"):                       # by name, the first of each list
                self.assertIn(name, text)
            self.assertIn("2 blocked only behind them: T/OnOld.lean +1 more (--json)", text)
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

    def faulty(self, fault, *args, action="apply"):
        """One apply (or plan) with the real engine and one planted fault."""
        co = self.co
        shutil.copyfile(co.tools / "migrate.py", co.tools / "migrate_real.py")
        real = (co.tools / "migrate.py").read_text()
        try:
            (co.tools / "migrate.py").write_text(FAULTY_ENGINE)
            (co.tools / "fault").write_text(fault)
            return (self.apply(*args) if action == "apply" else self.plan(*args) if action == "plan"
                    else co.call("plan", *args, "-j", "2"))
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
            self.assertEqual(sorted(q.name for q in (co.scratch() / "migrate" / "runs").glob(label + "-*")), [], fault)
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
        doc = stopped("garbles-the-record", "f7", 13, "stopped", "an error the routine did not expect (JSONDecodeError")
        self.assertIn("Traceback", (co.scratch() / "consolidate" / "logs" / "error-f7.log").read_text())
        self.assertTrue((self.round_dir("f7", 1) / "run.f7-r1.not-applied.json").is_file())
        # step 3: a declaration disappears that no merge accounts for, while every survivor compiles unchanged
        doc = stopped("forgets:UX.thirty", "f0", 13, "stopped", "disappeared that no merge of the round accounts for")
        self.assertIn("UX.thirty", " ".join(doc["lines"]))   # nothing uses it: every other digest is unchanged
        # the engine keeps none of its merges: no progress, and the same plan is not tried twice
        stopped("deletes-nothing", "f8", 13, "stopped", "no progress: round 1 had this same plan")   # its withdrawals carry no basis
        self.assertEqual(co.checkpoint("f8")["rounds"][-1]["status"], "no-deletion")
        code, doc = self.faulty("deletes-nothing", "--label", "f8", "--resume")     # (the same tools: the same engine)
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("no progress: round 1 had this same plan", doc["reasons"][0])
        self.assertEqual(len(co.checkpoint("f8")["rounds"]), 1)
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")
        # and a plan reads the checkpoints: what was tried on this same tree and taken back is not called supported
        code, doc = self.faulty("deletes-nothing", target, action="plan")
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        self.assertEqual(doc["survey"]["merges"], [])
        self.assertEqual([(m["delete"], m["survivor"], m["tried"]["label"], m["tried"]["round"]) for m in doc["survey"]["tried"]],
                         [("X.triple", "E.triple", "f8", 1)])
        self.assertIn("planted by the test", doc["survey"]["tried"][0]["tried"]["why"])     # the engine's own reason
        self.assertIn("1 merge(s) the engine already tried on this same tree", doc["reasons"][0])
        self.assertIn("apply/f8/state.json", doc["reasons"][0])
        code, text = self.faulty("deletes-nothing", target, action="text")
        self.assertEqual(code, 12, text)
        self.assertIn("Supported merges: none that has not been tried", text)
        self.assertIn("tried in f8 round 1 and taken back: planted by the test", text)
        # once something it rested on has changed (here the engine is the real one again), they count as supported
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"], [m["delete"] for m in doc["survey"]["merges"]]), (10, "actionable", ["X.triple"]), doc)
        self.assertEqual(doc["survey"].get("tried"), [])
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
        co.git("checkout", "--", ".")
        self.assertEqual(co.git("status", "--porcelain", "--", str(co.root)), "")

    def test_13_a_surviving_engine_another_label_and_a_hand_edit_before_the_resume(self):
        co = self.co
        target = PREFIX + "T/X.lean"
        code, text = self.faulty("outlives-the-routine", target, "--label", "g1", "--commission", "TEST-G")
        self.assertEqual(code, -signal.SIGKILL, text)
        # the engine is still at work: `status` says the run is running, with its stage, and which round
        last = (co.scratch() / "consolidate" / "last.json").read_text()
        code, text = co.call("status")
        self.assertEqual(code, 0, text)
        self.assertIn("RUNNING: apply --label g1 has been running since ", text)
        self.assertIn("stage: round 1: the engine at work on the tree (migrate.py run)", text)
        self.assertIn("round 1 is running now", text)
        self.assertIn("Last finished result", text)
        code, doc = co.call("status", "--json")
        self.assertEqual((code, doc["running"]["action"], doc["running"]["label"], doc["interrupted"]), (0, "apply", "g1", None), doc)
        self.assertEqual([c["round_in_progress"] for c in doc["checkpoints"] if c["round_running"]], [1], doc)
        # nothing is rolled back under it, and no second run starts beside it: refused, and the last result is kept
        code, doc = self.apply("--label", "g1", "--resume")
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("an apply is at work", doc["reasons"][0])
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("a run is at work in this workspace: apply --label g1 has been running since", doc["reasons"][0])
        self.assertEqual((co.scratch() / "consolidate" / "last.json").read_text(), last)
        self.assertNotIn("def triple", co.read("T/X.lean"))                    # the unverified edits are still there
        time.sleep(15)
        # the engine has ended and nothing of the run is alive: interrupted, with the stage it had reached
        code, text = co.call("status")
        self.assertEqual(code, 0, text)
        self.assertIn("INTERRUPTED: the apply --label g1 started ", text)
        self.assertIn("ended without a result, at stage: round 1: ", text)
        self.assertIn("round 1 was interrupted: apply --label g1 --resume rolls it back and continues", text)
        self.assertNotIn("RUNNING", text)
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
        tool = (co.tools / "index.py").read_text()
        (co.tools / "index.py").write_text(tool + "\n# a changed tool\n")
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", False), doc)
        (co.tools / "index.py").write_text(tool)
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
            # P and Q again, on this build; no index was written for it, so the rest of the tree was not asked about
            self.assertEqual((code, doc["verdict"], "unchanged" in doc), (11, "incomplete", False), doc)
            self.assertEqual(doc["survey"]["steps"][0]["compiled"], 2)
            self.assertIn("were not looked for: there is no stored index for this build", doc["reasons"][0])
            code, doc = self.plan(target, "--no-widen")                        # the narrower comparison, asked for and said
            self.assertEqual((code, doc["verdict"], "unchanged" in doc), (0, "clean", False), doc)
            self.assertIn("copies in the others were not looked for (--no-widen)", doc["reasons"][0])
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

    def test_15a_controls_and_history_set_apart_outside_the_tree_are_judged_and_excluded(self):
        """Relocated controls (`CascadeMemory/Controls/`) are compiled on their own, against the tree's build, and
        must fail as recorded; relocated history (`CascadeMemory/History/`) is excluded, not missing.  A set-apart
        control that compiles stops the plan; one that cannot be judged is never clean."""
        co = self.co
        target = PREFIX + "T/P.lean"
        control = co.repo / "CascadeMemory" / "Controls" / "X_INVERTED.lean"
        control.parent.mkdir(parents=True)
        inverted = "import T.P\nexample : P.IsOdd 7 := P.seven_odd\n" + FAILING
        control.write_text(inverted)
        old = co.repo / "CascadeMemory" / "History" / "Old.lean"
        old.parent.mkdir(parents=True)
        old.write_text("import Gone.Module\ntheorem old : True := trivial\n")
        (co.tools / "negative_controls.json").write_text(json.dumps({
            "schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1",
            "controls": [{"file": "CascadeMemory/Controls/X_INVERTED.lean", "reason": "inverted on purpose",
                          "expected_error": EXPECTED_ERROR}],
            "history": [{"file": "CascadeMemory/History/Old.lean", "reason": "a snapshot kept as it came"}]}))
        co.commit("a control and a history file set apart")
        code, doc = self.plan(target)
        self.assertIsInstance(doc, dict, doc)
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        cov = doc["survey"]["coverage"]
        nc, ex = cov["negative_controls"], cov["excluded_history"]
        self.assertEqual((nc["failed_as_expected"], nc["set_aside"], nc["not_in_tree"]),
                         (["CascadeMemory/Controls/X_INVERTED.lean"], ["CascadeMemory/Controls/X_INVERTED.lean"], []))
        self.assertEqual((ex["set_aside"], ex["not_in_tree"]), (["CascadeMemory/History/Old.lean"], []))
        code, text = co.call("plan", target, "-j", "2")
        self.assertIn("kept apart outside the tree, NOT COMPILED OR COMPARED (1): CascadeMemory/History/Old.lean", text)
        code, doc = self.plan(target, "--no-build")                            # the kept result is reused
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        # its text changed and nothing compiles it: not judged, and never clean
        control.write_text(inverted.replace("by decide", "by  decide"))
        code, doc = self.plan(target, "--no-build")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual([r["file"] for r in doc["survey"]["coverage"]["negative_controls"]["not_read"]],
                         ["CascadeMemory/Controls/X_INVERTED.lean"])
        self.assertIn("1 negative control(s) could not be judged here", " ".join(doc["reasons"]))
        # a set-apart control that compiles is a failed check
        control.write_text(inverted.replace("(1 : Nat) = 2", "(1 : Nat) = 1"))
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertEqual(doc["survey"]["coverage"]["negative_controls"]["compiled"], ["CascadeMemory/Controls/X_INVERTED.lean"])
        # and one that is nowhere is still recorded and not in the tree
        control.unlink()
        code, doc = self.plan(target)
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("recorded and not in the tree", doc["reasons"][0])
        shutil.rmtree(control.parent)
        shutil.rmtree(old.parent)
        (co.tools / "negative_controls.json").unlink()
        co.commit("the set-apart files removed again")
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

    def test_17_copies_in_files_not_built_and_a_file_outside_the_tree_that_a_merge_breaks(self):
        co = self.co
        W, V = PREFIX + "T/W.lean", PREFIX + "T/V.lean"
        code, doc = self.apply("--whole-tree", "--label", "w0", "--commission", "TEST-W")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)           # the index of this build is written
        index = co.repo / doc["refresh"]["index"]
        build = doc["foundation"]["build_id"]
        # status for a named build: this one, and another
        code, text = co.call("status", "--expect-build", build)
        self.assertEqual(code, 0, text)
        self.assertIn(f"Foundation build: {build} (portable), as asked for.", text)
        code, text = co.call("status", "--expect-build", "portable-" + "0" * 64)
        self.assertEqual(code, 3, text)
        self.assertIn("cannot be shown to be on it", text)
        self.assertIn(f"workspace supplies {build}", text)
        self.assertNotIn("Checkpoint", text)                                  # another build's results are not shown
        code, doc = co.call("status", "--json", "--expect-build", "portable-" + "0" * 64)
        self.assertEqual((code, "checkpoints" in doc, "mismatch" in doc), (3, False, True), doc)
        # W repeats a definition of E, which it does not import; only W is built here
        co.write("T/W.lean", "import F.Base\nnamespace W\ndef triple (n : Nat) : Nat := n + F.double n\n"
                             "def seven (n : Nat) : Nat := triple n + 7\nend W\n")
        co.commit("a copy of a declaration in a file it does not import")
        shutil.rmtree(co.scratch() / "build")
        code, doc = self.plan(W, "--no-widen")                                # the earlier behaviour, asked for
        self.assertEqual((code, doc["verdict"], doc["survey"]["merges"]), (0, "clean", []), doc)
        self.assertEqual(doc["survey"]["coverage"]["compared_with"]["compiled_here"], 1)
        self.assertIn("compared with 1 of ", doc["reasons"][0])
        self.assertIn("copies in the others were not looked for (--no-widen)", doc["reasons"][0])
        # without the index the question cannot be put: said, and never clean
        index.rename(index.with_name("index.aside"))
        try:
            code, doc = self.plan(W)
            self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
            self.assertEqual((doc["survey"]["lookup"]["asked"], doc["survey"]["lookup"]["made"]), (True, False))
            self.assertIn("were not looked for: there is no stored index for this build", doc["reasons"][0])
            code, text = co.call("plan", W, "-j", "2")
            self.assertEqual(code, 11, text)
            self.assertIn("the lookup in the stored index was NOT MADE", text)
        finally:
            index.with_name("index.aside").rename(index)
        # with it, the plan asks the index itself, and takes in the file that holds the copy
        code, doc = self.plan(W)
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        lookup = doc["survey"]["lookup"]
        self.assertEqual((lookup["made"], lookup["files"]["T/E.lean"]), (True, {"exact": 1, "loose": 0, "of": ["W.triple"]}))
        self.assertEqual(lookup["added"], ["T/E.lean"])
        self.assertFalse(lookup["index"]["tree_is_as_indexed"])               # W was written after the index
        self.assertLessEqual({"T/E.lean", "T/W.lean", *lookup["added"]}, set(doc["survey"]["affected_set"]["files"]))
        self.assertEqual([(m["delete"], m["survivor"]) for m in doc["survey"]["merges"]], [("W.triple", "E.triple")])
        self.assertTrue(doc["survey"]["coverage"]["compared_with"]["partial"])
        code, text = co.call("plan", W, "-j", "2")
        self.assertEqual(code, 10, text)
        self.assertIn(f"Added {len(lookup['added'])} file(s) that the stored index says hold copies of the target's declarations", text)
        self.assertIn(PREFIX + "T/E.lean: 1 with the same digest, 0 loose; of W.triple", text)
        self.assertIn("the tree has changed since that index was made", text)
        # apply takes the same file in; ending on part of the tree, it says what it did not refresh and what to read
        code, doc = self.apply(W, "--label", "w1", "--commission", "TEST-W")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertNotIn("def triple", co.read("T/W.lean"))
        lines = " ".join(doc["lines"])
        self.assertIn("The stored index was NOT refreshed by this run.", lines)
        self.assertIn("before the 1 deletion(s) this label has kept, so `existing.py name` still shows those names as live", lines)
        self.assertIn("apply --label w1 --commission TEST-W --resume --whole-tree", lines)
        self.assertIn("Files the kept rounds of this label rewrote (1, under CascadeMemory/Successor/): T/W.lean", lines)
        self.assertIn("Their prose and headers were NOT edited and should be read", lines)
        self.assertEqual((doc["index_refreshed"], doc["rewritten_files"]), (False, [W]))
        co.commit("label w1")
        # a file outside the tree (a bridge) uses a name that a supported merge deletes
        co.write("T/V.lean", "import T.E\nnamespace V\ndef triple (n : Nat) : Nat := n + F.double n\n"
                             "def eight (n : Nat) : Nat := triple n + 8\nend V\n")
        bridge = co.repo / "CascadeMemory" / "bridges" / "Br.lean"
        bridge.parent.mkdir(parents=True)
        bridge.write_text("import T.V\nnamespace Br\ntheorem eight_eq (n : Nat) : V.eight n = V.triple n + 8 := rfl\nend Br\n")
        co.commit("a bridge outside the tree")
        code, doc = self.plan(V)
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        mt = doc["survey"]["coverage"]["maintained"]
        self.assertEqual((mt["files"], mt["counts"], mt["failed"]), (1, {"ok": 1}, []))
        code, doc = self.apply(V, "--label", "w2", "--commission", "TEST-W")
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("1 maintained file(s) outside the tree that compiled and were read before it are not now: "
                      "CascadeMemory/bridges/Br.lean", doc["reasons"][0])
        self.assertIn("def triple", co.read("T/V.lean"))                      # rolled back
        self.assertEqual(co.git("status", "--porcelain"), "")
        # the plan after that stop reads the checkpoint: the merge was tried on this very tree and taken back
        code, doc = self.plan(V)
        self.assertEqual((code, doc["verdict"], doc["survey"]["merges"]), (12, "blocked", []), doc)
        self.assertEqual([(m["delete"], m["tried"]["label"], m["tried"]["round"]) for m in doc["survey"]["tried"]],
                         [("V.triple", "w2", 1)])
        self.assertIn("its round was rolled back", doc["survey"]["tried"][0]["tried"]["why"])
        self.assertIn("apply/w2/state.json", doc["reasons"][0])
        # undeclared and failing, such a file is counted and named, and the verdict is not clean
        bridge.write_text(bridge.read_text().replace("+ 8 := rfl", "+ 9 := rfl"))
        code, doc = self.plan(PREFIX + "T/P.lean")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)
        self.assertEqual([row["file"] for row in doc["survey"]["coverage"]["maintained"]["failed"]], ["CascadeMemory/bridges/Br.lean"])
        self.assertIn("1 maintained file(s) outside the tree fail: CascadeMemory/bridges/Br.lean", " ".join(doc["reasons"]))
        code, text = co.call("plan", PREFIX + "T/P.lean", "-j", "2")
        self.assertEqual(code, 11, text)
        self.assertIn("maintained failed  CascadeMemory/bridges/Br.lean:", text)
        co.git("checkout", "--", ".")
        # declared as history by its path in the repository, it no longer holds the round, and is named as excluded
        (co.tools / "negative_controls.json").write_text(json.dumps({
            "schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1", "controls": [],
            "history": [{"file": "CascadeMemory/bridges/Br.lean", "reason": "a bridge to names that were merged, kept as it came"}]}))
        co.commit("the bridge is declared history")
        code, doc = self.plan(V)                                              # (a declaration changed: supported again)
        self.assertEqual((code, doc["verdict"], doc["survey"].get("tried")), (10, "actionable", []), doc)
        self.assertIn("1 declared history file(s) now compile: remove the exclusion", doc["reasons"])
        code, doc = self.apply("--label", "w2", "--resume")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # merged; the index is not refreshed
        self.assertNotIn("def triple", co.read("T/V.lean"))
        mt = doc["survey"]["coverage"]["maintained"]
        self.assertEqual((mt["counts"], mt["excluded_history"]["failed"]), ({"excluded": 1}, ["CascadeMemory/bridges/Br.lean"]))
        self.assertIn("1 file(s) excluded as declared history (not compared), 1 of them maintained files outside the tree",
                      doc["reasons"])
        code, text = co.call("status", "--label", "w2")
        self.assertEqual(code, 0, text)
        self.assertIn("NOT COMPARED", text)
        self.assertIn("CascadeMemory/bridges/Br.lean", text)
        self.assertIn("VERDICT incomplete (exit 11)", text.strip().splitlines()[-1])   # the last result ends the status
        self.assertLess(text.index("Checkpoint w2 "), text.index("Last result (apply"))
        shutil.rmtree(bridge.parent)
        (co.tools / "negative_controls.json").unlink()
        co.commit("label w2; the bridge goes")

    def test_18_without_git_and_without_the_whole_build_the_index_is_not_claimed(self):
        co = self.co
        shutil.rmtree(co.repo / ".git")
        co.write("T/M.lean", "import T.E\nnamespace M\ndef triple (n : Nat) : Nat := n + F.double n\n"
                             "def twelve (n : Nat) : Nat := triple n + 12\nend M\n")
        co.write("T/Z.lean", "import F.Base\nnamespace Z\ndef apart (n : Nat) : Nat := F.double n + 21\nend Z\n")
        code, doc = self.apply(PREFIX + "T/M.lean", "--label", "four", "--commission", "TEST-4")
        self.assertEqual((code, doc["verdict"]), (11, "incomplete"), doc)     # merged and verified; the index is stale
        self.assertNotIn("def triple", co.read("T/M.lean"))
        self.assertIn("was not refreshed", " ".join(doc["reasons"]))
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
        self.assertEqual(doc["survey"]["coverage"]["counts"], {"ok": 16})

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
        (co.tools / "withheld.json").write_text(json.dumps(["T/Z.lean"]))
        code, doc = self.apply(*resume)
        self.assertEqual((code, "unchanged" in doc, doc["refresh"]["rewritten"]), (0, False, True), doc)
        code, doc = self.apply(*resume, "--workspace", "w1")
        self.assertEqual((code, doc["verdict"], doc["refresh"]["rewritten"]), (0, "clean", True), doc)
        self.assertTrue((co.repo / doc["refresh"]["index"] / "META.json").is_file())
        # no git: a run of the label without --resume on a tree its checkpoint does not know is refused
        z = co.read("T/Z.lean")
        co.write("T/Z.lean", z.replace("+ 21", "+ 22"))
        before = co.tracked()
        code, doc = self.apply("--whole-tree", "--label", "four", "--commission", "TEST-4", "--source-revision", "0" * 40)
        self.assertEqual((code, doc["verdict"]), (14, "refused"), doc)
        self.assertIn("not as it left it", doc["reasons"][0])
        self.assertIn("T/Z.lean", " ".join(doc["lines"]))
        self.assertEqual(co.tracked(), before)
        code, doc = self.apply(*resume, "--workspace", "w1")
        self.assertEqual((code, doc["verdict"]), (0, "clean"), doc)
        self.assertIn("Since the checkpoint, 1 tree file(s) changed: T/Z.lean", " ".join(doc["lines"]))



# The shape of a failing render in two small namespaces.  P is
# the survivor; Q copies it (with an authored `Slot.inst`, `Slot.conn`, `Slot.body`, an authored `Slot.elim` and the
# generated components of two inductives), adds a theorem unique to it over the merged type, a proof that works only
# because Q's `foo` is `@[simp]` (its hypothesis named like a merged declaration), and a use of `Maximal` that a root
# declaration of the same name makes ambiguous once Q's own is gone.
SLOT_FILES = {"T/R.lean": 'def Maximal (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → n ≥ m\n', "T/P.lean": "import T.R\n\nnamespace P\ninductive Body where\n  | b0\n  | b1\n  deriving DecidableEq\n\n/-- A stage's link. -/\ninductive Slot where\n  | absent\n  | opened (b : Body)\n  | closed (b : Body)\n\n/-- Is a link installed? -/\ndef Slot.inst : Slot → Bool\n  | Slot.absent => false\n  | _ => true\n\n/-- Does it connect now? -/\ndef Slot.conn : Slot → Bool\n  | Slot.opened _ => true\n  | _ => false\n\n/-- Which body is installed. -/\ndef Slot.body : Slot → Option Body\n  | Slot.absent => none\n  | Slot.opened b => some b\n  | Slot.closed b => some b\n\n/-- Cases on a slot, written by hand. -/\ndef Slot.elim {α : Sort _} (a : α) (o c : Body → α) : Slot → α\n  | Slot.absent => a\n  | Slot.opened b => o b\n  | Slot.closed b => c b\n\ndef World : Type := Fin 3 → Slot\ndef descA (w : World) (s : Fin 3) : Bool × Bool := ((w s).inst, (w s).conn)\ndef descB (w : World) (s : Fin 3) : Bool := (w s).conn\ndef NoClosed (w : World) : Prop := ∀ s, (w s).inst = (w s).conn\ndef allClosed : World := fun _ => Slot.closed Body.b0\ndef allAbsent : World := fun _ => Slot.absent\n\ndef Maximal (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → m ≤ n\n\ndef foo (n : Nat) : Nat := n + 0\n\n/-- (A) is recovered from (B) on the worlds with no closed stage. -/\ntheorem A_of_B_noClosed {w w' : World} (hw : NoClosed w) (hw' : NoClosed w') (h : descB w = descB w') :\n    descA w = descA w' := by\n  funext s\n  have hs := congrFun h s\n  simp only [descA, descB] at *\n  rw [hw s, hw' s, hs]\n\n/-- Without it, closed and absent collapse under (B) and (A) separates them. -/\ntheorem closed_absent_separated : descB allClosed = descB allAbsent ∧ descA allClosed ≠ descA allAbsent :=\n  ⟨rfl, fun h => absurd (congrFun h 0) (by decide)⟩\nend P\n", "T/Q.lean": "import T.P\n\nnamespace Q\ninductive Body where\n  | b0\n  | b1\n  deriving DecidableEq\n\n/-- A stage's link. -/\ninductive Slot where\n  | absent\n  | opened (b : Body)\n  | closed (b : Body)\n\n/-- Is a link installed? -/\ndef Slot.inst : Slot → Bool\n  | Slot.absent => false\n  | _ => true\n\n/-- Does it connect now? -/\ndef Slot.conn : Slot → Bool\n  | Slot.opened _ => true\n  | _ => false\n\n/-- Which body is installed. -/\ndef Slot.body : Slot → Option Body\n  | Slot.absent => none\n  | Slot.opened b => some b\n  | Slot.closed b => some b\n\n/-- Cases on a slot, written by hand. -/\ndef Slot.elim {α : Sort _} (a : α) (o c : Body → α) : Slot → α\n  | Slot.absent => a\n  | Slot.opened b => o b\n  | Slot.closed b => c b\n\ndef World : Type := Fin 3 → Slot\ndef descA (w : World) (s : Fin 3) : Bool × Bool := ((w s).inst, (w s).conn)\ndef descB (w : World) (s : Fin 3) : Bool := (w s).conn\ndef NoClosed (w : World) : Prop := ∀ s, (w s).inst = (w s).conn\ndef allClosed : World := fun _ => Slot.closed Body.b0\ndef allAbsent : World := fun _ => Slot.absent\n\ndef Maximal (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → m ≤ n\n\n@[simp] def foo (n : Nat) : Nat := n + 0\n\n/-- (A) is recovered from (B) on the worlds with no closed stage. -/\ntheorem A_of_B_noClosed {w w' : World} (hw : NoClosed w) (hw' : NoClosed w') (h : descB w = descB w') :\n    descA w = descA w' := by\n  funext s\n  have hs := congrFun h s\n  simp only [descA, descB] at *\n  rw [hw s, hw' s, hs]\n\n/-- Without it, closed and absent collapse under (B) and (A) separates them. -/\ntheorem closed_absent_separated : descB allClosed = descB allAbsent ∧ descA allClosed ≠ descA allAbsent :=\n  ⟨rfl, fun h => absurd (congrFun h 0) (by decide)⟩\n\n/-- Unique to this file, stated over the type that is merged. -/\ntheorem unique_over_slot (s : Slot) (h : s.conn = true) : s.inst = true := by\n  cases s <;> simp_all [Slot.inst, Slot.conn]\n\n/-- Works only because this file's `foo` is `@[simp]`; its hypothesis is named like a merged declaration. -/\ntheorem uses_simp (descB : Nat) : foo descB = descB := by simp\n\ntheorem max_use : Maximal (fun n => n ≤ 3) 3 := ⟨Nat.le_refl 3, fun _ h => h⟩\nend Q\n"}
INJECT = {"CASCADE_CONSOLIDATION_INJECT_IGNORE_ATTRS": "1"}


class SlotTest(unittest.TestCase):
    """The fixture above, one sequence in numbered steps."""
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        lean_dir = find_lean()
        if not lean_dir:
            raise unittest.SkipTest("no Lean here: the routine's own run is tested where the tools run")
        if not shutil.which("git"):
            raise unittest.SkipTest("no git here: the synthetic checkout is a git repository")
        cls.tmp = tempfile.mkdtemp(prefix="consolidate-slot-test-")
        cls.co = Checkout(cls.tmp, lean_dir, files=SLOT_FILES)

    @classmethod
    def tearDownClass(cls):
        if os.environ.get("CONSOLIDATE_TEST_KEEP"):
            print(f"kept: {cls.tmp}", file=sys.stderr)
        else:
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def call(self, *args, inject=False):
        env = dict(self.co.env, **INJECT) if inject else None
        return self.co.call(*args, "-j", "2", "--json", env=env)

    def dump_rows(self, rel):
        out = {}
        for path in (self.co.scratch() / "dump").rglob("*.jsonl"):
            if path.as_posix().endswith(rel.replace(".lean", ".jsonl")):
                for line in path.read_text().splitlines():
                    row = json.loads(line)
                    out[row["name"]] = row
        return out

    def test_1_ownership_and_a_normal_plan(self):
        """A/B: ownership from Lean's records and ranges, never from a suffix; D: an attribute mismatch is refused
        in normal operation."""
        code, doc = self.call("plan", PREFIX + "T/Q.lean")
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        rows = self.dump_rows("T/Q.lean")
        for name in ("Q.Slot.inst", "Q.Slot.conn", "Q.Slot.body", "Q.Slot.elim"):
            self.assertEqual(rows[name]["own"]["kind"], "authored", rows[name])
            self.assertTrue(rows[name]["range"])
        for name in ("Q.Slot.rec", "Q.Slot.opened", "Q.Body.noConfusion"):
            self.assertEqual(rows[name]["own"]["kind"], "generated", rows[name])
        merges = {m["delete"]: m["survivor"] for m in doc["survey"]["merges"]}
        for name in ("Slot", "Slot.inst", "Slot.conn", "Slot.body", "Slot.elim", "Body", "World", "descA", "descB",
                     "NoClosed", "Maximal", "A_of_B_noClosed", "closed_absent_separated"):
            self.assertEqual(merges.get("Q." + name), "P." + name, name)
        self.assertNotIn("Q.foo", merges)                           # Q's foo is @[simp], P's is not
        self.assertNotIn("Q.unique_over_slot", merges)
        why = doc["survey"]["engine"]["left_to_judgment"]
        self.assertEqual(why.get("the members differ in attributes consumers' proofs use (simp)"), 1, why)

    def test_2_an_injected_bad_plan_fails_beside_safe_work(self):
        """D/E: with the attribute check turned off the foo merge breaks `uses_simp`.  Only that merge is withdrawn
        (suspected, for the declaration that failed; `descB`, a hypothesis name in the goal display, is not), the
        trial and every message are kept, the other merges in the same file stay, and the result is `blocked`."""
        co = self.co
        code, doc = self.call("apply", "--label", "slot", "--commission", "CE-38", "--participant", "routine",
                              PREFIX + "T/Q.lean", inject=True)
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        state = co.checkpoint("slot")
        done = [r for r in state["rounds"] if r["status"] == "completed"]
        self.assertEqual(len(done), 1, state["rounds"])
        withdrawn = {w["name"]: w for r in state["rounds"] for w in r.get("withdrawn", [])}
        self.assertEqual(sorted(withdrawn), ["Q.foo"], withdrawn)
        w = withdrawn["Q.foo"]["why"]
        self.assertEqual((w["kind"], w["declaration"]), ("suspected", "Q.uses_simp"), w)
        self.assertTrue(withdrawn["Q.foo"]["basis"]["digest"])
        trial = co.scratch() / w["trial"]
        self.assertIn("theorem uses_simp", trial.read_text())
        diags = json.loads(trial.with_name(trial.name + ".diagnostics.json").read_text())
        self.assertTrue(diags["complete"])
        self.assertTrue(any(m["severity"] == "error" for m in diags["messages"]))
        deleted = {d["name"] for d in done[0]["deleted"]}
        self.assertGreaterEqual(len(deleted), 8)                    # unrelated deletions in the failing file stay
        self.assertIn("Q.descB", deleted)
        self.assertIn("Q.Slot.inst", deleted)                       # merged with its own family, never stranded
        text = co.read("T/Q.lean")
        self.assertNotIn("def Slot.inst", text)
        self.assertIn("theorem unique_over_slot", text)             # C: a unique theorem over the merged type
        self.assertIn("P.Maximal", text)                            # the ambiguous alias was written in full
        self.assertIn("@[simp] def foo", text)

    def test_3_an_unchanged_repeat_does_no_work_and_a_relevant_change_reopens(self):
        """E: the same apply again makes no attempt and no edit and is still `blocked` with the withdrawal counted;
        an unrelated edit in the failing file leaves it set aside; a changed proof of the failing declaration
        reopens it."""
        co = self.co
        co.commit("the kept round of label slot")
        before = co.tracked()
        code, doc = self.call("apply", "--label", "slot", "--commission", "CE-38", "--participant", "routine",
                              PREFIX + "T/Q.lean", inject=True)
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        self.assertEqual(co.tracked(), before)
        said = " ".join(doc["lines"])                               # the kept round was committed: git says so
        self.assertNotIn("uncommitted", said, doc["lines"])
        self.assertIn("are committed", said, doc["lines"])
        self.assertEqual(len(co.checkpoint("slot")["rounds"]), 1)
        code, doc = self.call("plan", PREFIX + "T/Q.lean", inject=True)
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        self.assertEqual([m["delete"] for m in doc["survey"]["tried"]], ["Q.foo"])
        co.write("T/Q.lean", co.read("T/Q.lean").replace("end Q", "theorem unrelated : 1 + 1 = 2 := rfl\nend Q"))
        code, doc = self.call("plan", PREFIX + "T/Q.lean", inject=True)
        self.assertEqual((code, doc["verdict"]), (12, "blocked"), doc)
        co.write("T/Q.lean", co.read("T/Q.lean").replace("foo descB = descB := by simp", "foo descB = descB := rfl"))
        code, doc = self.call("plan", PREFIX + "T/Q.lean", inject=True)
        self.assertEqual((code, doc["verdict"]), (10, "actionable"), doc)
        self.assertEqual([m["delete"] for m in doc["survey"]["merges"]], ["Q.foo"])


# Merge verification under σ.  P holds the survivors.  V repeats P's `Slot` with its own authored
# `Slot.inst`; X repeats `twice` cleanly; W repeats it inside `namespace S.Sub`, where S0's `S.twice` (the same
# structure, another constant) is reachable by the bare name once W's own copy is gone.
SIGMA_FILES = {'T/P.lean': 'namespace P\ninductive Slot where\n  | absent\n  | opened (n : Nat)\n  | closed (n : Nat)\n\ndef Slot.conn : Slot → Bool\n  | Slot.opened _ => true\n  | _ => false\n\ndef Slot.body : Slot → Option Nat\n  | Slot.absent => none\n  | Slot.opened b => some b\n  | Slot.closed b => some b\n\ndef Slot.inst : Slot → Bool\n  | Slot.absent => false\n  | _ => true\n\ndef twice (n : Nat) : Nat := (n + n) * (1 + 0 * (n * n + n + 1))\ntheorem add_shape : ∀ n m : Nat, n + m + 0 = m + n * 1 := by\n  intro n m; rw [Nat.add_zero, Nat.mul_one, Nat.add_comm]\nend P\n', 'T/S0.lean': 'namespace S\ndef twice (n : Nat) : Nat := (n + n) * (1 + 0 * (n * n + n + 1))\nend S\n', 'T/V.lean': "import T.P\n\nnamespace V\ninductive Slot where\n  | absent\n  | opened (n : Nat)\n  | closed (n : Nat)\n\ndef Slot.conn : Slot → Bool\n  | Slot.opened _ => true\n  | _ => false\n\ndef Slot.body : Slot → Option Nat\n  | Slot.absent => none\n  | Slot.opened b => some b\n  | Slot.closed b => some b\n\n/-- Authored under `Slot`, and not P's: `closed` alone counts. -/\ndef Slot.inst : Slot → Bool\n  | Slot.closed _ => true\n  | _ => false\n\ntheorem inst_closed : (Slot.closed 0).inst = true := rfl\nend V\n", 'T/X.lean': 'import T.P\n\nnamespace X\ndef twice (n : Nat) : Nat := (n + n) * (1 + 0 * (n * n + n + 1))\ntheorem x_use : twice 3 = 6 := rfl\n/-- The same statement, another argument. -/\ntheorem add_shape : ∀ n m : Nat, n + m + 0 = m + n * 1 := by\n  intro n m; omega\nend X\n', 'T/W.lean': 'import T.P\nimport T.S0\n\nnamespace S.Sub\ndef twice (n : Nat) : Nat := (n + n) * (1 + 0 * (n * n + n + 1))\ntheorem use_twice : twice 2 = 4 := rfl\nend S.Sub\n'}


class SigmaTest(unittest.TestCase):
    """C: a round's merges are certified under σ by the comparison engine; a stranded authored declaration, a
    same-structure substitution and a shadowing alias are refused.  Step 3: a proof-dependency lead is listed."""
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        lean_dir = find_lean()
        if not lean_dir:
            raise unittest.SkipTest("no Lean here: the routine's own run is tested where the tools run")
        if not shutil.which("git"):
            raise unittest.SkipTest("no git here: the synthetic checkout is a git repository")
        cls.tmp = tempfile.mkdtemp(prefix="consolidate-sigma-test-")
        cls.co = Checkout(cls.tmp, lean_dir, files=SIGMA_FILES)

    @classmethod
    def tearDownClass(cls):
        if os.environ.get("CONSOLIDATE_TEST_KEEP"):
            print(f"kept: {cls.tmp}", file=sys.stderr)
        else:
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def call(self, *args):
        return self.co.call(*args, "-j", "2", "--json")

    def test_1_a_stranded_authored_declaration_is_refused(self):
        """V.Slot.inst is authored and differs from P's: merging V.Slot into P.Slot would leave it behind, with
        `.inst` on a P.Slot reaching P's.  The plan refuses the Slot merge and names the stranded declaration."""
        code, doc = self.call("plan", PREFIX + "T/V.lean")
        merges = {m["delete"] for m in doc["survey"]["merges"]}
        self.assertNotIn("V.Slot", merges, doc)
        self.assertNotIn("V.Slot.inst", merges)
        notes = json.dumps(doc["survey"]["engine"]["left_to_judgment"])
        self.assertIn("an authored declaration under its name is not merged", notes, notes)

    def test_2_a_same_structure_substitution_is_refused(self):
        """X's round is certified under σ (X.twice -> P.twice).  The same dumps with a run's record naming S.twice, a
        constant of the same structure, as the survivor are refused: x_use reached P.twice, not σ's S.twice."""
        import migrate
        co = self.co
        code, doc = self.call("plan", PREFIX + "T/X.lean")
        self.assertEqual({m["delete"]: m["survivor"] for m in doc["survey"]["merges"]},
                         {"X.twice": "P.twice", "X.add_shape": "P.add_shape"}, doc)
        # step 3: equal statements, proofs on different constants: a lead, listed and not a blocker
        leads = {m["delete"]: m for m in doc["survey"]["proof_leads"]}
        self.assertEqual(sorted(leads), ["X.add_shape"], doc["survey"]["proof_leads"])
        self.assertGreaterEqual(leads["X.add_shape"]["distance"], 0.5)
        self.assertIn("P.add_shape", [m["survivor"] for m in doc["survey"]["merges"]])
        before = pathlib.Path(self.tmp) / "dump-before-x"
        shutil.copytree(co.scratch() / "dump", before)
        code, doc = self.call("apply", "--label", "x", "--commission", "CE-38", "--participant", "routine",
                              PREFIX + "T/X.lean")
        # the round is kept; the verdict is `incomplete` only because this scoped build leaves the index as it was
        self.assertEqual([r["status"] for r in co.checkpoint("x")["rounds"]], ["completed"], doc)
        co.commit("the kept round of label x")
        run = json.loads((co.scratch() / "migrate" / "runs" / "x-r1.json").read_text())
        cert = json.loads((co.scratch() / "consolidate" / "apply" / "x" / "rounds" / "r1" / "certificate.json").read_text())
        self.assertTrue(cert["certified"], cert)
        self.assertEqual(cert["fewer_axioms"], ["X.add_shape"])     # its survivor's proof needs fewer: recorded
        self.assertEqual(migrate.certify(before, co.scratch() / "dump", run)["certified"], True)
        tampered = json.loads(json.dumps(run))
        for f in tampered["families"]:
            if f["survivor"]["name"] == "P.twice":
                f["survivor"] = {"name": "S.twice", "file": PREFIX + "T/S0.lean", "tier": "research"}
        cert = migrate.certify(before, co.scratch() / "dump", tampered)
        self.assertFalse(cert["certified"], cert)
        self.assertIn("X.x_use", json.dumps(cert["problems"]), cert)

    def test_3_a_shadowing_alias_is_refused(self):
        """W's round deletes S.Sub.twice for P.twice and opens P (twice); inside S.Sub the bare `twice` then
        reaches S.twice, the same structure, so the build passes.  Under σ use_twice should reach P.twice: the
        round is stopped and rolled back."""
        co = self.co
        before = co.read("T/W.lean")
        code, doc = self.call("apply", "--label", "w", "--commission", "CE-38", "--participant", "routine",
                              PREFIX + "T/W.lean")
        self.assertEqual((code, doc["verdict"]), (13, "stopped"), doc)
        self.assertIn("does not certify the round's merges", " ".join(doc["reasons"]), doc)
        cert = json.loads((co.scratch() / "consolidate" / "apply" / "w" / "rounds" / "r1" / "certificate.json").read_text())
        self.assertFalse(cert["certified"])
        self.assertIn("S.Sub.use_twice", json.dumps(cert["problems"]), cert)
        self.assertEqual(co.read("T/W.lean"), before)

# Preserve the original use through a chain of changes.  `A_noPersp` was renamed and
# generalized into `A persp`; `A False` recovers the old use, `A True` imposes the withdrawn condition.
# The comparison engine's checked recovery (compare.recover, M2) is the witness.
NOPERSP_OLD = """
namespace H
/-- The account without a perspective condition. -/
theorem A_noPersp (n : Nat) : n ≤ n + n := Nat.le_add_left n n
end H
"""
NOPERSP_NEW = """
namespace H
/-- Generalized: `persp` is the perspective condition, under which the account needs `0 < n`; `A False` is the old
account, `A True` imposes the condition that was withdrawn. -/
theorem A (persp : Prop) (n : Nat) (_h : persp → 0 < n) : n ≤ n + n := Nat.le_add_left n n
end H
"""


class WithdrawnConditionTest(unittest.TestCase):
    """Step 3's acceptance: follow `A_noPersp` to `A False` through the rename; `A True` is rejected for that use."""

    @classmethod
    def setUpClass(cls):
        if not find_lean():
            raise unittest.SkipTest("no Lean here")
        import compare
        import finder
        cls.C = compare
        cls.tmp = tempfile.TemporaryDirectory(prefix="nopersp-test-")
        root = pathlib.Path(cls.tmp.name)
        try:
            env, paths, foundation, project = finder.lean_setup()
            exe, key = finder.build_tool(env, foundation)
        except SystemExit as exc:
            raise unittest.SkipTest(f"no foundation for the dump tool here: {exc}")
        cls.facts = {}
        for side, text in (("a", NOPERSP_OLD), ("b", NOPERSP_NEW)):
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            (src / "H").mkdir(parents=True)
            (src / "H" / "Acc.lean").write_text(text.lstrip("\n"), encoding="utf-8")
            (out / "H").mkdir(parents=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(out / "H" / "Acc.olean"), str(src / "H" / "Acc.lean")],
                               env=e, capture_output=True, text=True)
            assert p.returncode == 0, p.stdout + p.stderr
            units = [{"id": "research:H/Acc", "tier": "research", "modpath": "H/Acc", "module": "H.Acc",
                      "olean": str(out / "H" / "Acc.olean"), "file": "H/Acc.lean", "state": "ok"}]
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=root / side / "dump", jobs=1, say=lambda m: None)
            cls.facts[side] = compare.load_facts(root / side / "dump")
            if side == "b":
                cls.env = e

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def request(self, adapter):
        return {"old": {"name": "H.A_noPersp", "statement": "∀ (n : Nat), n ≤ n + n"}, "new": "H.A", "adapter": adapter}

    def test_A_False_recovers_the_old_use_through_the_rename(self):
        """`persp := False` makes the premise `False → 0 < n` vacuous: `fun h => False.elim h` uses no hypothesis of
        the adapter's context, so it proves the premise outright and is recorded as `discharged_outright`."""
        C = self.C
        out = C.recover([self.request("fun n => H.A False n (fun h => False.elim h)")],
                        self.facts["a"], self.facts["b"], imports=["H.Acc"], env=self.env)
        self.assertEqual(out["execution"]["status"], "completed", out["execution"])
        self.assertEqual(out["rejected"], [], out["rejected"])
        self.assertIn("discharged_outright", out["witnesses"][0]["transformation"])
        self.assertEqual(out["witnesses"][0]["discharged_outright"][0]["premise"], "False → 0 < n")
        mapping = {"kind": "restate", "mapping": {"declarations": {"H.A_noPersp": "H.A"}}}
        res = C.compare(self.facts["a"], self.facts["b"], dict(mapping, witnesses=out["witnesses"]),
                        {"allow_missing_facts": ["externals"]})
        rec = {r["name"]: r for r in res["records"]}
        self.assertEqual(rec["H.A_noPersp"]["class"], "M2", rec["H.A_noPersp"])

    def test_A_True_is_rejected_for_the_old_use_and_the_rename_alone_carries_nothing(self):
        C = self.C
        # `A True` imposes the condition that was withdrawn: no adapter recovers the old use from it
        bad = C.recover([self.request("fun n => H.A True n (fun _ => by omega)"),
                         self.request("fun n => H.A True n (fun _ => sorry)")],
                        self.facts["a"], self.facts["b"], imports=["H.Acc"], env=self.env)
        self.assertEqual(bad["execution"]["status"], "completed", bad["execution"])
        self.assertEqual(bad["witnesses"], [])
        self.assertEqual(len(bad["rejected"]), 2, bad["rejected"])
        self.assertTrue(any("sorry" in " ".join(r["why"]) for r in bad["rejected"]), bad["rejected"])
        # without a witness the rename alone does not carry the old use
        mapping = {"kind": "restate", "mapping": {"declarations": {"H.A_noPersp": "H.A"}}}
        res = C.compare(self.facts["a"], self.facts["b"], mapping, {"allow_missing_facts": ["externals"]})
        rec = {r["name"]: r for r in res["records"]}
        self.assertNotIn(rec["H.A_noPersp"].get("class"), ("M0", "M1", "M2"), rec["H.A_noPersp"])

if __name__ == "__main__":
    unittest.main(verbosity=1)
