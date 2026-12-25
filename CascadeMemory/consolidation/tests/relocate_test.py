#!/usr/bin/env python3
"""Rename and relocation on fixture trees: tiny core-Lean files in a temporary repository are built
with tree.py (with Lean's reference data), dumped with the real dump tool, relocated with relocate.py and certified
by the comparison engine.  The Lean-backed tests skip cleanly where there is no Lean; the final-name and plan checks
need none.

    python3 CascadeMemory/consolidation/tests/relocate_test.py [-k NAME]
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import tree  # noqa: E402
import relocate  # noqa: E402

JOBS = int(os.environ.get("RELOCATE_TEST_JOBS", "2"))      # Lean processes at a time
LEAN = bool(shutil.which("lean")) and os.environ.get("CASCADE_CONSOLIDATION_PORTABLE") == "1" \
    and bool(os.environ.get("CASCADE_FOUNDATION"))

BASE = """namespace Alg
structure Slot where
  val : Nat
  deriving Repr
def Slot.conn (s : Slot) : Nat := s.val + 1
theorem Slot.conn_pos (s : Slot) : 0 < s.conn := Nat.succ_pos _
/-- Doubles; see `Alg.triple`. -/
def double (n : Nat) : Nat := n + n
def twice (n : Nat) : Nat := n + n
def triple (n : Nat) : Nat := n + n + n
private def helper (n : Nat) : Nat := double n
private def helper2 (n : Nat) : Nat := double n
def usesHelper (n : Nat) : Nat := helper n
theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega
instance : Inhabited Slot := ⟨⟨0⟩⟩
def byCases : Nat → Nat
  | 0 => 1
  | n+1 => double n
def unused : Nat := 5
inductive Mode where
  | stop | ask
def Mode.flip : Mode → Mode
  | .stop => .ask
  | .ask => .stop
theorem Mode.flip_flip (m : Mode) : m.flip.flip = m := by
  cases m with
  | stop => rfl
  | ask => rfl
theorem double_zero : @double 0 = 0 := rfl
end Alg
namespace Other
def g (n : Nat) : Nat := n
end Other
"""

USE = """import Alg.Base
import CascadeMemory.Corpus.Core
open Alg
def useDouble (n : Nat) : Nat := double n + Alg.triple n + Core.base
theorem useSlot (s : Alg.Slot) : s.conn = s.val + 1 := rfl
def useDefault : Nat := (default : Alg.Slot).val + (Slot.mk 3).val
example : double 1 = 2 := by simp only [double, triple]
namespace Alg
def quad (n : Nat) : Nat := double (double n)
end Alg
"""

SHADOW = """import Alg.Base
namespace Z
def h (n : Nat) : Nat := n * 3
end Z
open Alg Z
def viaOpen (n : Nat) : Nat := double n + h n
"""

CORE = """namespace Core
def base : Nat := 7
end Core
"""

LEGACY = {"CascadeMemory/Successor/Alg/Base.lean": BASE, "CascadeMemory/Successor/Alg/Use.lean": USE,
          "CascadeMemory/Successor/Alg/Shadow.lean": SHADOW, "CascadeMemory/Corpus/Core.lean": CORE,
          "notes/README.md": "The tripling is `Alg.triple` (see Alg/Base.lean).\n"}


class Fixture:
    """A temporary repository with a tree, its build, its dump and relocation's store."""

    def __init__(self, files, tree_root="CascadeMemory/Successor", module_root=None, exclude=(), compiled=None):
        self.tmp = tempfile.TemporaryDirectory(prefix="relocate-test-")
        self.repo = pathlib.Path(self.tmp.name).resolve()
        for rel, text in files.items():
            (self.repo / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.repo / rel).write_text(text, encoding="utf-8")
        root = self.repo / tree_root
        tree.set_layout(root, (self.repo / module_root) if module_root is not None else None, exclude,
                        {self.repo / d: self.repo / b for d, b in (compiled or {}).items()})
        self.data = self.repo / ".work"
        self.settings = self.repo / "CascadeMemory/consolidation/settings.json"
        self.state = relocate.TreeState(root, self.data / "build", self.data / "dump", self.repo, self.settings)
        self.store = relocate.Store(self.data / "relocate")

    def build(self, setup, may_fail=()):
        rows, _ = relocate.build_and_dump(self.state, jobs=JOBS, setup=setup)
        bad = {r: (row.get("errors") or [{}])[0].get("data") for r, row in rows.items()
               if row.get("state") != "ok" and r not in may_fail}
        if bad:
            raise AssertionError(f"fixture does not build: {bad}")

    def text(self, rel):
        return (self.repo / rel).read_text(encoding="utf-8")

    def snapshot(self):
        return {p.relative_to(self.repo).as_posix(): p.read_bytes() for p in sorted(self.repo.rglob("*"))
                if p.is_file() and ".work" not in p.parts}

    def apply(self, setup, *batches, inject=None):
        return relocate.apply(self.state, [dict(b) for b in batches], {"commission": "CE-38", "participant": "test"},
                              self.store, jobs=JOBS, setup=setup, inject=inject or {})

    def close(self):
        self.tmp.cleanup()


def spec(**kw):
    s = {"declarations": {}, "namespaces": {}, "modules": {}, "module_prefixes": {}}
    s.update(kw)
    return {"spec": s}


def replace_in(rel, old, new):
    def inject(state, planner):
        p = state.repo / rel
        t = p.read_text(encoding="utf-8")
        assert old in t, (old, t)
        p.write_text(t.replace(old, new, 1), encoding="utf-8")
    return inject


@unittest.skipUnless(LEAN, "no Lean here: CASCADE_CONSOLIDATION_PORTABLE=1, CASCADE_FOUNDATION and lean on PATH")
class RelocationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.setup = relocate.lean_ready()

    def fixture(self, files=None, may_fail=(), **kw):
        f = Fixture(files or LEGACY, **kw)
        self.addCleanup(f.close)
        t0 = time.time()
        f.build(self.setup, may_fail)
        self.build_secs = time.time() - t0
        return f

    def kept(self, res, n=None):
        self.assertTrue(all(b["status"] == "kept" for b in res["batches"]), json.dumps(res, indent=1, default=str)[:6000])

    # 1. the fixture tree
    def test_1_fixture_rename_swap_namespace_module_shadowing(self):
        f = self.fixture()
        # a rename with dependents in other files
        res = f.apply(self.setup, spec(declarations={"Alg.triple": "Alg.thrice"}))
        self.kept(res)
        self.assertIn("Alg.thrice n", f.text("CascadeMemory/Successor/Alg/Use.lean"))
        self.assertIn("`Alg.thrice`", f.text("CascadeMemory/Successor/Alg/Base.lean"))
        self.assertEqual(res["batches"][0]["residue"]["first"], [{"file": "notes/README.md", "mention": "Alg.triple"}])
        # a swap
        res = f.apply(self.setup, spec(declarations={"Alg.double": "Alg.twice", "Alg.twice": "Alg.double"}))
        self.kept(res)
        base = f.text("CascadeMemory/Successor/Alg/Base.lean")
        self.assertIn("def twice (n : Nat) : Nat := n + n\ndef double (n : Nat)", base)
        # shadowing by `open`: Alg.twice (was double) becomes Alg.h while `open Alg Z` brings Z.h in
        res = f.apply(self.setup, spec(declarations={"Alg.twice": "Alg.h"}))
        self.kept(res)
        self.assertIn("Alg.h n + Z.h n", f.text("CascadeMemory/Successor/Alg/Shadow.lean"))
        # a namespace move: open users, dot notation, the instance, the structure and its generated children
        res = f.apply(self.setup, spec(namespaces={"Alg": "Algebra.Slots"}))
        self.kept(res)
        use = f.text("CascadeMemory/Successor/Alg/Use.lean")
        self.assertIn("open Algebra.Slots", use)
        self.assertIn("namespace Algebra.Slots", use)
        # a module move: file, importers, private names
        res = f.apply(self.setup, spec(modules={"Alg.Base": "Core2.Base"}))
        self.kept(res)
        self.assertTrue((f.repo / "CascadeMemory/Successor/Core2/Base.lean").is_file())
        self.assertFalse((f.repo / "CascadeMemory/Successor/Alg/Base.lean").exists())
        self.assertIn("import Core2.Base", f.text("CascadeMemory/Successor/Alg/Use.lean"))
        self.assertTrue(res["batches"][0]["verification"]["certified"])
        mv = res["batches"][0]["mapping"]["declarations"]
        self.assertTrue(any(d["old"] == "Alg.helper" or d["old"].endswith(".helper") and d["new_module"] == "Core2.Base"
                            for d in mv))

    # 2. the negative controls
    def test_2a_retargeted_reference_same_structure_refused(self):
        f = self.fixture()
        before = f.snapshot()
        res = f.apply(self.setup, spec(declarations={"Alg.triple": "Alg.thrice"}),
                      inject={0: replace_in("CascadeMemory/Successor/Alg/Use.lean", "double n + Alg.thrice",
                                            "twice n + Alg.thrice")})
        b = res["batches"][0]
        self.assertEqual(b["status"], "rolled back", json.dumps(b, indent=1, default=str)[:4000])
        self.assertEqual(b["reasons"][0].split(" ")[0], "verification")
        self.assertIn("useDouble", json.dumps(b["verification"]))
        self.assertEqual(f.snapshot(), before)

    def test_2b_dropped_declaration_refused(self):
        f = self.fixture()
        before = f.snapshot()
        res = f.apply(self.setup, spec(declarations={"Other.g": "Other.g2"}),
                      inject={0: replace_in("CascadeMemory/Successor/Alg/Base.lean", "def unused : Nat := 5\n", "")})
        b = res["batches"][0]
        self.assertEqual(b["status"], "rolled back", json.dumps(b, indent=1, default=str)[:4000])
        self.assertIn("Alg.unused", json.dumps(b["verification"]))
        self.assertEqual(f.snapshot(), before)

    # 3. verified prefix substitution
    def test_3_prefix_substitution_and_module_root_move(self):
        files = {"CascadeMemory/Support/Base.lean": "namespace CascadeMemory.Support\nstructure P where\n  a : Nat\n"
                 "private def hid (n : Nat) : Nat := n\ndef f (n : Nat) : Nat := hid n\nend CascadeMemory.Support\n",
                 "CascadeMemory/Support/Use.lean": "import CascadeMemory.Support.Base\nopen CascadeMemory.Support\n"
                 "def CascadeMemory.Support.k (p : P) : Nat := f p.a\n",
                 "CascadeMemory/consolidation/Skip.lean": "this is not Lean and is excluded\n"}
        f = self.fixture(files, tree_root="CascadeMemory", module_root="", exclude=("consolidation",))
        res = f.apply(self.setup, spec(namespaces={"CascadeMemory": "Cascade"}))
        self.kept(res)
        self.assertIn("namespace Cascade.Support", f.text("CascadeMemory/Support/Base.lean"))
        self.assertIn("import CascadeMemory.Support.Base", f.text("CascadeMemory/Support/Use.lean"))
        # a true module-root move, where the test controls the roots
        res = f.apply(self.setup, dict(spec(module_prefixes={"CascadeMemory": "Cascade"}),
                                       to_layout={"tree_root": "Cascade", "module_root": ".", "exclude": []}))
        self.kept(res)
        self.assertIn("import Cascade.Support.Base", f.text("Cascade/Support/Use.lean"))
        mv = res["batches"][0]["mapping"]["declarations"]
        self.assertTrue(any(d["old"].endswith("Support.hid") and d["new_module"] == "Cascade.Support.Base" for d in mv))

    # 4. private and generated declarations
    def test_4_private_retarget_refused(self):
        f = self.fixture()
        before = f.snapshot()
        res = f.apply(self.setup, spec(modules={"Alg.Base": "Core2.Base"}),
                      inject={0: replace_in("CascadeMemory/Successor/Core2/Base.lean", ":= helper n", ":= helper2 n")})
        b = res["batches"][0]
        self.assertEqual(b["status"], "rolled back", json.dumps(b, indent=1, default=str)[:4000])
        self.assertIn("usesHelper", json.dumps(b["verification"]))
        self.assertEqual(f.snapshot(), before)

    # 6. ownership and survival
    def test_6_stranded_child_and_shadowing_alias_refused(self):
        files = dict(LEGACY)
        files["CascadeMemory/Successor/Alg/Export.lean"] = "import Alg.Base\nnamespace W\nexport Alg (double)\nend W\n"
        f = self.fixture(files)
        _, doc = relocate.plan(f.state, spec(declarations={"Alg.Slot": "Alg.Box"})["spec"])
        self.assertEqual(doc["verdict"], "refused")
        self.assertIn("Alg.Slot.conn (authored)", json.dumps(doc["refusals"]))
        _, doc = relocate.plan(f.state, spec(declarations={"Other.g": "W.double"})["spec"])
        self.assertEqual(doc["verdict"], "refused")
        self.assertIn("shadowing alias", json.dumps(doc["refusals"]))
        # a plan is bound to its inputs: changed sources make it stale
        _, doc = relocate.plan(f.state, spec(declarations={"Other.g": "Other.g2"})["spec"])
        self.assertEqual(doc["verdict"], "actionable")
        self.assertEqual(relocate.batches_of_plans(f.state, [doc])[0]["spec"], doc["spec"])
        p = f.repo / "CascadeMemory/Successor/Alg/Shadow.lean"
        p.write_text(p.read_text() + "-- changed\n")
        with self.assertRaises(relocate.Halt) as h:
            relocate.batches_of_plans(f.state, [doc])
        self.assertEqual(h.exception.verdict, "refused")

    # unread modules (lead's decision): left out only when declared and untouched
    def test_unread_modules_declared_and_untouched_only(self):
        files = dict(LEGACY)
        files["CascadeMemory/Successor/Alg/Broken.lean"] = "import Alg.Base\ndef broken : Nat := Alg.double true\n"
        f = self.fixture(files, may_fail=("Alg/Broken.lean",))
        _, doc = relocate.plan(f.state, spec(declarations={"Other.g": "Other.g2"})["spec"])
        self.assertIn("not declared in negative_controls.json", json.dumps(doc["refusals"]))
        controls = f.repo / "negative_controls.json"
        controls.write_text(json.dumps({"schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1", "controls": [],
                                        "history": [{"file": "Alg/Broken.lean", "reason": "test"}]}))
        f.state.controls_path = controls
        p, doc = relocate.plan(f.state, spec(declarations={"Other.g": "Other.g2"})["spec"])
        self.assertIn("imports Alg/Base.lean", json.dumps(doc["refusals"]))      # it imports a touched module
        p, doc = relocate.plan(f.state, spec(declarations={"Z.h": "Z.h3"})["spec"])
        self.assertEqual(doc["verdict"], "actionable", doc["refusals"])
        self.assertEqual(p.engine_config, {"allow_missing_facts": ["unread_modules"]})
        res = f.apply(self.setup, spec(declarations={"Z.h": "Z.h3"}))
        self.kept(res)
        self.assertEqual(res["batches"][0]["engine_config"], {"allow_missing_facts": ["unread_modules"]})

    # 7. rollback beside a safe batch, and an unchanged retry
    def test_7_rollback_beside_safe_batch_and_unchanged_retry(self):
        f = self.fixture()
        safe = spec(declarations={"Other.g": "Other.g2"})
        bad = spec(declarations={"Alg.quad": "Alg.quadruple"})
        res = f.apply(self.setup, safe, bad, inject={1: replace_in("CascadeMemory/Successor/Alg/Use.lean",
                                                                      "def unused", "def unused")
                                                         if False else replace_in("CascadeMemory/Successor/Alg/Use.lean",
                                                                                  "double (double n)", "twice (double n)")})
        self.assertEqual([b["status"] for b in res["batches"]], ["kept", "rolled back"], json.dumps(res, default=str)[:3000])
        self.assertEqual(res["verdict"], "blocked")
        self.assertIn("def g2", f.text("CascadeMemory/Successor/Alg/Base.lean"))
        self.assertIn("def quad (n : Nat) : Nat := double (double n)", f.text("CascadeMemory/Successor/Alg/Use.lean"))
        diags = json.loads(pathlib.Path(res["batches"][1]["diagnostics_path"]).read_text())
        self.assertTrue(any(m.get("kind") == "linter.unusedSimpArgs" for ms in diags.values() for m in ms), diags)
        again = f.apply(self.setup, safe, bad)
        self.assertEqual((again["edits"], again["builds"]), (0, 0), json.dumps(again, default=str)[:3000])
        self.assertEqual([b["status"] for b in again["batches"]], ["already so", "blocked"])

    # the destination layout, end to end
    def test_legacy_layout_to_destination(self):
        f = self.fixture()
        to = {"tree_root": "CascadeMemory", "module_root": ".", "exclude": ["consolidation"]}
        res = f.apply(self.setup, dict(spec(modules={"Alg.Base": "CascadeMemory.Algebra.Base",
                                                     "Alg.Use": "CascadeMemory.Algebra.Use",
                                                     "Alg.Shadow": "CascadeMemory.Algebra.Shadow",
                                                     "CascadeMemory.Corpus.Core": "CascadeMemory.Support.Core"},
                                            namespaces={"Alg": "Cascade.Algebra", "Other": "Cascade.Other",
                                                        "Core": "Cascade.Support.Core", "Z": "Cascade.Z"},
                                            declarations={"useDouble": "Cascade.Algebra.useDouble",
                                                          "useSlot": "Cascade.Algebra.useSlot",
                                                          "useDefault": "Cascade.Algebra.useDefault",
                                                          "viaOpen": "Cascade.Algebra.viaOpen"}),
                                       to_layout=to))
        self.kept(res)
        self.assertTrue((f.repo / "CascadeMemory/Algebra/Base.lean").is_file())
        self.assertTrue((f.repo / "CascadeMemory/Support/Core.lean").is_file())
        settings = json.loads(f.settings.read_text())
        self.assertEqual(settings, to)
        # the switched settings name the files as the tree is now laid out
        lay = tree.Layout(f.repo / settings["tree_root"], f.repo / settings["module_root"], settings["exclude"])
        self.assertEqual(lay.prefix, ["CascadeMemory"])


    # found on the real tree's layout batch: a file joining the population, names Lean derives from the module,
    # `open X in term` on one line, dotted names in an open list
    def test_layout_joins_files_and_follows_module_derived_names(self):
        f = self.fixture(JOIN)
        S = "CascadeMemory/Successor/"
        to = {"tree_root": "CascadeMemory", "module_root": ".", "exclude": ["consolidation"]}
        mods = {m: "CascadeMemory.Successor." + m for m in ("M.Mac", "N.Inst", "M.Use")}
        res = f.apply(self.setup, dict(spec(modules=mods), to_layout=to))
        self.kept(res)
        self.assertIn("import CascadeMemory.Successor.M.Mac", f.text(S + "N/Inst.lean"))
        self.assertEqual(f.text(S + "M/Use.lean"), JOIN[S + "M/Use.lean"].replace("import N.Inst", "import "
                                                                                  "CascadeMemory.Successor.N.Inst"))
        joined = res["batches"][0]["joined"]
        self.assertEqual([j["file"] for j in joined], ["CascadeMemory/Corpus/Lonely.lean"])
        self.assertEqual(joined[0]["sha256"], tree.file_sha(f.repo / "CascadeMemory/Corpus/Lonely.lean"))
        decls = {(d["old"], d["new"]) for d in res["batches"][0]["mapping"]["declarations"]}
        # Lean adds the module root when the base name is held under another root, `_1` under the same one
        self.assertIn(("Mac.instInhabitedCol_n", "Mac.instInhabitedCol_1"), decls)
        self.assertIn(("Mac.instNonemptyCol_n", "Mac.instNonemptyCol_1"), decls)        # a Prop instance: a theorem
        self.assertTrue(any(o == "Mac._aux_M_Mac___macroRules_Mac_termTwice!__1" and
                            n == "Mac._aux_CascadeMemory_Successor_M_Mac___macroRules_Mac_termTwice!__1"
                            for o, n in decls), decls)

    # σ over scopes, unreferenced names and notation
    def test_sigma_reopens_namespaces_and_rewrites_unreferenced_names(self):
        f = self.fixture(SCOPES)
        S = "CascadeMemory/Successor/"
        sigma = spec(declarations={"H.h": "K.h", "H.n": "K.n", "Fl.Flags": "Fl2.Flags"},
                     namespaces={"Outer": "Cascade.Outer", "Outer.Inner": "Cascade.Elsewhere.Inner", "S": "Cascade.S",
                                 "V": "Cascade.V", "Outer2": "Cascade.Outer2", "Outer2.Inner2": "Cascade.Away.Inner2"})
        res = f.apply(self.setup, sigma)
        self.kept(res)
        use, nest, cmd = f.text(S + "H/Use.lean"), f.text(S + "N/Nest.lean"), f.text(S + "M/Cmd.lean")
        # an open list over two lines, split by where its names went
        self.assertIn("open H (f g)\nopen K (h)", use)
        # a name before `:=` in a type is a reference, not a structure field
        self.assertIn("def flip (x : Fl2.Flags) : Fl2.Flags :=", use)
        # a namespace sent outside the one enclosing it: closed, opened by its new name, reopened
        self.assertIn("end Cascade.Outer\nnamespace Cascade.Elsewhere.Inner\nopen H\n", nest)
        self.assertIn("end Cascade.Elsewhere.Inner\nnamespace Cascade.Outer\nopen H\n", nest)
        # … under a section and a `variable`, an explicit open list in force
        nest2 = f.text(S + "N/Nest2.lean")
        self.assertIn("end\nend Cascade.Outer2\nnamespace Cascade.Away.Inner2\nopen H (f g)\nvariable (k : Nat)\n"
                      "noncomputable section\n", nest2)
        self.assertIn("end\nend Cascade.Away.Inner2\nnamespace Cascade.Outer2\nopen H (f g)\nvariable (k : Nat)\n"
                      "noncomputable section\n", nest2)
        # unreferenced full names: a command's argument, a name literal, a macro body; a macro's local is left
        self.assertIn("#exists K.h", cmd)
        self.assertIn("def lit : Lean.Name := `K.h", cmd)
        self.assertIn("`(H.f + H.g)", cmd)          # a macro body naming nothing σ changes: left, not refused
        self.assertIn("let n := id.getId", cmd)
        # a name in parentheses with `@`, and a name in mathematical script letters
        self.assertIn("Same (@K.h) (@K.h)", cmd)
        self.assertIn("Cascade.S.𝒜₁", cmd)

    # σ apply on the real tree, first trial: opens that change meaning in a moved namespace, a namespace left
    # holding only `example`s, `where` fields, `@` alternatives, a docstring after `variable`, deriving instances
    def test_sigma_keeps_what_opens_and_fields_mean(self):
        f = self.fixture(SCOPES2)
        S = "CascadeMemory/Successor/"
        sigma = spec(declarations={"Wc.N4": "Cascade.Wc.Ex.Four", "Gone.g1": "Cascade.Here.h1"},
                     namespaces={"Q": "Cascade.Fm.Q", "W": "Cascade.W", "Pt": "Cascade.Pt", "Outer3": "Cascade.Outer3",
                                 "Outer3.Inner3": "Cascade.Away3.Inner3", "Wc": "Cascade.Wc",
                                 "Wc.N4": "Cascade.Wc.Ex.Four", "Cap": "Cascade.Bracket.Cap",
                                 "Wd.T": "Cascade.Elsewhere.T"})
        res = f.apply(self.setup, sigma)
        self.kept(res)
        q, w, pt, nest, wc = (f.text(S + p) for p in ("F/Q.lean", "F/UseW.lean", "F/UsePt.lean", "F/Nest3.lean",
                                                       "F/Wc.lean"))
        # inside `Cascade.Fm.Q`, `open Fm` would find `Cascade.Fm`: written so that it still opens the root's `Fm`
        self.assertIn("namespace Cascade.Fm.Q\nopen _root_.Fm\n", q)
        # `W` keeps only an `example` after σ: no namespace is left to open by the old name
        self.assertIn("open Fm\n  Cascade.W\n", w)               # on the open's continuation line
        self.assertNotIn(" W ", w)
        # a field in a `where` block and an `@` alternative keep their short names
        self.assertIn("where\n  f x' := x'\n  val := 1", pt)       # after a line ending in a primed name
        self.assertIn("| @exc n => trivial", pt)
        # the `variable` replayed after the reopen, without the docstring that follows it
        self.assertIn("namespace Cascade.Away3.Inner3\nvariable (k : Nat)\n", nest)
        self.assertEqual(nest.count("/-- the third -/"), 1)
        self.assertIn("{x | Outer3.c3 k = x}", nest)          # set-builder notation: a reference, not an alternative
        # a namespace whose every member is renamed out of it is gone: its opens go, the line too when alone
        gone = f.text(S + "F/UseGone.lean")
        self.assertNotIn("Gone\n", gone.replace("import F.Gone\n", ""))
        self.assertIn("import F.Fm\ndef useG : Nat := Cascade.Here.h1\nopen Fm\ndef useG2", gone)
        # in `Cascade.Bracket.Cap` the foundation's `Cascade.Bracket.forall_iff` would capture the name written short
        self.assertIn("theorem t : True := Lo.forall_iff", f.text(S + "F/Cap.lean"))
        # a `deriving` instance goes where its type is declared (the expansion predicts it; the batch certified)
        decls = {(d["old"], d["new"]) for d in res["batches"][0]["mapping"]["declarations"]}
        self.assertIn(("Wc.instDecidableEqN4", "Cascade.Wc.Ex.instDecidableEqFour"), decls)
        self.assertIn("Ex.Four", wc)
        # … but beside the declaration when the type is declared by its full name from the root
        self.assertIn("inductive _root_.Cascade.Elsewhere.T", wc)
        self.assertFalse(any(o == "Wd.instDecidableEqT" for o, _ in decls), decls)

    # files in compiled directories are compiled and read with the tree, outside the population, and never edited
    def test_compiled_directories_through_a_layout(self):
        f = self.fixture(BESIDE, compiled=COMPILED)
        S = "CascadeMemory/Successor/"
        self.assertEqual(sorted(f.state.fixed), ["../Outside/P/A.lean", "../Outside/P/B.lean", "../Tooling/Same.lean"])
        # then the layout batch: the compiled directories keep working from the destination
        to = {"tree_root": "CascadeMemory", "module_root": ".",
              "exclude": DEST_EXCLUDE}
        mods = {m: "CascadeMemory.Successor." + m for m in ("Alg.Base", "Alg.Use", "Alg.Shadow", "Alg.Check", "Alg.UsesOutside")}
        # a compiled file (never edited) that imports a module the batch renames: refused, not left stale
        probe = f.repo / "CascadeMemory/Tooling/Probe.lean"
        probe.write_text("import Alg.Base\n", encoding="utf-8")
        res = f.apply(self.setup, dict(spec(modules=mods), to_layout=to))
        self.assertEqual(res["batches"][0]["status"], "refused")
        self.assertTrue(any("never edited" in r and "Probe.lean imports Alg.Base" in r
                            for r in res["batches"][0]["reasons"]), res["batches"][0]["reasons"])
        probe.unlink()
        res = f.apply(self.setup, dict(spec(modules=mods), to_layout=to))
        self.kept(res)
        self.assertIn("import CascadeMemory.Successor.Alg.Base", f.text(S + "Alg/Use.lean"))
        self.assertIn("import Outside.P.B", f.text(S + "Alg/UsesOutside.lean"))
        self.assertEqual(f.text("CascadeMemory/Outside/P/B.lean"), BESIDE["CascadeMemory/Outside/P/B.lean"])
        self.assertEqual(sorted(f.state.fixed), ["Outside/P/A.lean", "Outside/P/B.lean", "Tooling/Same.lean"])

    # rulings 2-5, 7: fixed copies, a split namespace, open lists, auto-named instances
    def test_split_namespace_and_fixed_copy(self):
        f = self.fixture(DEST, tree_root="CascadeMemory", module_root="", exclude=DEST_EXCLUDE, compiled=COMPILED)
        self.assertEqual(sorted(f.state.fixed), ["Inherited/I.lean"])
        sigma = spec(file_namespaces={"CascadeMemory.S.A": {"Sp": "New.One"}, "CascadeMemory.S.B": {"Sp": "New.Two"}},
                     declarations={"Old.shared": "New.shared"},
                     modules={"CascadeMemory.S.A": "CascadeMemory.T.A"})
        res = f.apply(self.setup, sigma)
        self.kept(res)
        c, d = f.text("CascadeMemory/S/C.lean"), f.text("CascadeMemory/S/D.lean")
        self.assertIn("open New.One (a)\nopen New.Two (b)", c)
        self.assertIn("open New.One New.Two", d)
        self.assertIn("namespace New.One", f.text("CascadeMemory/T/A.lean"))
        self.assertIn("namespace New.Two", f.text("CascadeMemory/S/B.lean"))
        # the Inherited copy keeps its name, and its user still names it
        self.assertEqual(f.text("CascadeMemory/Inherited/I.lean"), DEST["CascadeMemory/Inherited/I.lean"])
        self.assertIn("Old.shared", f.text("CascadeMemory/S/UsesInherited.lean"))
        self.assertIn("New.shared", f.text("CascadeMemory/S/UsesDup.lean"))
        mv = res["batches"][0]["mapping"]["declarations"]
        self.assertTrue(any(e["old"] == "Sp.instInhabitedCol" and e["new"] == "New.One.instInhabitedCol" for e in mv), mv)
        self.assertFalse(any(e["old_module"] == "CascadeMemory.Inherited.I" for e in mv))


JOIN = {
    "CascadeMemory/Successor/M/Mac.lean": "namespace Mac\n"
    "inductive Col | red | blue deriving DecidableEq\n"
    "instance : Inhabited Col := ⟨.red⟩\n"
    "instance : Nonempty Col := ⟨.red⟩\n"
    "syntax \"twice! \" term : term\n"
    "macro_rules | `(twice! $x) => `($x + $x)\n"
    "def four : Nat := twice! 2\n"
    "def five : Nat := open Nat in succ (4)\n"
    "def Col.flip : Col → Col | .red => .blue | .blue => .red\n"
    "end Mac\n",
    "CascadeMemory/Successor/N/Inst.lean": "import M.Mac\nnamespace Mac\ninstance : Inhabited Col := ⟨.blue⟩\n"
    "instance : Nonempty Col := ⟨.blue⟩\nend Mac\n",
    "CascadeMemory/Successor/M/Use.lean": "import N.Inst\nopen Mac (Col Col.flip)\n"
    "example : Col.flip .red = .blue := rfl\nexample : Mac.four = 4 := rfl\n",
    "CascadeMemory/Corpus/Lonely.lean": "def lonely : Nat := 7\n",
}

SCOPES = {
    "CascadeMemory/Successor/H/Base.lean": "namespace H\ndef f : Nat := 1\ndef g : Nat := 2\ndef h : Nat := 3\n"
    "def n : Nat := 0\nend H\nnamespace Fl\ndef Flags : Type := Nat → Bool\nend Fl\n"
    "namespace V\ndef VP : Type := Bool\ninstance : DecidableEq VP := inferInstanceAs (DecidableEq Bool)\nend V\n"
    "namespace S\ndef 𝒜₁ : Nat := 4\nend S\n",
    "CascadeMemory/Successor/H/Use.lean": "import H.Base\nopen H (f g\n  h)\ndef total : Nat := f + g + h\n"
    "namespace Fl\ndef flip (x : Flags) : Flags := fun k => !x k\nend Fl\n"
    "def dec (a b : V.VP) : Bool := decide (a = b)\n"
    "theorem tot : total - f - g =\n    h := rfl\n",
    "CascadeMemory/Successor/N/Nest.lean": "import H.Base\nnamespace Outer\nopen H\ndef a : Nat := f\n"
    "namespace Inner\ndef b : Nat := a + g\nend Inner\ndef c : Nat := Inner.b + f\nend Outer\n",
    "CascadeMemory/Successor/N/Nest2.lean": "import H.Base\nnamespace Outer2\nopen H (f g)\nvariable (k : Nat)\n"
    "noncomputable section\nnamespace Inner2\ndef b2 : Nat := f + k\nend Inner2\ndef c2 : Nat := Inner2.b2 k + g\nend\n"
    "end Outer2\n",
    "CascadeMemory/Successor/M/Cmd.lean": "import Lean\nimport H.Base\nopen Lean Elab Command in\n"
    "elab \"#exists \" id:ident : command => do\n  let n := id.getId\n"
    "  unless (← getEnv).contains n do throwError \"missing {n}\"\n"
    "#exists H.h\ndef lit : Lean.Name := `H.h\nmacro \"hh\" : term => `(H.f + H.g)\ndef viaMacro : Nat := hh\n"
    "def Same {α : Sort _} (_ _ : α) : Prop := True\nexample : Same (@H.h) (@H.h) := trivial\n"
    "def twice : Nat := S.𝒜₁ + S.𝒜₁\n",
}

SCOPES2 = {
    "CascadeMemory/Successor/F/Fm.lean": "namespace Fm\ndef Comp : Type := Nat\nend Fm\n",
    "CascadeMemory/Successor/F/Q.lean": "import F.Fm\nnamespace Q\nopen Fm\ndef useC (x : Comp) : Comp := x\nend Q\n",
    "CascadeMemory/Successor/F/W.lean": "namespace W\ndef w : Nat := 1\nexample : w = 1 := rfl\nend W\n",
    "CascadeMemory/Successor/F/UseW.lean": "import F.W\nimport F.Fm\nopen Fm\n  W\ndef w2 : Nat := w + 1\n",
    "CascadeMemory/Successor/F/Pt.lean": "namespace Pt\nstructure P where\n  f : Nat → Nat\n  val : Nat\n"
    "inductive St where\n  | exc (n : Nat)\n  | ok\nend Pt\n",
    "CascadeMemory/Successor/F/UsePt.lean": "import F.Pt\ndef p : Pt.P where\n  f x' := x'\n  val := 1\n"
    "theorem t (s : Pt.St) : True := by\n  cases s with\n  | @exc n => trivial\n  | ok => trivial\n",
    "CascadeMemory/Successor/F/Nest3.lean": "import Mathlib.Data.Set.Defs\nnamespace Outer3\nvariable (k : Nat)\n/-- the third -/\n"
    "def c3 : Nat := k\nnamespace Inner3\ndef b3 : Nat := k\ndef s3 : Set Nat := {x | c3 k = x}\nend Inner3\n"
    "end Outer3\n",
    "CascadeMemory/Successor/F/Gone.lean": "namespace Gone\ndef g1 : Nat := 1\nend Gone\n",
    "CascadeMemory/Successor/F/UseGone.lean": "import F.Gone\nimport F.Fm\nopen Gone\ndef useG : Nat := g1\n"
    "open Fm Gone\ndef useG2 : Comp := g1\n",
    "CascadeMemory/Successor/F/Cap.lean": "import Cascade.Bracket\nnamespace Lo\ntheorem forall_iff : True := trivial\n"
    "end Lo\nnamespace Cap\nopen Lo\ntheorem t : True := forall_iff\nend Cap\n",
    "CascadeMemory/Successor/F/Wc.lean": "namespace Wc\ninductive N4 | a | b\n  deriving DecidableEq\n"
    "example : N4.a ≠ N4.b := by decide\nend Wc\n"
    "namespace Wd\ndef keep : Nat := 0\ninductive T | a | b\n  deriving DecidableEq\n"
    "example : T.a ≠ T.b := by decide\nend Wd\n",
}

BESIDE = dict(LEGACY)
BESIDE.update({
    "CascadeMemory/Outside/P/A.lean": "namespace OutA\ndef a : Nat := 1\nend OutA\n",
    "CascadeMemory/Outside/P/B.lean": "import Outside.P.A\nnamespace OutB\ndef b : Nat := OutA.a + 1\nend OutB\n",
    "CascadeMemory/Successor/Alg/UsesOutside.lean": "import Outside.P.B\ndef usesOutside : Nat := OutB.b\n",
    "CascadeMemory/Tooling/Same.lean": "namespace Tools\ndef Same (a b : Prop) : Prop := a = b\nend Tools\n",
    "CascadeMemory/Successor/Alg/Check.lean": "import CascadeMemory.Tooling.Same\nexample : Tools.Same True True := rfl\n",
})
COMPILED = {"CascadeMemory/Outside": "CascadeMemory", "CascadeMemory/Tooling": ".", "CascadeMemory/Inherited": "."}
DEST_EXCLUDE = ["Controls", "Inherited", "Outside", "Tooling", "consolidation"]
DEST = {
    "CascadeMemory/Inherited/I.lean": "namespace Old\ndef shared : Nat := 1\nend Old\n",
    "CascadeMemory/S/Dup.lean": "namespace Old\ndef shared : Nat := 2\nend Old\n",
    "CascadeMemory/S/UsesDup.lean": "import CascadeMemory.S.Dup\ndef usesDup : Nat := Old.shared + 1\n",
    "CascadeMemory/S/UsesInherited.lean": "import CascadeMemory.Inherited.I\ndef usesInherited : Nat := Old.shared + 1\n",
    "CascadeMemory/S/A.lean": "namespace Sp\ndef a : Nat := 1\ninductive Col where\n  | red | blue\n  deriving DecidableEq\n"
                              "instance : Inhabited Col := ⟨.red⟩\nend Sp\n",
    "CascadeMemory/S/B.lean": "namespace Sp\ndef b : Nat := 2\nend Sp\n",
    "CascadeMemory/S/C.lean": "import CascadeMemory.S.A\nimport CascadeMemory.S.B\nopen Sp (a b)\ndef c : Nat := a + b\n",
    "CascadeMemory/S/D.lean": "import CascadeMemory.S.A\nimport CascadeMemory.S.B\nopen Sp\ndef d : Nat := a + b\n"
                              "example : (default : Col) = Col.red := rfl\nexample : Col.red ≠ Col.blue := by decide\n",
}


# 5 and 8: no Lean needed
def row(name, module, own="authored", parent=None, td="t", vd="v", kind="definition", tc=()):
    return {"name": name, "module": module, "kind": kind, "own": own, "parent": parent,
            "private": name.startswith("_private."), "td": td, "vd": vd, "tc": list(tc), "tier": "x", "unit": module,
            "file": None}


FOUNDATION = [row("Form.X", "Cascade.Form.Basic", kind="structure"), row("Form.X.mk", "Cascade.Form.Basic", "generated", "Form.X"),
              row("Form.X.val", "Cascade.Form.Basic", "generated", "Form.X"),
              row("Form.f", "Cascade.Form.Basic"), row("_private.Cascade.Form.Basic.0.Form.p", "Cascade.Form.Basic"),
              row("Organization.Y", "Cascade.Organization.Core")]
FPLAN = {"namespaces": {"Form": "Cascade.Form", "Organization": "Cascade.Organization"}}


class FinalNamesTest(unittest.TestCase):
    def check(self, corpus, plan=FPLAN, corpus_sigma=None):
        return relocate.final_name_check(corpus, FOUNDATION, plan, corpus_sigma)

    def test_5_clean(self):
        doc = self.check([row("Cascade.Support.a", "CascadeMemory.Support.A")])
        self.assertEqual(doc["verdict"], "clean", doc)

    def test_5_module_vs_module(self):
        doc = self.check([row("Cascade.Support.a", "CascadeMemory.Form.Basic")])
        self.assertEqual([p["kind"] for p in doc["problems"]], ["module vs module"])

    def test_5_declaration_vs_declaration(self):
        doc = self.check([row("Cascade.Form.f", "CascadeMemory.Support.A")])
        self.assertEqual([p["kind"] for p in doc["problems"]], ["declaration vs declaration"])

    def test_5_generated_child_of_foundation(self):
        doc = self.check([row("Cascade.Form.X.val", "CascadeMemory.Support.A")])
        self.assertEqual([p["kind"] for p in doc["problems"]],
                         ["corpus declaration vs a generated child of a foundation declaration"])

    def test_5_realized_auxiliary_is_not_a_collision(self):
        # an equation lemma of a foundation declaration, realized in a corpus module that unfolds it
        found = FOUNDATION + [row("Cascade.Tm.eval", "Cascade.Invariance"),
                              row("Cascade.Tm.eval.eq_1", "Cascade.Invariance", "generated", "Cascade.Tm.eval")]
        corpus = [row("Cascade.Tm.eval.eq_1", "CascadeMemory.Support.A", "generated", "Cascade.Tm.eval")]
        self.assertEqual(relocate.final_name_check(corpus, found, FPLAN)["verdict"], "clean")

    def test_5_integrity_rows_keep_ownership(self):
        # integrity.py passes rows already read: ownership as a string, no digests; a realized equation lemma of a
        # foundation declaration must stay generated, so it is not reported as a collision
        def irow(name, module, own="authored", parent=None):
            return {"name": name, "module": module, "own": own, "parent": parent, "private": False,
                    "kind": "theorem", "file": "F.lean"}
        found = [irow("Cascade.Tm.eval", "Cascade.Invariance"),
                 irow("Cascade.Tm.eval.eq_1", "Cascade.Invariance", "generated", "Cascade.Tm.eval")]
        corpus = [irow("Cascade.Tm.eval.eq_1", "CascadeMemory.Support.A", "generated", "Cascade.Tm.eval")]
        self.assertEqual(relocate.final_name_check(corpus, found, FPLAN)["verdict"], "clean")
        corpus = [irow("Cascade.Tm.eval.eq_1", "CascadeMemory.Support.A")]
        self.assertEqual(relocate.final_name_check(corpus, found, FPLAN)["verdict"], "refused")

    def test_5_raw_dumped_rows(self):
        raw = [{"name": "Cascade.Form.f", "module": "CascadeMemory.S.A", "kind": "theorem",
                "own": {"kind": "authored", "parent": None}, "type": {"d": "x", "c": []}}]
        doc = relocate.final_name_check(raw, FOUNDATION, FPLAN)
        self.assertEqual([p["kind"] for p in doc["problems"]], ["declaration vs declaration"])

    def test_5_non_injective_sigma(self):
        corpus = [row("A.a", "CascadeMemory.Support.A"), row("B.a", "CascadeMemory.Support.B", vd="w")]
        doc = self.check(corpus, corpus_sigma={"namespaces": {"A": "Cascade.S", "B": "Cascade.S"}})
        self.assertEqual([p["kind"] for p in doc["problems"]],
                         ["two declarations σ sends to one final name (not a declared merge)"])
        merged = self.check(corpus, corpus_sigma={"namespaces": {"A": "Cascade.S", "B": "Cascade.S"},
                                                  "merges": [["A.a", "B.a"]]})
        self.assertEqual(merged["verdict"], "clean")


class PlanCheckTest(unittest.TestCase):
    def test_8_well_formed_plan(self):
        doc = relocate.plan_check(FOUNDATION, dict(FPLAN, module_prefixes={"Cascade": "Cascade"}),
                                  corpus_facts=[row("Cascade.Support.a", "CascadeMemory.Support.A")])
        self.assertEqual(doc["verdict"], "clean", doc)
        self.assertEqual(doc["edits"], 0)

    def test_8_names_lean_makes_from_the_module(self):
        # a hygienic child holds its module, which moves; a suffix naming the module root goes when the instance's
        # type names something under the new root (Lean, `mkBaseNameWithSuffix`), and stays, renamed, when not
        hyg = "Form.X.match_on_same_ctor._@.{}.7._hygCtx._hyg.3"
        found = [row("Form.X", "Form.Basic", kind="inductive"), row(hyg.format("Form.Basic"), "Form.Basic", "generated", "Form.X"),
                 row("Ops.N", "Ops.Basic", kind="inductive"), row("Form.instAddN_form", "Form.Basic", kind="instance", tc=["Ops.N"]),
                 row("Form.instAddNat_form", "Form.Basic", kind="instance", tc=["Nat"])]
        plan = {"namespaces": {"Form": "Cascade.Form", "Ops": "Cascade.Ops"},
                "module_prefixes": {"Form": "Cascade.Form", "Ops": "Cascade.Ops"}}
        doc = relocate.plan_check(found, plan)
        self.assertEqual(doc["verdict"], "clean", doc)
        new = relocate.Expansion(found, relocate.plan_map(plan)).new
        self.assertEqual(new[hyg.format("Form.Basic")], "Cascade." + hyg.format("Cascade.Form.Basic"))
        self.assertEqual(new["Form.instAddN_form"], "Cascade.Form.instAddN")
        self.assertEqual(new["Form.instAddNat_form"], "Cascade.Form.instAddNat_cascade")
        stray = relocate.plan_check(found, dict(plan, declarations={hyg.format("Form.Basic"): "Cascade.Form.stray"}))
        self.assertEqual(stray["verdict"], "refused")

    def test_8_ill_formed_plans(self):
        bad = {"declarations": {"Form.X": "Cascade.Form.Y", "Form.f": "Cascade.Organization.Y", "Form.gone": "Z"},
               "namespaces": {"Nothing": "Cascade.Nothing"}}
        doc = relocate.plan_check(FOUNDATION, bad)
        kinds = {p["kind"] for p in doc["problems"]}
        self.assertEqual(doc["verdict"], "refused")
        self.assertIn("names a declaration the facts do not have", kinds)
        self.assertIn("a namespace rule that covers nothing", kinds)
        collide = relocate.plan_check(FOUNDATION, {"declarations": {"Form.f": "Organization.Y"}})
        self.assertIn("not injective", {p["kind"] for p in collide["problems"]})

    def test_exit_codes_are_consolidates(self):
        src = (HERE.parent / "consolidate.py").read_text()
        self.assertIn('EXIT = {"clean": 0, "actionable": 10, "incomplete": 11, "blocked": 12, "stopped": 13, '
                      '"refused": 14,\n        "usage": 2, "tool-failure": 3}', src)
        self.assertEqual(relocate.EXIT["refused"], 14)


class NameTextTest(unittest.TestCase):
    """Names as Lean prints them (the dump, σ) and as source writes them."""

    def test_unicode_components_are_plain(self):
        for n in ("exists_forall₂", "μF", "f₁", "tree_μ", "ℕ", "x'", "x!"):
            self.assertEqual(relocate.name_join([n]), n)
            self.assertEqual(relocate.join([n]), n)

    def test_quoting(self):
        self.assertEqual(relocate.name_join(["COMMISSIONS", "B3-A11", "x"]), "COMMISSIONS.«B3-A11».x")
        self.assertEqual(relocate.name_join(["λx"]), "«λx»")
        # a keyword component: printed plain in a name, quoted in source text
        self.assertEqual(relocate.name_join(["Case", "at"]), "Case.at")
        self.assertEqual(relocate.join(["Case", "at"]), "Case.«at»")

    def test_namespace_rule_keeps_unicode_names(self):
        rows = [relocate.norm_row({"name": "A.NSpec.exists_forall₂", "module": "M", "kind": "theorem"})]
        ex = relocate.Expansion(rows, relocate.read_spec(namespaces=[("A", "Cascade.A")]))
        self.assertEqual(ex.new["A.NSpec.exists_forall₂"], "Cascade.A.NSpec.exists_forall₂")

    def test_auxiliary_names_follow_the_name_they_embed(self):
        # as Lean names them: a macro_rules declaration embeds its kind, an unexpander the constant it unfolds to
        names = ["Mac.dbl", "Mac.termTwice!_", "Mac._aux_M_Mac___macroRules_Mac_termTwice!__1",
                 "Mac._aux_M_Mac___unexpand_Mac_dbl_1", "Mac._aux_M_Mac___unexpand_Nat_succ_1",
                 "_private.M.Mac.0.Mac.termDbl", "_private.M.Mac.0.Mac._aux_M_Mac___macroRules__private_M_Mac_0_Mac_termDbl_1"]
        rows = [relocate.norm_row({"name": n, "module": "M.Mac", "kind": "definition"}) for n in names]
        ex = relocate.Expansion(rows, relocate.read_spec(namespaces=[("Mac", "Cascade.Mac")], modules=[("M.Mac", "C.M")]))
        self.assertEqual(ex.new["Mac._aux_M_Mac___macroRules_Mac_termTwice!__1"],
                         "Cascade.Mac._aux_C_M___macroRules_Cascade_Mac_termTwice!__1")
        self.assertEqual(ex.new["Mac._aux_M_Mac___unexpand_Mac_dbl_1"], "Cascade.Mac._aux_C_M___unexpand_Cascade_Mac_dbl_1")
        self.assertEqual(ex.new["Mac._aux_M_Mac___unexpand_Nat_succ_1"], "Cascade.Mac._aux_C_M___unexpand_Nat_succ_1")
        self.assertEqual(ex.new["_private.M.Mac.0.Mac._aux_M_Mac___macroRules__private_M_Mac_0_Mac_termDbl_1"],
                         "_private.C.M.0.Cascade.Mac._aux_C_M___macroRules__private_C_M_0_Cascade_Mac_termDbl_1")
        self.assertIn("Mac._aux_M_Mac___macroRules_Mac_termTwice!__1", ex.derived)
        # under a module move alone the private kind's module is the only part that changes
        ex = relocate.Expansion(rows, relocate.read_spec(modules=[("M.Mac", "C.M")]))
        self.assertEqual(ex.new["_private.M.Mac.0.Mac._aux_M_Mac___macroRules__private_M_Mac_0_Mac_termDbl_1"],
                         "_private.C.M.0.Mac._aux_C_M___macroRules__private_C_M_0_Mac_termDbl_1")
        self.assertEqual(ex.new["Mac._aux_M_Mac___macroRules_Mac_termTwice!__1"],
                         "Mac._aux_C_M___macroRules_Mac_termTwice!__1")


if __name__ == "__main__":
    unittest.main(verbosity=2)
