#!/usr/bin/env python3
"""facts.py on a synthetic corpus: digests, references, roles, and what settles an open statement.

    python3 CascadeMemory/consolidation/tests/status_test.py           (needs the portable Lean of the tools)
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import facts  # noqa: E402
import finder  # noqa: E402

WANTED = """
namespace Cascade
/-- A statement the corpus wants settled. -/
structure Wanted where
  statement : Prop
end Cascade
"""

LOAD = """
namespace {ns}
/-- {gloss} -/
structure Box where
  /-- What it weighs. -/
  w : Nat
def heavy (b : Box) : Prop := 3 < b.w
def crate : Box := ⟨4⟩
theorem heavy_iff (b : Box) : heavy b ↔ 4 ≤ b.w := Iff.rfl
theorem heavy_pos (b : Box) (h : heavy b) : 0 < b.w := by unfold heavy at h; omega
theorem crate_pos : 0 < crate.w := heavy_pos crate (by unfold heavy crate; decide)
end {ns}
"""

FILES = {
    "T/Wanted.lean": WANTED,
    "T/Load.lean": LOAD.format(ns="Load", gloss="A crate on the scale."),
    "T/Moved.lean": LOAD.format(ns="Moved.Deeper", gloss="A crate on the scale."),      # renamed, nothing else
    "T/Reglossed.lean": LOAD.format(ns="Other", gloss="A crate in the store."),         # the words alone changed
    "T/Open.lean": """
import T.Wanted
import T.Load
namespace Q
open Cascade Load
def proved : Wanted := ⟨∀ n : Nat, 2 ≤ n → n < n * n⟩
def refuted : Wanted := ⟨∀ n : Nat, n < n * n⟩
def viaName : Prop := ∀ n : Nat, n < n * n
def open_ : Wanted := ⟨∀ b : Box, heavy b → 5 < b.w⟩
def gap : Wanted := ⟨∀ b : Box, b.w < 9⟩
def onlySorry : Wanted := ⟨∀ b : Box, b.w < 7⟩
def denial : Wanted := ⟨¬ ∀ b : Box, heavy b⟩
theorem square (n : Nat) (h : 2 ≤ n) : n < n * n := by
  have := Nat.mul_le_mul_right n h
  omega
theorem not_all : ¬ viaName := fun h => absurd (h 0) (by decide)
theorem uses_open (h : open_.statement) (b : Box) (hb : heavy b) : 2 < b.w := by have := h b hb; omega
theorem uses_refuted (h : refuted.statement) : 1 < 1 := h 1
theorem uses_denied (h : ¬ refuted.statement) : True := trivial
theorem rests_on (h : open_.statement) : 2 < crate.w := uses_open h crate (by unfold heavy crate; decide)
theorem under (h4 : ∀ b : Box, b.w ≠ 4) (h5 : ∀ b : Box, b.w ≠ 5) (b : Box) (h : heavy b) : 5 < b.w := by
  have := h4 b; have := h5 b; unfold heavy at h; omega
theorem same : gap.statement ↔ open_.statement := sorry
theorem unfinished : onlySorry.statement := sorry
theorem some_light : denial.statement := fun h => absurd (h ⟨0⟩) (by unfold heavy; decide)
end Q
""",
    "T/Limits.lean": """
import T.Load
namespace L
open Load
theorem separates : ∃ b : Box, heavy b ∧ ¬ 5 < b.w := ⟨crate, by unfold heavy crate; decide, by decide⟩
theorem denies : ¬ ∀ b : Box, heavy b := fun h => absurd (h ⟨0⟩) (by unfold heavy; decide)
theorem crate_not : ¬ 9 < crate.w := by decide
theorem obstructs (b : Box) (h : b.w = 0) : ¬ heavy b := by unfold heavy; omega
end L
""",
}


class Status(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="status-test-")
        root = pathlib.Path(cls.tmp.name)
        src, olean, dump = root / "src", root / "olean", root / "dump"
        env, paths, foundation, _ = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(olean), *paths])
        units = []
        for rel, text in FILES.items():
            for d in (src, olean):
                (d / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(text.lstrip("\n"), encoding="utf-8")
            out = olean / (rel[:-5] + ".olean")
            p = subprocess.run(["lean", f"--root={src}", "-o", str(out), str(src / rel)], env=env, capture_output=True,
                               text=True)
            if p.returncode:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            units.append({"id": f"research:{rel[:-5]}", "tier": "research", "modpath": rel[:-5],
                          "module": rel[:-5].replace("/", "."), "olean": str(out), "file": rel, "state": "ok",
                          "imports": [f"research:{x[7:].replace('.', '/')}" for x in text.splitlines()
                                      if x.startswith("import T.")]})
        finder.read_units(units, env, exe, key, {"lean": foundation["lean"], "foundation": "test",
                                                   "foundation_kind": "server-ordinary"}, dump=dump, jobs=1, say=lambda *a: None)
        cls.meta = facts.build(root / "facts", dump, env, log=lambda *a: None)
        cls.rows = {r["name"]: r for r in map(json.loads, (root / "facts/facts.jsonl").read_text().splitlines())}
        cls.wanted = json.loads((root / "facts/wanted.json").read_text())

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_how_a_declaration_reads(self):
        self.assertIn("(b : Box)", self.rows["Load.heavy"]["sig"])
        self.assertEqual(self.rows["Load.heavy"]["value"], "3 < b.w")
        self.assertEqual(self.rows["Load.Box"]["parts"], ["w : Nat"])
        self.assertTrue(all(r.get("sig") for r in self.rows.values()))

    def test_only_a_whole_proof_settles(self):
        state = {n[2:]: (w["state"], w["settled_by"]) for n, w in self.wanted.items()}
        self.assertEqual(state, {
            "proved": ("proved", ["Q.square"]), "refuted": ("refuted", ["Q.not_all"]), "open_": ("open", []),
            "gap": ("open", []), "onlySorry": ("open", []), "denial": ("proved", ["L.denies", "Q.some_light"])})

    def test_what_bears_on_an_open_statement_without_settling_it(self):
        w = self.wanted["Q.open_"]
        self.assertEqual(w["assumes"], ["Q.rests_on", "Q.uses_open"])
        self.assertEqual(w["conditional"], ["Q.under"])
        self.assertEqual(w["equivalent"], ["Q.same"])

    def test_a_refutation_leaves_conditional_results_standing(self):
        w = self.wanted["Q.refuted"]
        self.assertEqual((w["assumes"], w["dischargeable"]), (["Q.uses_refuted"], ["Q.uses_denied"]))
        self.assertEqual(self.rows["Q.uses_refuted"]["established"], "proved")

    def test_dependence_on_what_is_open(self):
        self.assertEqual(self.rows["Q.rests_on"]["rests_on_open"], ["Q.open_"])
        self.assertNotIn("rests_on_open", self.rows["Q.uses_refuted"])
        self.assertEqual(self.rows["Q.uses_open"]["assumes"], ["Q.open_"])

    def test_established(self):
        self.assertEqual(self.rows["Q.unfinished"]["established"], "not proved")
        self.assertTrue(self.rows["Q.unfinished"]["sorry"])
        self.assertEqual(self.rows["Load.heavy_iff"]["established"], "proved")

    def test_roles(self):
        role = {n: self.rows[n].get("roles", []) for n in self.rows}
        self.assertEqual(role["L.separates"], ["limit", "separation"])
        self.assertEqual(role["L.denies"], ["limit"])
        self.assertEqual(role["L.crate_not"], ["limit"])
        self.assertEqual(role["L.obstructs"], ["obstruction"])
        self.assertEqual(role["Load.heavy_iff"], ["characterization"])
        self.assertEqual(self.rows["Load.crate_pos"]["specializes"], "Load.heavy_pos")
        self.assertEqual(self.rows["Load.crate"]["witness_for"], ["L.crate_not", "L.separates"])

    def test_only_written_declarations_have_rows(self):
        self.assertIn("Load.Box", self.rows)
        self.assertFalse([n for n in self.rows if n.startswith("Load.Box.") or "._proof" in n])
        self.assertEqual(self.rows["Load.heavy"]["refs"]["statement"], ["Load.Box"])     # through the field Box.w

    def test_a_rename_changes_neither_closure_nor_gloss(self):
        for n in ("heavy", "heavy_iff", "crate_pos"):
            a, b = self.rows[f"Load.{n}"]["digests"], self.rows[f"Moved.Deeper.{n}"]["digests"]
            self.assertEqual((a["closure"], a["gloss"]), (b["closure"], b["gloss"]))

    def test_a_gloss_reaches_everything_stated_with_its_primitive(self):
        for n in ("heavy", "heavy_iff", "crate_pos"):
            a, b = self.rows[f"Load.{n}"]["digests"], self.rows[f"Other.{n}"]["digests"]
            self.assertEqual(a["closure"], b["closure"])
            self.assertNotEqual(a["gloss"], b["gloss"])


if __name__ == "__main__":
    unittest.main()
