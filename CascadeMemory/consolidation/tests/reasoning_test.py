#!/usr/bin/env python3
"""reasoning.py on small Lean files where what each proof establishes is known: what is found, what Lean's kernel then
accepts, and which look-alikes it refuses.

    python3 CascadeMemory/consolidation/tests/reasoning_test.py           (needs the Lean of the tools)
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
import finder  # noqa: E402
import reasoning as RE  # noqa: E402

FILES = {
    "T/Base.lean": """
namespace Cascade
structure Wanted where
  statement : Prop
end Cascade
namespace T
variable {α : Type}
def Meets (R : α → α → Prop) (x y : α) : Prop := ∃ z, R x z ∧ R y z
theorem meets_symm {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x :=
  let ⟨z, a, b⟩ := h; ⟨z, b, a⟩
/-- One witness reached from both sides. -/
theorem meets_of_common {R : α → α → Prop} {x y z : α} (h : R x z) (h' : R y z) : Meets R x y := ⟨z, h, h'⟩
structure Laws (op : α → α → α) (e : α) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left : ∀ a, op e a = a
  right : ∀ a, op a e = a
theorem laws_and : Laws (· ∧ ·) True := ⟨fun _ _ _ => propext and_assoc, fun _ => true_and _, fun _ => and_true _⟩
end T
""",
    "T/Uses.lean": """
import T.Base
import Mathlib.Order.Minimal
namespace T
variable {α : Type}
/-- Proves `meets_symm` again on its way, under another hypothesis and for another conclusion. -/
theorem rebuilt {R : α → α → Prop} {x y : α} (h : Meets R x y) (p : Prop) (hp : p) : p ∧ Meets R y x ∧ p := by
  have key : Meets R y x := by
    obtain ⟨z, a, b⟩ := h
    exact ⟨z, b, a⟩
  exact ⟨hp, key, hp⟩
/-- The same conclusion from premises of the same form that share no witness. -/
theorem apart {R : α → α → Prop} {x y z w : α} (hR : ∀ a b, R x a → R y b → R y a) (h : R x z) (h' : R y w) :
    Meets R x y ∧ True := by
  have key : Meets R x y := ⟨z, h, hR z w h h'⟩
  exact ⟨key, trivial⟩
/-- Uses two of the three laws, one by pattern matching. -/
theorem partly {op : α → α → α} {e : α} (h : Laws op e) (a : α) : op (op a e) e = a := by
  obtain ⟨as, _, r⟩ := h
  rw [as, r, r]
theorem by_field {op : α → α → α} {e : α} (h : Laws op e) (a : α) : op e a = a := h.left a
theorem whole {op : α → α → α} {e : α} (h : Laws op e) (a : α) : op (op a e) e = a := partly h a
/-- Two proofs with one part in common, for different conclusions and with different premises beside it. -/
theorem first {R : α → α → Prop} (h : ∀ a, Meets R a a → R a a) {a b : α} (hb : R a b) (P : Prop) (hP : P) : P ∧ Meets R a a := by
  have key : R a a ∧ Meets R a a := ⟨h a ⟨b, hb, hb⟩, ⟨a, h a ⟨b, hb, hb⟩, h a ⟨b, hb, hb⟩⟩⟩
  exact ⟨hP, key.2⟩
theorem second {R : α → α → Prop} (h : ∀ a, Meets R a a → R a a) {a b : α} (hb : R a b) : ∃ c, R c a := by
  have key : R a a ∧ Meets R a a := ⟨h a ⟨b, hb, hb⟩, ⟨a, h a ⟨b, hb, hb⟩, h a ⟨b, hb, hb⟩⟩⟩
  exact ⟨a, key.1⟩
/-- A theorem and a consequence of it that states it again. -/
theorem parent {R : α → α → Prop} {x y : α} (h : Meets R x y) (q : Prop) (hq : q) : (Meets R y x ∧ Meets R x y) ∧ q := by
  have key : Meets R y x ∧ Meets R x y := ⟨let ⟨z, a, b⟩ := h; ⟨z, b, a⟩, h⟩
  exact ⟨key, hq⟩
theorem child {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x ∧ Meets R x y := (parent h True trivial).1
theorem from_nothing (i : Fin 0) : False := i.elim0
theorem refuses {n : Nat} (p : Prop) (h : n < 0 ∧ p) : ¬ (p ∧ n = 3 ∧ p) := by
  have key : False := by
    obtain ⟨a, _⟩ := h
    exact Nat.not_lt_zero n (Nat.lt_of_lt_of_le a (Nat.le_refl 0))
  exact fun _ => key
theorem meets_of_eq {x y : Nat} (h : x = y) : Meets Eq x y := ⟨y, h, rfl⟩
/-- `y` is `x` here, so nothing is shown of two numbers. -/
theorem by_let (x : Nat) (p : Prop) (hp : p) :
    let y := x; p ∧ Meets Eq x y ∧ p := by
  intro y
  have key : Meets Eq x y := by
    refine meets_symm ⟨x + 0, ?_, ?_⟩
    · exact (Nat.add_zero x).symm.trans (Nat.add_zero (x + 0)) |>.trans rfl
    · exact (Nat.add_zero x).trans (Nat.zero_add x).symm |>.trans (Nat.zero_add x)
  exact ⟨hp, key, hp⟩
theorem let_one (x : Nat) (R : Nat → Nat → Prop) (p : Prop) (hp : p) :
    let y := x + 1; (∀ a, R a y) → p ∧ Meets R y (y + 1) ∧ p := by
  intro y h
  exact ⟨hp, meets_symm ⟨y, h (y + 1), h y⟩ |> fun k => meets_symm (meets_symm k), hp⟩
theorem let_two (x : Nat) (R : Nat → Nat → Prop) (p : Prop) (hp : p) :
    let y := x + 1; (∀ a, R a y) → Meets R y (y + 1) ∧ p := by
  intro y h
  exact ⟨meets_symm ⟨y, h (y + 1), h y⟩ |> fun k => meets_symm (meets_symm k), hp⟩
theorem empty_case {n : Nat} (h : n < 0) : n = 7 := absurd h (Nat.not_lt_zero n)
theorem handed {p q : Prop} (h : p ∧ q) : q := h.2
/-- `meets_symm` from another theorem, and the same with that theorem used only for show. -/
theorem symm_again {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x := by
  obtain ⟨z, a, b⟩ := h
  exact meets_of_common b a
theorem symm_unproved {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x :=
  (fun _ => sorry) (@meets_of_common α R x y)
theorem symm_for_show {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x :=
  have _h := @meets_of_common α R x y x
  let ⟨z, a, b⟩ := h; ⟨z, b, a⟩
theorem from_sibling (R : Nat → Nat → Prop) (a b : Nat) (h : R a b) : Meets R a a := meets_symm (meets_of_common h h)
theorem from_sibling_again (R : Nat → Nat → Prop) (a b : Nat) (h : R a b) : Meets R a a :=
  meets_symm (meets_symm (meets_symm (meets_of_common h h)))
/-- An order used whole by one step and through its `≤` by another. -/
theorem order_twice {β : Type} [PartialOrder β] {U : β → Prop} {a b : β} (h : Minimal U a) (hb : U b) (hle : b ≤ a) : a ≤ b ∧ U a :=
  ⟨h.2 hb hle, h.1⟩
theorem symm_circular {R : α → α → Prop} {x y : α} (h : Meets R x y) : Meets R y x := meets_symm h
def Lonely (_ : Nat) : Prop := False
structure Never : Prop where
  no : ∀ n : Nat, Lonely n
theorem of_never (h : Never) (n : Nat) : Lonely (n + 1) := h.no _
end T
""",
    "T/Open.lean": """
import T.Base
namespace T
open Cascade
def bounded : Wanted := ⟨∀ R : Nat → Nat → Prop, (∀ a, R a a) → ∀ x y, Meets R x y⟩
theorem needs (h : bounded.statement) (R : Nat → Nat → Prop) (hR : ∀ a, R a a) (x : Nat) : Meets R x (x + 1) := h R hR _ _
theorem denies (h : ¬ bounded.statement) : ∃ x y : Nat, x ≠ y ∨ x = y := ⟨0, 0, Or.inr rfl⟩
def Always : Prop := ∀ R : Nat → Nat → Prop, ∀ x y, Meets R x y
theorem not_always : ¬ Always := fun h => let ⟨_, a, _⟩ := h (fun _ _ => False) 0 0; a
theorem same_as : bounded.statement ↔ ∀ x y : Nat, ∀ R : Nat → Nat → Prop, (∀ a, R a a) → Meets R x y :=
  ⟨fun h x y R hR => h R hR x y, fun h R hR x y => h x y R hR⟩
theorem beyond (h : bounded.statement) : Meets (· = ·) 0 1 := needs h _ (fun _ => rfl) 0
end T
""",
}


class Reasoning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="reasoning-test-")
        root = pathlib.Path(cls.tmp.name)
        src, olean = root / "src", root / "olean"
        cls.env, paths, cls.foundation, _ = finder.lean_setup()
        cls.env["LEAN_PATH"] = os.pathsep.join([str(olean), *paths])
        units = []
        for rel, text in FILES.items():
            for d in (src, olean):
                (d / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(text.lstrip("\n"), encoding="utf-8")
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean / (rel[:-5] + ".olean")), str(src / rel)],
                               env=cls.env, capture_output=True, text=True)
            if p.returncode:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            units.append({"module": rel[:-5].replace("/", "."), "file": rel, "key": text})
        cls.mods, cls.root = [u["module"] for u in units], root
        cls.exe, _ = RE.tool(cls.env, cls.foundation)
        cls.setup = (cls.env, units, [{"file": "T/Old.lean", "why": "stale"}], cls.foundation)
        cls.log = []
        cls.meta = RE.build(root / "out", cls.log.append, cls.setup, root)
        doc = json.loads((root / "out/leads.json").read_text())
        cls.leads = doc["leads"]
        cls.uses = json.loads((root / "out/uses.json").read_text())

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def of(self, kind, *names):
        return [x for x in self.leads if x["kind"] == kind and set(names) <= set(x["names"])]

    def ask(self, kind, name, **more):
        return RE.attempt(self.env, self.exe, [{"kind": kind, "in": name, **more}], self.mods, self.root / "ask")[0]

    def test_a_theorem_proved_again_inside_another_is_found_and_put_back(self):
        (x,) = self.of("proved_inside", "T.rebuilt", "T.meets_symm")
        self.assertEqual(x["trial"]["result"], "kernel")
        old, new = x["trial"]["size"]
        self.assertLess(new, old)
        self.assertIn("T.meets_symm", x["trial"]["newly_cited"])

    def test_premises_of_the_same_form_that_do_not_meet_are_refused(self):
        (x,) = self.of("proved_inside", "T.apart", "T.meets_of_common")
        self.assertEqual(x["trial"]["result"], "refused")
        self.assertIn("no hypotheses here meet the premises together", x["trial"]["why"])

    def test_a_theorem_that_needs_an_element_is_not_offered_where_none_is(self):
        self.assertEqual(self.of("proved_inside", "T.from_nothing"), [])

    def test_a_local_definition_is_read_as_its_value(self):
        self.assertEqual(self.of("fewer_premises", "T.by_let"), [])

    def test_a_part_about_a_local_definition_becomes_a_lemma(self):
        rows = self.of("common_part", "T.let_one", "T.let_two")
        self.assertTrue(rows)
        self.assertEqual({x["trial"]["result"] for x in rows}, {"kernel"})

    def test_a_consequence_is_not_offered_to_its_own_source(self):
        (x,) = self.of("proved_inside", "T.parent", "T.child")
        self.assertEqual(x["trial"]["result"], "circular")

    def test_a_part_two_proofs_share_becomes_a_lemma_both_use(self):
        (x,) = self.of("common_part", "T.first", "T.second")
        self.assertEqual(x["trial"]["result"], "kernel")
        self.assertEqual([u["ok"] for u in x["trial"]["uses"]], [True, True])
        self.assertIn("∧", x["trial"]["lemma"])

    def test_a_lemma_drops_what_the_part_does_not_use(self):
        (x,) = self.of("common_part", "T.first", "T.second")
        self.assertNotIn("∀ (P : Prop)", x["trial"]["lemma"])
        self.assertNotIn("hP", x["trial"]["lemma"])

    def test_the_fields_a_proof_uses_are_seen_through_pattern_matching(self):
        (x,) = self.of("fields_unused", "T.partly")
        self.assertEqual(x["structures"][0]["idle"], ["T.Laws.left"])
        self.assertEqual(self.uses["T.Laws.assoc"], ["T.partly"])
        self.assertEqual(self.uses["T.Laws.left"], ["T.by_field"])
        self.assertFalse(self.of("fields_unused", "T.whole"), "a structure handed on whole says nothing")

    def test_the_weaker_theorem_is_checked(self):
        r = self.ask("premises", "T.partly")
        self.assertTrue(r["ok"], r)
        self.assertNotIn("Laws", r["statement"])
        self.assertEqual(r["premises"][0]["not_used"], ["T.Laws.left"])
        r = self.ask("premises", "T.whole")
        self.assertEqual((r["ok"], r["weaker"]), (True, False))
        self.assertIn("nothing to weaken", r["why"])

    def test_a_field_used_whole_and_in_part_is_one_premise(self):
        r = self.ask("premises", "T.order_twice")
        self.assertEqual((r["ok"], r["weaker"]), (True, True), r)

    def test_suppliers_contradictions_and_a_conclusion_handed_on(self):
        self.assertEqual(self.ask("check", "T.partly")["premises"][0]["for_example"], ["T.laws_and"])
        r = self.ask("check", "T.of_never")
        self.assertEqual((r["premises"][0]["premise"], r["premises"][0]["suppliers"]), ("T.Never", 0))
        self.assertTrue(self.ask("check", "T.empty_case")["vacuous"].startswith("contradictory"))
        self.assertIn("not evidence", self.ask("check", "T.rebuilt")["vacuous"])
        self.assertEqual(self.ask("check", "T.handed")["conclusion_supplied_by"], "h.And.right")

    def test_an_open_statement_and_what_assumes_it(self):
        r = self.ask("route", "T.bounded")
        rows = {x["theorem"]: x for x in r["assumed_by"]}
        self.assertEqual(set(rows), {"T.needs", "T.denies", "T.beyond"})
        self.assertEqual(r["settled_by"], [])
        self.assertTrue(r["statement"].startswith("∀ (R : ℕ → ℕ → Prop)"), r["statement"])
        self.assertEqual([x["theorem"] for x in r["equivalent"]], ["T.same_as"])
        self.assertEqual(rows["T.needs"]["with"], ["∀ (a : ℕ), R a a"])
        self.assertEqual(rows["T.needs"]["used_by"], ["T.beyond"])
        self.assertTrue(rows["T.denies"]["assumes"].startswith("¬"))
        self.assertTrue(rows["T.needs"]["converse_to_prove"].endswith("→ T.bounded.statement"), rows["T.needs"])

    def test_a_refuted_proposal_is_settled(self):
        self.assertEqual(self.ask("route", "T.Always")["settled_by"], [{"theorem": "T.not_always", "with": [], "shows": "it fails", "axioms": []}])
        self.assertIn("neither", self.ask("route", "T.Meets")["why"])

    def test_a_recovery_must_state_the_original_and_not_rest_on_it(self):
        back = lambda new, by, old="T.meets_symm": self.ask("recovers", new, original=old, by=[by])  # noqa: E731
        r = back("T.symm_again", "T.meets_of_common")
        self.assertEqual((r["ok"], r["statement"], r["rests_on_the_original"]), (True, "the same", False))
        r = back("T.symm_unproved", "T.meets_of_common")
        self.assertEqual((r["ok"], r["axioms"]), (False, ["sorryAx"]))
        r = back("T.symm_for_show", "T.meets_of_common")
        self.assertEqual((r["ok"], r["does_not_rest_on"]), (False, ["T.meets_of_common"]))
        r = back("T.from_sibling_again", "T.meets_of_common", "T.from_sibling")
        self.assertEqual((r["ok"], r["also_rests_on_from_the_originals_proof"]), (True, ["T.meets_symm"]))
        r = back("T.symm_circular", "T.meets_of_common")
        self.assertEqual((r["ok"], r["does_not_rest_on"], r["rests_on_the_original"]), (False, ["T.meets_of_common"], True))
        self.assertIn("does not give the statement", back("T.meets_of_common", "T.Meets")["why"])

    def test_what_was_read_and_what_was_not_is_said(self):
        self.assertEqual(self.meta["read"]["modules"], 3)
        self.assertEqual(self.meta["left_out"], [{"file": "T/Old.lean", "why": "stale"}])
        self.assertEqual(self.meta["theorems_left_out"], [])

    def test_a_second_run_reads_nothing_and_says_the_same(self):
        before = (self.root / "out/leads.json").read_bytes()
        log = []
        RE.build(self.root / "out", log.append, self.setup, self.root)
        self.assertIn("; 0 to read", log[0])
        self.assertEqual((self.root / "out/leads.json").read_bytes(), before)


if __name__ == "__main__":
    unittest.main(verbosity=2)
