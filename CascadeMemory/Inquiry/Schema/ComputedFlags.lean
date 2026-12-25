import CascadeMemory.Inquiry.Schema.Ranking
import Cascade.Observation

/-!
# The restating flag, and a schema whose one outcome is a tautology

`restatesFlag` reads, from the computed slices of a schema, the pairs of an outcome and an answer the outcome leaves
possible (`fieldPairs`), and checks with `Cascade.Observation.restatesB` whether outcome and answer determine each
other on them.  When every slice was computed by a sound solver on a `Ready` input, the flag holds exactly when the
schema restates the question on the pairs of an admissible situation and an outcome it predicts (`restates_flag_iff`);
situations that predict no outcome are not counted.

A schema whose only outcome holds in every admissible situation never splits the question (`taut_no_split`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Flags

open _root_.Inquiry Cascade.Observation

/-- The pairs of an outcome and an answer that the outcome's computed slice leaves possible. -/
def fieldPairs (A : Analysis) : List (Nat × Ans) :=
  A.perOutcome.flatMap fun e => ([Ans.yes, .no, .inapplicable].filter fun a => (outPoss e.2).has a).map (e.1, ·)

/-- Whether outcome and answer determine each other on the computed pairs. -/
def restatesFlag (A : Analysis) : Bool := restatesB (fieldPairs A) Prod.fst Prod.snd

theorem restates_flag_iff {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question} {m : Obs} (hr : Ready I q m)
    {b : Option Nat} {base : Poss} (hall : (analyzeObs σ I q m b base).allComputed = true) :
    restatesFlag (analyzeObs σ I q m b base) = true ↔
      Restates {p : World × Nat | Admissible I p.1 ∧ m.Predicts I p.1 p.2} Prod.snd (fun p => answerOf I q p.1) := by
  have mem : ∀ x : Nat × Ans, x ∈ fieldPairs (analyzeObs σ I q m b base) ↔ Field I q m x.2 x.1 := by
    rintro ⟨o, a⟩
    simp only [fieldPairs, analyzeObs, analyze, slices, List.flatMap_map, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨o', ho', a', ⟨_, ha⟩, rfl, rfl⟩
      exact (slices_poss hσ hr hall ho' a').1 ha
    · intro hf
      have ho : o < m.outs.length := by obtain ⟨_, _, _, h, _⟩ := hf; exact h
      exact ⟨o, ho, a, ⟨by cases a <;> simp, (slices_poss hσ hr hall ho a).2 hf⟩, rfl, rfl⟩
  rw [restatesFlag, restatesB_iff, restates_iff, restates_iff]
  constructor
  · rintro h ⟨w, o⟩ ⟨hw, hp⟩ ⟨w', o'⟩ ⟨hw', hp'⟩
    exact h (o, _) ((mem _).2 ⟨w, hw, rfl, hp⟩) (o', _) ((mem _).2 ⟨w', hw', rfl, hp'⟩)
  · rintro h ⟨o, a⟩ hx ⟨o', a'⟩ hx'
    obtain ⟨w, hw, rfl, hp⟩ := (mem _).1 hx
    obtain ⟨w', hw', rfl, hp'⟩ := (mem _).1 hx'
    exact h (w, o) ⟨hw, hp⟩ (w', o') ⟨hw', hp'⟩

theorem taut_no_split {I : Input} {q : Question} {m : Obs} {φ : Fml} (hm : m.outs = [φ])
    (hφ : ∀ W, Admissible I W → fsem I W I.laws [] φ) :
    ¬ ∃ o, Feasible I m o ∧ ∃ a, PossibleAns I q a ∧ ¬ Field I q m a o := by
  rintro ⟨o, ⟨_, _, ho, _⟩, a, ⟨W, hW, ha⟩, hn⟩
  obtain rfl : o = 0 := by simp [hm] at ho; omega
  exact hn ⟨W, hW, ha, by simp [hm], by simpa [Obs.out, hm] using hφ W hW⟩

end Cascade.Inquiry.Schema.Flags
