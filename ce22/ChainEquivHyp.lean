import Cascade.Reference.Search
import ce22.ChainHyp

/-!
# CE-22 (a), continued: the hypothesis one level up, in `Cascade.chain_equiv`

`chain_equiv` (the only direct user of `chain_sound`) carries the same `gs ≠ []`.
1. `chain_equiv_nil_false`: with `gs ≠ []` deleted, `chain_equiv`'s statement is false.
2. `chain_equiv_total`: replacing the read bit `.bit (.aux (gs.length - 1))` by
   `CE22.lastG 0 (unitG o) gs` gives a statement with no non-emptiness hypothesis, proved
   for every `gs` (the cons case by the release's `chain_equiv`, the nil case directly).
-/

namespace CE22
open Cascade Cascade.Chain

def ChainEquivNoHyp : Prop :=
  ∀ (vs : List GV) (dom : GV → List Nat), (∀ j, dom (.aux j) = [0, 1]) →
    ∀ (o : Bool) (P B : G) (gs rest : List G),
    (∀ u ∈ P.vars, ∀ j, u ≠ .aux j) → (∀ g ∈ gs, ∀ u ∈ g.vars, ∀ j, u ≠ .aux j) →
    (∀ c ∈ rest, ∀ u ∈ c.vars, ∀ j, u ≠ .aux j) →
    (∀ w, B.eval w = accB o (unitB o) (gs.map (·.eval w))) → ∀ (k : Nat),
    ((∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧ (∀ c ∈ ansG P B :: rest, c.eval w = true) ∧ w .ans = k) ↔
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧
      (∀ c ∈ ansG P (.bit (.aux (gs.length - 1))) :: (chain o 0 (unitG o) gs ++ rest),
        c.eval w = true) ∧ w .ans = k))

/-- Witness: `vs = []`, `o = false` (so `unitB o = true`), `P = B = .tt`, `gs = rest = []`,
`k = 1`.  The original constraint forces answer `0` (B holds), so `ans = 1` is impossible;
the chain form reads the unconstrained bit `aux 0`, which may be `0`, so `ans = 1` is possible. -/
theorem chain_equiv_nil_false : ¬ ChainEquivNoHyp := by
  intro h
  have := h [] (fun _ => [0, 1]) (fun _ => rfl) false .tt .tt [] []
    (by simp [G.vars]) (by simp) (by simp) (fun w => by simp [accB, unitB, G.eval]) 1
  let w0 : GV → Nat := fun u => match u with | .ans => 1 | _ => 0
  obtain ⟨w, _, hc, hk⟩ := this.mpr ⟨w0, by simp, by
    intro c hc
    simp [chain] at hc
    subst hc
    simp [w0, ansG, G.eval, G.eval_mkAnd, G.eval_mkNot], rfl⟩
  have := hc _ List.mem_cons_self
  simp [ansG, G.eval, G.eval_mkAnd, G.eval_mkNot, hk] at this

/-- Hypothesis-free form: read `lastG 0 (unitG o) gs` instead of `aux (gs.length - 1)`. -/
theorem chain_equiv_total (vs : List GV) (dom : GV → List Nat) (hdomaux : ∀ j, dom (.aux j) = [0, 1])
    (o : Bool) (P B : G) (gs rest : List G)
    (hP : ∀ u ∈ P.vars, ∀ j, u ≠ .aux j) (hgs : ∀ g ∈ gs, ∀ u ∈ g.vars, ∀ j, u ≠ .aux j)
    (hrest : ∀ c ∈ rest, ∀ u ∈ c.vars, ∀ j, u ≠ .aux j)
    (hB : ∀ w, B.eval w = accB o (unitB o) (gs.map (·.eval w))) (k : Nat) :
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧ (∀ c ∈ ansG P B :: rest, c.eval w = true) ∧ w .ans = k) ↔
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧
      (∀ c ∈ ansG P (lastG 0 (unitG o) gs) :: (chain o 0 (unitG o) gs ++ rest),
        c.eval w = true) ∧ w .ans = k) := by
  cases gs with
  | nil =>
    have hBu : ∀ w, B.eval w = (unitG o).eval w := fun w => by
      rw [hB w, eval_unitG]; simp [accB]
    have hA : ∀ w, (ansG P B).eval w = (ansG P (unitG o)).eval w := fun w =>
      ansG_eval_congr w w P B (unitG o) rfl (hBu w) rfl
    simp only [lastG, chain, List.nil_append, List.mem_cons]
    constructor
    · rintro ⟨w, hd, hc, hk⟩
      refine ⟨w, hd, ?_, hk⟩
      rintro c (rfl | hc')
      · rw [← hA]; exact hc _ (Or.inl rfl)
      · exact hc c (Or.inr hc')
    · rintro ⟨w, hd, hc, hk⟩
      refine ⟨w, hd, ?_, hk⟩
      rintro c (rfl | hc')
      · rw [hA]; exact hc _ (Or.inl rfl)
      · exact hc c (Or.inr hc')
  | cons g gs =>
    have e := chain_equiv vs dom hdomaux o P B (g :: gs) rest (by simp) hP hgs hrest hB k
    simpa [lastG] using e

end CE22
