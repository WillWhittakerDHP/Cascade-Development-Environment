import CascadeMemory.RankedRuns.Field.PricedReadings
import CascadeMemory.RankedRuns.ChangeVersusError.Diagnosis

/-!
# Diagnoses when reports can be read in other ways or share faults

Under a law that prices a step only by whether it is a change, an explanation that reads each report as declared or
in one of several other ways, each with its price, and all of whose readings are true of its run, costs the weight of
its changed steps and its departures from the declared readings (`readingsCost_eq_weight`); so least cost is least
weight among such explanations (`readingsCost_le_iff_weight_le`). A price on sets of false reports is the least weight
of a diagnosis, over some components of which any further failure still allows a report to be false, exactly when it is
monotone, subadditive and zero on the empty set (`exists_eq_diagnosisPrice_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Readings

open Finset

section Readings

variable {W J M : Type*} [Fintype J] [Fintype M] {n : ℕ} {c : Law W n} {s : Fin n → ℕ∞}

/-- Price of reading a report as declared (`none`, free) or in the way `m`, at the price `e j m`; `holds j k` is the
set of runs on which that reading is true. -/
noncomputable def modePrice (holds : J → Option M → Set (Run W n)) (e : J → M → ℕ∞) (j : J) (k : Option M)
    (h : Run W n) : ℕ∞ :=
  open Classical in if h ∈ holds j k then k.elim 0 (e j) else ⊤

/-- The departures from the declared readings, each with its way, and the changed steps. -/
noncomputable def abnormal (x : Run W n × (J → Option M)) : Finset ((J × M) ⊕ Fin n) :=
  open Classical in ({p | x.2 p.1 = some p.2} : Finset (J × M)).disjSum (Diagnosis.changedSteps x.1)

theorem readingsCost_eq_weight (hc : Diagnosis.ChangeOnly c s) {holds : J → Option M → Set (Run W n)} (e : J → M → ℕ∞)
    {x : Run W n × (J → Option M)} (hx : ∀ j, x.1 ∈ holds j (x.2 j)) :
    readingsCost (stepCost c) (modePrice holds e) x = ∑ a ∈ abnormal x, Sum.elim (fun p => e p.1 p.2) s a := by
  classical
  rw [readingsCost, abnormal, sum_disjSum, Diagnosis.stepCost_eq hc, add_comm]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_filter, Fintype.sum_prod_type, modePrice, hx, if_true]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  cases x.2 j <;> simp

theorem readingsCost_le_iff_weight_le (hc : Diagnosis.ChangeOnly c s) {holds : J → Option M → Set (Run W n)}
    (e : J → M → ℕ∞) {x : Run W n × (J → Option M)} (hx : ∀ j, x.1 ∈ holds j (x.2 j)) :
    (∀ y, readingsCost (stepCost c) (modePrice holds e) x ≤ readingsCost (stepCost c) (modePrice holds e) y) ↔
      ∀ y : Run W n × (J → Option M), (∀ j, y.1 ∈ holds j (y.2 j)) →
        ∑ a ∈ abnormal x, Sum.elim (fun p => e p.1 p.2) s a ≤ ∑ a ∈ abnormal y, Sum.elim (fun p => e p.1 p.2) s a := by
  constructor
  · intro H y hy
    rw [← readingsCost_eq_weight hc e hx, ← readingsCost_eq_weight hc e hy]; exact H y
  · intro H y
    by_cases hy : ∀ j, y.1 ∈ holds j (y.2 j)
    · rw [readingsCost_eq_weight hc e hx, readingsCost_eq_weight hc e hy]; exact H y hy
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      refine le_top.trans_eq (Eq.symm ?_)
      rw [readingsCost, (ENat.sum_eq_top).2 ⟨j, mem_univ j, if_neg hj⟩, add_top]

end Readings

section Components

universe u
variable {J : Type u}

/-- Least weight of a set of failed components under which every report in `S` may be false. -/
noncomputable def diagnosisPrice {K : Type*} (w : K → ℕ∞) (fails : J → Set (Finset K)) (S : Finset J) : ℕ∞ :=
  ⨅ (Δ : Finset K) (_ : ∀ j ∈ S, Δ ∈ fails j), ∑ k ∈ Δ, w k

theorem exists_eq_diagnosisPrice_iff [DecidableEq J] (Φ : Finset J → ℕ∞) :
    (∃ (K : Type u) (w : K → ℕ∞) (fails : J → Set (Finset K)), (∀ j, IsUpperSet (fails j)) ∧
        Φ = diagnosisPrice w fails) ↔
      Monotone Φ ∧ Φ ∅ = 0 ∧ ∀ S T, Φ (S ∪ T) ≤ Φ S + Φ T := by
  classical
  constructor
  · rintro ⟨K, w, fails, hup, rfl⟩
    refine ⟨fun S T h => le_iInf₂ fun Δ hΔ => iInf₂_le Δ fun j hj => hΔ j (h hj), ?_, fun S T => ?_⟩
    · exact nonpos_iff_eq_zero.1 (iInf₂_le_of_le ∅ (by simp) (by simp))
    · simp only [diagnosisPrice, ENat.iInf_add, ENat.add_iInf]
      refine le_iInf₂ fun Δ' hΔ' => le_iInf₂ fun Δ hΔ => iInf₂_le_of_le (Δ ∪ Δ') (fun j hj => ?_) ?_
      · rcases mem_union.1 hj with h | h
        · exact hup j subset_union_left (hΔ j h)
        · exact hup j subset_union_right (hΔ' j h)
      · rw [← sum_union_inter]; exact le_self_add
  · rintro ⟨hm, h0, hsub⟩
    refine ⟨Finset J, Φ, fun j => {Δ | ∃ T ∈ Δ, j ∈ T}, fun j Δ Δ' h ⟨T, hT, hj⟩ => ⟨T, h hT, hj⟩, funext fun S => ?_⟩
    refine le_antisymm (le_iInf₂ fun Δ hΔ => ?_) (iInf₂_le_of_le {S} (fun j hj => ⟨S, by simp, hj⟩) (by simp))
    have key (Δ : Finset (Finset J)) : Φ (Δ.sup id) ≤ ∑ T ∈ Δ, Φ T := by
      induction Δ using Finset.induction_on with
      | empty => simp [h0]
      | insert T Δ hT ih =>
        rw [sup_insert, sum_insert hT]; exact (hsub _ _).trans (add_le_add le_rfl ih)
    exact (hm fun j hj => let ⟨T, hT, hj⟩ := hΔ j hj; mem_sup.2 ⟨T, hT, hj⟩).trans (key Δ)

end Components

end Cascade.RankedRuns.Field.Readings
