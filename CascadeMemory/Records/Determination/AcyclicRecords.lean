import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# When records that agree on their overlaps come from one law

Tables on finitely many sets of binary parts, and their agreement on every overlap (`CompatibleTables`).  Agreement on
the overlaps is always enough for a common nonnegative law exactly when the recorded sets have the running intersection
property in some order (`compatible_records_extend_iff`).  This is the case of rational tables of
`Form.Glue.Windows.AcyclicWindows.weightsGlue_univ_iff`.  If negative weights are allowed in the law, agreement is
enough for any recorded sets (`Form.Glue.Windows.WeightedReports.weightsGlue_univ_of_addCommGroup`).

`Cascade.Records.Determination.compatible_records_extend_iff` is the case of rational weights, here of any total, and
binary parts of Vorob'ev's theorem on probability distributions (SRC-0248, Theorem 4.2, not read; as reported by
SRC-0186, arXiv 2009.09488v1, p. 35, Theorem 5).  His condition is a different one, there called regularity, and is
equivalent to the order (Corollary 2 there, p. 33, with Theorem 2, p. 24).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Form.Glue.Windows
open JoinDependency (RunningIntersection resSub)
open WeightedReports (mapDomain_apply_of_fintype MarginalsAgree WeightsGlue)
open scoped NNRat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of a table on `R` that concerns `R ∩ R'`: the weight of the entries agreeing with `ω` there. -/
def overlapMarginal {R : Finset ι} (R' : Finset ι) (m : (R → Bool) → ℚ) (ω : ι → Bool) : ℚ :=
  ∑ v : R → Bool, if ∀ i : R, (i : ι) ∈ R' → v i = ω i then m v else 0

/-- Nonnegative tables on the recorded sets that agree on every overlap. -/
def CompatibleTables (R : κ → Finset ι) (m : ∀ j, (R j → Bool) → ℚ) : Prop :=
  (∀ j v, 0 ≤ m j v) ∧ ∀ j k ω, overlapMarginal (R k) (m j) ω = overlapMarginal (R j) (m k) ω

theorem compatible_records_extend_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Finite κ] (R : κ → Finset ι) :
    (∀ m : ∀ j, (R j → Bool) → ℚ, CompatibleTables R m →
      ∃ μ : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) ∧ ∀ j, record μ (R j) = m j) ↔
      ∃ (n : ℕ) (σ : Fin n ≃ κ), RunningIntersection fun k => (R (σ k) : Set ι) := by
  let U : κ → Set ι := fun j => R j
  let V : ι → Type := fun _ => Bool
  refine .trans ?_ (AcyclicWindows.weightsGlue_univ_iff (V := V) (U := U) (M := ℚ≥0))
  -- the same weights as tables of nonnegative rationals and as finitely supported functions
  have cast_ite (p : Prop) [Decidable p] (x : ℚ≥0) :
      (if p then (x : ℚ) else 0) = ((if p then x else 0 : ℚ≥0) : ℚ) := by
    split <;> simp
  have law (W : (ι → Bool) →₀ ℚ≥0) (j : κ) (v : R j → Bool) :
      record (fun ω => (W ω : ℚ)) (R j) v = (W.mapDomain (JoinDependency.res (V := V) (U j)) v : ℚ≥0) := by
    rw [record_apply, mapDomain_apply_of_fintype, NNRat.cast_sum]
    exact Finset.sum_congr rfl fun ω _ => cast_ite _ _
  have marginal (w : ∀ j, (R j → Bool) →₀ ℚ≥0) j k {A : Set ι} (h : A ⊆ U j) (hA : ∀ p ∈ U j, p ∈ A ↔ p ∈ U k)
      (ω : ι → Bool) : overlapMarginal (R k) (fun v => (w j v : ℚ)) ω =
        ((w j).mapDomain (resSub (V := V) h) (JoinDependency.res (V := V) A ω) : ℚ≥0) := by
    classical
    rw [mapDomain_apply_of_fintype, NNRat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => (if_congr ?_ rfl rfl).trans (cast_ite _ _)
    exact ⟨fun h' => funext fun p => h' ⟨p, h p.2⟩ ((hA p (h p.2)).1 p.2),
      fun h' p hp => congrFun h' ⟨p, (hA p p.2).2 hp⟩⟩
  have left (w : ∀ j, (R j → Bool) →₀ ℚ≥0) j k :=
    marginal w j k (Set.inter_subset_left : U j ∩ U k ⊆ U j) fun _ hp => and_iff_right hp
  have right (w : ∀ j, (R j → Bool) →₀ ℚ≥0) j k :=
    marginal w k j (Set.inter_subset_right : U j ∩ U k ⊆ U k) fun _ hp => and_iff_left hp
  have ext {A : Set ι} (y : A → Bool) : ∃ ω, JoinDependency.res (V := V) A ω = y := by
    classical
    exact ⟨fun p => if h : p ∈ A then y ⟨p, h⟩ else false, funext fun p => dite_eq_left p.2⟩
  constructor
  · intro h w _ hc
    obtain ⟨μ, h0, hμ⟩ := h (fun j v => w j v) ⟨fun j v => (w j v).2, fun j k ω => by
      rw [left, right, hc j k]⟩
    refine ⟨Finsupp.equivFunOnFinite.symm fun ω => ⟨μ ω, h0 ω⟩, Set.subset_univ _, fun j => ?_⟩
    ext v
    exact (law _ j v).symm.trans (congrFun (hμ j) v)
  · intro h m ⟨h0, hc⟩
    let w j : (R j → Bool) →₀ ℚ≥0 := Finsupp.equivFunOnFinite.symm fun v => ⟨m j v, h0 j v⟩
    obtain ⟨W, -, hW⟩ := h w (fun j v _ => (ext v).imp fun _ => .intro trivial) fun j k => by
      ext y
      obtain ⟨ω, rfl⟩ := ext y
      rw [← left w, ← right w]
      exact hc j k ω
    exact ⟨fun ω => W ω, fun ω => (W ω).2, fun j => funext fun v => (law W j v).trans (by rw [hW j]; rfl)⟩

end Cascade.Records.Determination
