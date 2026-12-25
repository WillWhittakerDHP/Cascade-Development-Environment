import CascadeMemory.Records.Determination.AdmissibleConfigurations
import CascadeMemory.Records.Determination.OverlapCycles
import CascadeMemory.Records.Determination.Routes

/-!
# Two overlapping records

For binary parts `X ⊕ S ⊕ Y` the slice condition on a question is determination by the two records `X ∪ S` and `S ∪ Y`
(`split_iff_sideRecords_determine`), and for a question monotone in each slice it can be read slice by slice from the
minimal routes (`split_iff_routes`).  On any finite `X × S × Y` it holds exactly when some function of the two marginals
gives the weight of the question under every nonnegative law (`split_iff_exists_composition`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset
open Reliability (SplitCondition swap_witness xsMarg syMarg mass split_iff_records_determine_mass)

section Binary

variable {X S Y : Type*} [Fintype X] [Fintype S] [Fintype Y] [DecidableEq X] [DecidableEq S]
  [DecidableEq Y]

/-- The two records `X ∪ S` and `S ∪ Y`. -/
def sideRecords : Fin 2 → Finset (X ⊕ S ⊕ Y) :=
  ![univ.filter fun i => ∀ y, i ≠ .inr (.inr y), univ.filter fun i => ∀ x, i ≠ .inl x]

theorem split_iff_sideRecords_determine (Q : (X ⊕ S ⊕ Y → Bool) → Bool) :
    SplitCondition (fun (x : X → Bool) (s : S → Bool) (y : Y → Bool) => Q (Sum.elim x (Sum.elim s y))) ↔
      RecordsDetermineOn Set.univ sideRecords Q := by
  classical
  rw [recordsDetermine_iff_decomp]
  constructor
  · intro h
    let sl : (X ⊕ S ⊕ Y → Bool) → S → Bool := fun ω i => ω (.inr (.inl i))
    let A : (S → Bool) → Prop := fun s => ∀ (x : X → Bool) (y y' : Y → Bool),
      Q (Sum.elim x (Sum.elim s y)) = Q (Sum.elim x (Sum.elim s y'))
    have hω : ∀ ω : X ⊕ S ⊕ Y → Bool,
        ω = Sum.elim (ω ∘ .inl) (Sum.elim (sl ω) (ω ∘ .inr ∘ .inr)) := by
      intro ω; funext i; rcases i with i | i | i <;> rfl
    refine ⟨![fun ω => if A (sl ω) then
        qv Q (Sum.elim (ω ∘ .inl) (Sum.elim (sl ω) fun _ => false)) else 0,
      fun ω => if A (sl ω) then 0 else
        qv Q (Sum.elim (fun _ => false) (Sum.elim (sl ω) (ω ∘ .inr ∘ .inr)))], ?_, ?_⟩
    · intro j ω ω' hj
      fin_cases j
      · have h1 : ω ∘ .inl = ω' ∘ (.inl : X → X ⊕ S ⊕ Y) :=
          funext fun i => hj _ (by simp [sideRecords])
        have h2 : sl ω = sl ω' := funext fun i => hj _ (by simp [sideRecords])
        simp [h1, h2]
      · have h1 : ω ∘ .inr ∘ .inr = ω' ∘ (.inr ∘ .inr : Y → X ⊕ S ⊕ Y) :=
          funext fun i => hj _ (by simp [sideRecords])
        have h2 : sl ω = sl ω' := funext fun i => hj _ (by simp [sideRecords])
        simp [h1, h2]
    · intro ω
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hA : A (sl ω)
      · rw [if_pos hA, if_pos hA, add_zero]
        conv_lhs => rw [hω ω]
        simp only [qv, hA (ω ∘ .inl) (ω ∘ .inr ∘ .inr) (fun _ => false)]
      · rw [if_neg hA, if_neg hA, zero_add]
        conv_lhs => rw [hω ω]
        simp only [qv, ((h (sl ω)).resolve_right hA) (ω ∘ .inl) (fun _ => false) (ω ∘ .inr ∘ .inr)]
  · rintro ⟨f, hf, hQ⟩ s
    by_contra hn
    simp only [not_or, not_forall] at hn
    obtain ⟨⟨x, x', y, hx⟩, ⟨x0, y1, y2, hy⟩⟩ := hn
    obtain ⟨a, b, c, d, hne⟩ := swap_witness
      (fun (x : X → Bool) (s : S → Bool) (y : Y → Bool) => Q (Sum.elim x (Sum.elim s y))) s hx hy
    apply hne
    have h0 : ∀ x y y', f 0 (Sum.elim x (Sum.elim s y)) = f 0 (Sum.elim x (Sum.elim s y')) :=
      fun x y y' => hf 0 fun i hi => by
        rcases i with i | i | i <;> simp [sideRecords] at hi ⊢
    have h1 : ∀ x x' y, f 1 (Sum.elim x (Sum.elim s y)) = f 1 (Sum.elim x' (Sum.elim s y)) :=
      fun x x' y => hf 1 fun i hi => by
        rcases i with i | i | i <;> simp [sideRecords] at hi ⊢
    have key := fun x y => hQ (Sum.elim x (Sum.elim s y))
    simp only [Fin.sum_univ_two, qv_eq] at key
    have : ((Q (Sum.elim a (Sum.elim s c))).toNat + (Q (Sum.elim b (Sum.elim s d))).toNat : ℚ) =
        (Q (Sum.elim a (Sum.elim s d))).toNat + (Q (Sum.elim b (Sum.elim s c))).toNat := by
      rw [key, key, key, key, h0 a c d, h0 b c d, h1 a b c, h1 a b d]; ring
    exact_mod_cast this

omit [Fintype S] [DecidableEq S] in
theorem split_iff_routes (Q : (X → Bool) → (S → Bool) → (Y → Bool) → Bool)
    (hQ : ∀ s, Monotone fun ω : X ⊕ Y → Bool => Q (ω ∘ .inl) s (ω ∘ .inr)) :
    SplitCondition Q ↔ ∀ s,
      (∀ M : Finset (X ⊕ Y), Minimal (fun M => Q (ind M ∘ .inl) s (ind M ∘ .inr) = true) M →
        ∀ i ∈ M, i.isRight) ∨
      (∀ M : Finset (X ⊕ Y), Minimal (fun M => Q (ind M ∘ .inl) s (ind M ∘ .inr) = true) M →
        ∀ i ∈ M, i.isLeft) := by
  have hq : ∀ (q : (X ⊕ Y → Bool) → Bool) ω ω', qv q ω = qv q ω' ↔ q ω = q ω' := fun q ω ω' => by
    unfold qv; cases q ω <;> cases q ω' <;> simp
  refine forall_congr' fun s => or_congr ?_ ?_
  · have h := dependsOn_iff_routes _ (hQ s) (univ.filter fun i => i.isRight)
    simp only [subset_iff, mem_filter, mem_univ, true_and] at h
    rw [← h]
    constructor
    · intro h ω ω' hω
      rw [hq]
      have : ω ∘ Sum.inr = ω' ∘ (Sum.inr : Y → X ⊕ Y) := funext fun i => hω _ (by simp)
      simp only [this]; exact h _ _ _
    · intro h x x' y
      have := (hq _ _ _).1 (h (x := Sum.elim x y) (y := Sum.elim x' y) fun i hi => by
        rcases i with i | i <;> simp at hi ⊢)
      simpa using this
  · have h := dependsOn_iff_routes _ (hQ s) (univ.filter fun i => i.isLeft)
    simp only [subset_iff, mem_filter, mem_univ, true_and] at h
    rw [← h]
    constructor
    · intro h ω ω' hω
      rw [hq]
      have : ω ∘ Sum.inl = ω' ∘ (Sum.inl : X → X ⊕ Y) := funext fun i => hω _ (by simp)
      simp only [this]; exact h _ _ _
    · intro h x y y'
      have := (hq _ _ _).1 (h (x := Sum.elim x y) (y := Sum.elim x y') fun i hi => by
        rcases i with i | i <;> simp at hi ⊢)
      simpa using this

end Binary

section Composition

variable {X S Y : Type*} [Fintype X] [Fintype S] [Fintype Y]

theorem split_iff_exists_composition [DecidableEq X] [DecidableEq S] [DecidableEq Y]
    (Q : X → S → Y → Bool) :
    SplitCondition Q ↔ ∃ F : (X → S → ℚ) → (S → Y → ℚ) → ℚ,
      ∀ μ : X → S → Y → ℚ, (∀ x s y, 0 ≤ μ x s y) → mass Q μ = F (xsMarg μ) (syMarg μ) := by
  classical
  rw [split_iff_records_determine_mass]
  constructor
  · intro h
    refine ⟨fun a b => if h : ∃ μ : X → S → Y → ℚ, (∀ x s y, 0 ≤ μ x s y) ∧ xsMarg μ = a ∧
      syMarg μ = b then mass Q h.choose else 0, fun μ hμ => ?_⟩
    have he : ∃ ν : X → S → Y → ℚ, (∀ x s y, 0 ≤ ν x s y) ∧ xsMarg ν = xsMarg μ ∧
      syMarg ν = syMarg μ := ⟨μ, hμ, rfl, rfl⟩
    beta_reduce
    rw [dif_pos he]
    exact h _ _ hμ he.choose_spec.1 he.choose_spec.2.1.symm he.choose_spec.2.2.symm
  · rintro ⟨F, hF⟩ μ ν hμ hν h1 h2
    rw [hF μ hμ, hF ν hν, h1, h2]

end Composition

end Cascade.Records.Determination
