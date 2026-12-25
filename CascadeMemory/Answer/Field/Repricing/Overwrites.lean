import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# Sequences of overwrites, and repricing several reports together

* `overwrite_overwrite`: two overwrites in turn are one overwrite.
* `equiv_ordConnected`: with finitely many explanations, each `~ᵢ` class is order-convex (from `F_update_interval`).
* `two_coord_difference_separates_now`: two price lists whose prices are interchangeable at neither of two reports and
  whose present fields differ.
* `Diag_not_interval`: repricing two reports together, the prices that give a fixed field need not form an interval.

All prices above the finite cost of an explanation that rejects nothing are `~ᵢ`, by `Field.F_update_threshold`.
`Field.card_lt_of_separating` and `Examples.SharpSeparation.agree` hold for overwrites with any prices, and
`Examples.SharpSeparation.separate` attains the bound `card ι - 1` by writing price `0`.  So the bound and its sharpness
hold also when the only instruction is to withdraw reports.
-/

namespace Cascade.Answer.Field.Repricing.Overwrites

open Finset Function Repricing

variable {ι E α : Type*} [DecidableEq ι]

lemma overwrite_overwrite (S T : Finset ι) (u v w : ι → ℕ∞) :
    T.piecewise v (S.piecewise u w) = (S ∪ T).piecewise (T.piecewise v u) w := by
  funext j
  by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp [Finset.piecewise, hT, hS]

/-- Apply a list of overwrite instructions in order. -/
def run : List (Finset ι × (ι → ℕ∞)) → (ι → ℕ∞) → (ι → ℕ∞)
  | [], w => w
  | (S, v) :: l, w => run l (S.piecewise v w)

theorem equiv_ordConnected [Fintype E] (P : Repricing.Field ι E α) (i : ι) {a b c : ℕ∞}
    (hab : a ≤ b) (hbc : b ≤ c) (h : P.Equiv i a c) : P.Equiv i a b :=
  fun w => (P.F_update_interval w i hab hbc (h w)).symm

theorem two_coord_difference_separates_now :
    (∀ i, ¬ (Examples.SharpSeparation.P 1).Equiv i 0 2) ∧
      (Examples.SharpSeparation.P 1).F (fun _ => 0) ≠ (Examples.SharpSeparation.P 1).F (fun _ => 2) := by
  constructor
  · intro i h
    have := h fun _ => 0
    rw [Examples.SharpSeparation.F_eq, Examples.SharpSeparation.F_eq] at this
    have := congrArg (fun s : Set Bool => true ∈ s) this
    revert this
    fin_cases i <;> simp [Function.update]
  · rw [Examples.SharpSeparation.F_eq, Examples.SharpSeparation.F_eq]
    intro h
    have := congrArg (fun s : Set Bool => true ∈ s) h
    simp at this

/-! ## Two reports at one common price

Explanations (`Fin 3`): `0` rejects both reports, cost 0, answer `true`;
`1` rejects nothing, cost 5, answer `true`; `2` rejects report `0`, cost 2, answer `false`.
Setting both prices to `t`: the field is `{true}` at `t = 1` and `t = 4` but contains `false`
at `t = 2`. -/

def Diag : Repricing.Field (Fin 2) (Fin 3) Bool where
  c := ![0, 5, 2]
  D := ![univ, ∅, {0}]
  q := ![true, true, false]

lemma Diag_K (t : ℕ∞) :
    Diag.K (fun _ => t) 0 = t + t ∧ Diag.K (fun _ => t) 1 = 5 ∧
      Diag.K (fun _ => t) 2 = 2 + t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Field.K, Diag, two_mul]

theorem Diag_false_mem_two : false ∈ Diag.F (fun _ => (2 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 2
  refine ⟨2, ⟨?_, fun f => ?_⟩, rfl⟩
  · change Diag.K _ 2 < ⊤; rw [h2]; decide
  · fin_cases f
    · simp only [Fin.zero_eta, h0, h2]; decide
    · simp only [Fin.mk_one, h1, h2]; decide
    · exact le_rfl

theorem Diag_false_not_mem (t : ℕ∞) (ht : t = 1 ∨ t = 4) :
    false ∉ Diag.F (fun _ => t) := by
  rintro ⟨e, ⟨-, hmin⟩, he⟩
  obtain ⟨h0, h1, h2⟩ := Diag_K t
  fin_cases e
  · simp [Diag] at he
  · simp [Diag] at he
  · rcases ht with rfl | rfl
    · have := hmin 0; simp only [Fin.reduceFinMk, h0, h2] at this; revert this; decide
    · have := hmin 1; simp only [Fin.reduceFinMk, h1, h2] at this; revert this; decide

theorem Diag_not_interval :
    Diag.F (fun _ => (1 : ℕ∞)) ≠ Diag.F (fun _ => (2 : ℕ∞)) ∧
      Diag.F (fun _ => (2 : ℕ∞)) ≠ Diag.F (fun _ => (4 : ℕ∞)) := by
  constructor
  · intro h; exact Diag_false_not_mem 1 (Or.inl rfl) (h ▸ Diag_false_mem_two)
  · intro h; exact Diag_false_not_mem 4 (Or.inr rfl) (h.symm ▸ Diag_false_mem_two)

lemma Diag_true_mem_one : true ∈ Diag.F (fun _ => (1 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 1
  refine ⟨0, ⟨?_, fun f => ?_⟩, rfl⟩
  · change Diag.K _ 0 < ⊤; rw [h0]; decide
  · fin_cases f
    · exact le_rfl
    · simp only [Fin.mk_one, h0, h1]; decide
    · simp only [Fin.reduceFinMk, h0, h2]; decide

lemma Diag_true_mem_four : true ∈ Diag.F (fun _ => (4 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 4
  refine ⟨1, ⟨?_, fun f => ?_⟩, rfl⟩
  · change Diag.K _ 1 < ⊤; rw [h1]; decide
  · fin_cases f
    · simp only [Fin.zero_eta, h0, h1]; decide
    · exact le_rfl
    · simp only [Fin.reduceFinMk, h1, h2]; decide

theorem Diag_one_eq_four : Diag.F (fun _ => (1 : ℕ∞)) = Diag.F (fun _ => (4 : ℕ∞)) := by
  ext x
  cases x
  · exact iff_of_false (Diag_false_not_mem 1 (Or.inl rfl)) (Diag_false_not_mem 4 (Or.inr rfl))
  · exact iff_of_true Diag_true_mem_one Diag_true_mem_four

end Cascade.Answer.Field.Repricing.Overwrites
