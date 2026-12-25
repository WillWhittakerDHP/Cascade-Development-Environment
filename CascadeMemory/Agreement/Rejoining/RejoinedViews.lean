import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Families that their proper views do not determine

The hull `Form.Splits.LocalHull.H u Γ` of a family `Γ` for windows `u` holds the situations each of whose views on a
window is the view of some member of `Γ`.

* Every triple of bits has all its views on two coordinates realized in the parity family (`Parity.hull_pairs_univ`),
  which excludes `(0,0,1)` (`Parity.t_not_mem`).
* Over `ℕ`, every sequence has all its finite views realized in the family of eventually-false sequences
  (`EventuallyFalse.hull_finite_univ`), and the all-true sequence is not a member (`EventuallyFalse.top_not_mem`).
* The field over the hull can have one more answer than the field over the family (`EventuallyFalse.field_changes`).
-/

namespace Cascade.Agreement.Rejoining
open Cascade.Answer Form.Splits.LocalHull

/-! ## The parity triple -/

namespace Parity

/-- Triples of bits with an even number of `true`. -/
def Γ : Set (Fin 3 → Bool) := {x | (x 0 ^^ x 1 ^^ x 2) = false}

/-- The windows that leave out one coordinate. -/
def pairs (k : Fin 3) : Set (Fin 3) := {i | i ≠ k}

/-- `(0, 0, 1)`. -/
def t : Fin 3 → Bool := fun i => i == 2

theorem t_not_mem : t ∉ Γ := by
  show ¬ ((t 0 ^^ t 1 ^^ t 2) = false)
  decide

theorem hull_pairs_univ : H pairs Γ = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  intro k
  by_cases hx : x ∈ Γ
  · exact ⟨x, hx, fun _ _ => rfl⟩
  · refine ⟨fun i => if i = k then !(x i) else x i, ?_, fun i hi => by simp [show i ≠ k from hi]⟩
    have hx' : (x 0 ^^ x 1 ^^ x 2) = true := by
      have : ¬ (x 0 ^^ x 1 ^^ x 2) = false := hx
      simpa using this
    show ((if (0 : Fin 3) = k then !(x 0) else x 0) ^^ (if (1 : Fin 3) = k then !(x 1) else x 1) ^^
          (if (2 : Fin 3) = k then !(x 2) else x 2)) = false
    revert hx'
    generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
    revert a b c k; decide

end Parity

/-! ## Eventually-false sequences -/

namespace EventuallyFalse

/-- Sequences of bits that are false from some point on. -/
def Γ : Set (ℕ → Bool) := {s | ∃ N, ∀ n, N ≤ n → s n = false}

/-- The all-true sequence. -/
def top : ℕ → Bool := fun _ => true

theorem top_not_mem : top ∉ Γ := by
  rintro ⟨N, h⟩
  exact Bool.noConfusion (h N le_rfl)

theorem hull_finite_univ : H (fun s : Finset ℕ => (s : Set ℕ)) Γ = Set.univ := by
  refine Set.eq_univ_of_forall fun t s => ⟨fun n => if n ∈ s then t n else false, ⟨s.sup id + 1, fun n hn => ?_⟩,
    fun i hi => by simp [Finset.mem_coe.1 hi]⟩
  have : n ∉ s := fun h => by have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  simp [this]

/-- "Is the sequence true everywhere?" -/
noncomputable def allTrue : (ℕ → Bool) → Prop := fun s => ∀ n, s n = true

theorem field_changes :
    Field.Determined Γ allTrue False ∧ Field.Underdetermined (H (fun s : Finset ℕ => (s : Set ℕ)) Γ) allTrue := by
  constructor
  · refine ⟨⟨fun _ => false, 0, fun _ _ => rfl⟩, fun s hs => ?_⟩
    obtain ⟨N, hN⟩ := hs
    exact eq_false fun h => Bool.noConfusion ((h N).symm.trans (hN N le_rfl))
  · rw [hull_finite_univ]
    refine ⟨top, trivial, fun _ => false, trivial, ?_⟩
    have h1 : allTrue top = True := eq_true fun _ => rfl
    have h2 : allTrue (fun _ => false) = False := eq_false fun h => Bool.noConfusion (h 0)
    rw [h1, h2]
    exact fun h => h ▸ trivial

end EventuallyFalse

end Cascade.Agreement.Rejoining
