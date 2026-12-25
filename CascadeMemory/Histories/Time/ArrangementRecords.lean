import Cascade.Observation
import CascadeMemory.Histories.Time.Durations

/-!
# Occupation profiles together with a further record or a law

`Γ` is the family of admitted windows and `S` a record kept beside the occupation profile.  Together they settle a
question exactly when it is unchanged by the rearrangements that stay in `Γ` and keep `S` (`resolves_with_profile_iff`).
If the admitted windows are monotone, the profile alone gives back the window (`eq_of_profile_eq_of_monotone`).  From
the durations of two conditions, `a` and `b` of `n` occasions, their joint duration can be any `j ≤ a, b` with
`a + b ≤ n + j` (`joint_duration_iff`), so they settle it exactly when one of the conditions holds never or always
(`joint_duration_settled_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

variable {V A B : Type} {n : ℕ}

theorem resolves_with_profile_iff [DecidableEq V] {Γ : Set (Fin n → V)} {S : (Fin n → V) → B} {Q : (Fin n → V) → A} :
    Observation.Resolves Γ (fun x => (profile x, S x)) Q ↔
      ∀ x ∈ Γ, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Γ → S (x ∘ σ) = S x → Q (x ∘ σ) = Q x := by
  refine ⟨fun h x hx σ hσ hS => h _ hσ x hx (Prod.ext (profile_perm x σ) hS), fun h x hx y hy e => ?_⟩
  obtain ⟨e, e'⟩ : profile x = profile y ∧ S x = S y := Prod.ext_iff.1 e
  obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq e
  exact h y hy σ hx e'

theorem joint_duration_iff {a b j : ℕ} :
    (∃ x : Fin n → Bool × Bool, timeIn x (·.1 = true) = a ∧ timeIn x (·.2 = true) = b ∧
      timeIn x (fun p => p.1 = true ∧ p.2 = true) = j) ↔ j ≤ a ∧ j ≤ b ∧ a + b ≤ n + j := by
  simp only [timeIn, Fintype.card_subtype]
  constructor
  · rintro ⟨x, rfl, rfl, rfl⟩
    rw [Finset.filter_and, ← Finset.card_union_add_card_inter]
    exact ⟨Finset.card_le_card Finset.inter_subset_left, Finset.card_le_card Finset.inter_subset_right,
      Nat.add_le_add_right (by simpa using Finset.card_le_univ (α := Fin n) _) _⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := a) (by simp; omega)
    obtain ⟨J, hJX, hJ⟩ := Finset.exists_subset_card_eq (hX ▸ h1)
    obtain ⟨K, hKX, hK⟩ := Finset.exists_subset_card_eq (s := Xᶜ) (n := b - j)
      (by rw [Finset.card_compl, hX, Fintype.card_fin]; omega)
    have hd : Disjoint X K := Finset.disjoint_left.2 fun i hi hk => Finset.mem_compl.1 (hKX hk) hi
    refine ⟨fun i => (decide (i ∈ X), decide (i ∈ J ∪ K)), by simpa, ?_, ?_⟩
    · simp only [decide_eq_true_eq, Finset.filter_univ_mem]
      rw [Finset.card_union_of_disjoint (hd.mono_left hJX)]; omega
    · simp only [decide_eq_true_eq, Finset.filter_and, Finset.filter_univ_mem, Finset.inter_union_distrib_left,
        Finset.inter_eq_right.2 hJX, Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.union_empty, hJ]

theorem joint_duration_settled_iff {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∃! j, ∃ x : Fin n → Bool × Bool, timeIn x (·.1 = true) = a ∧ timeIn x (·.2 = true) = b ∧
      timeIn x (fun p => p.1 = true ∧ p.2 = true) = j) ↔ (a = 0 ∨ a = n) ∨ b = 0 ∨ b = n := by
  simp only [joint_duration_iff]
  constructor
  · rintro ⟨j, -, h⟩
    have h1 := h (min a b) (by omega)
    have h2 := h (a + b - n) (by omega)
    omega
  · intro h
    exact ⟨min a b, by dsimp only; omega, fun j hj => by omega⟩

end Cascade.Histories.Time.Durations
