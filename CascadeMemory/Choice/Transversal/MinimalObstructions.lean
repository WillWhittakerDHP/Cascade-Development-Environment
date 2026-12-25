import CascadeMemory.Choice.Transversal.BoundaryWitnesses

/-!
# Hitting the minimal obstructions

For a downward-closed issue over a finite family it is enough to break the minimal obstructions that the held tests
leave (`sufficient_union_iff_minimal`).  With finitely many tests the sufficient choices are the transversals of the
minimal sets of breaking tests (`setOf_sufficient_eq_blocker`).  Pairwise disjoint sets of breaking tests bound the size
of a sufficient choice from below, with finitely many tests or not (`card_le_of_disjoint_breakers`).

A choice with `j` added is sufficient exactly when the choice is sufficient on every cell of `j`
(`sufficient_insert_iff_cells`).  A test can break some obstructions and leave another unbroken
(`breaking_some_obstructions_not_sufficient`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open Family.UpperSets.Boundary _root_.Inquiry.Resolution
open Settling (Inseparable cell)
open Function (onFun)

variable {X ι O : Type} {I : Issue X} {t : ι → X → O} {A B J : Set ι} {Γ : Set X}

theorem sufficient_union_iff_minimal (hI : IsLowerSet I) (hΓ : Γ.Finite) :
    Sufficient I t (A ∪ B) Γ ↔ ∀ S, Minimal (Obstruction I t A Γ) S → ∃ i ∈ B, Breaks t i S := by
  rw [sufficient_union_iff hI]
  refine ⟨fun h S hS => h S hS.1, fun h S hS => ?_⟩
  obtain ⟨S₀, hle, hS₀⟩ :=
    (hΓ.finite_subsets.subset fun _ h => h.1 : {S | Obstruction I t A Γ S}.Finite).exists_le_minimal hS
  obtain ⟨i, hi, hb⟩ := h S₀ hS₀
  exact ⟨i, hi, hb.mono hle⟩

/-- The tests that break `S`. -/
def breakers (t : ι → X → O) (S : Set X) : Set ι := {i | Breaks t i S}

theorem setOf_sufficient_eq_blocker [Finite ι] (hI : IsLowerSet I) :
    {J | Sufficient I t J Γ} = blocker (minimals (breakers t '' {S | Obstruction I t ∅ Γ S})) := by
  ext J
  rw [Set.mem_setOf_eq, sufficient_iff_hits' hI]
  constructor
  · rintro h _ ⟨⟨S, hS, rfl⟩, -⟩
    obtain ⟨i, hi, hb⟩ := h S hS
    exact ⟨i, hb, hi⟩
  · intro h S hS
    obtain ⟨m, hm, hle⟩ := exists_minimal_le_of_mem (U := breakers t '' {S | Obstruction I t ∅ Γ S}) ⟨S, hS, rfl⟩
    obtain ⟨i, hi, hJ⟩ := h m hm
    exact ⟨i, hJ, hle hi⟩

theorem card_le_of_disjoint_breakers {κ : Type} (hI : IsLowerSet I) {S : κ → Set X}
    (hS : ∀ k, Obstruction I t ∅ Γ (S k)) (hd : Pairwise (onFun Disjoint fun k => breakers t (S k)))
    (hJ : Sufficient I t J Γ) : ENat.card κ ≤ J.encard := by
  choose f hf hb using fun k => (sufficient_iff_hits' hI).1 hJ (S k) (hS k)
  refine ENat.card_le_card_of_injective (f := fun k => (⟨f k, hf k⟩ : J)) fun k l hkl => ?_
  by_contra hne
  have hkl : f k = f l := congrArg Subtype.val hkl
  exact Set.disjoint_left.1 (hd hne) (hb k) (show Breaks t (f k) (S l) from hkl ▸ hb l)

theorem sufficient_insert_iff_cells {j : ι} :
    Sufficient I t (insert j A) Γ ↔ ∀ o, Sufficient I t A (cell t Γ j o) := by
  have h (x : X) : jointCell t (insert j A) Γ x = jointCell t A (cell t Γ j (t j x)) x := by
    ext y; simp [jointCell, cell, and_assoc]
  constructor
  · rintro hs o x ⟨hx, rfl⟩
    exact h x ▸ hs x hx
  · exact fun hs x hx => h x ▸ hs _ x ⟨hx, rfl⟩

theorem breaking_some_obstructions_not_sufficient :
    let I := mentionSome fun x y : Fin 3 => x = y
    (∀ S ∈ ({Set.univ, {0, 1}, {0, 2}} : Set (Set (Fin 3))), Obstruction I split0 ∅ Set.univ S ∧ Breaks split0 () S) ∧
      Obstruction I split0 Set.univ Set.univ {1, 2} := by
  have key {J : Set Unit} {S : Set (Fin 3)} {a b : Fin 3} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (h : Inseparable split0 J S) : Obstruction (mentionSome fun x y : Fin 3 => x = y) split0 J Set.univ S :=
    ⟨Set.subset_univ _, ⟨a, ha⟩, fun ⟨_, hy⟩ => hab ((hy a ha).trans (hy b hb).symm), h⟩
  refine ⟨?_, key (a := 1) (b := 2) (by simp) (by simp) (by decide) ?_⟩
  · rintro S (rfl | rfl | rfl)
    · exact ⟨key (a := 0) (b := 1) trivial trivial (by decide) fun _ h => h.elim, 0, trivial, 1, trivial, by decide⟩
    · exact ⟨key (a := 0) (b := 1) (by simp) (by simp) (by decide) fun _ h => h.elim, 0, by simp, 1, by simp, by decide⟩
    · exact ⟨key (a := 0) (b := 2) (by simp) (by simp) (by decide) fun _ h => h.elim, 0, by simp, 2, by simp, by decide⟩
  · rintro ⟨⟩ - x (rfl | rfl) y (rfl | rfl) <;> decide

end Cascade.Choice.Transversal
