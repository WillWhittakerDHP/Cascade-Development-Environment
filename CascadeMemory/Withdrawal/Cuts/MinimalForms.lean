import CascadeMemory.Withdrawal.Cuts.Composition

/-!
# When minimal withdrawals compose

The minimal withdrawals admitting a reading are the minimal unions of minimal violation sets of the two sides when
matched pairs glue up to violations and every violation set of a side contains a minimal one at the same separator value
and reading (`minSet_admW_of_minimal_below`). With finite violation sets the gluing is also necessary
(`minSet_admW_iff_glueCond`). Gluing on the minimal pairs alone can be too little when violation sets contain no
minimal one (`on_minimal_not_glueCond`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Family.UpperSets.Boundary (minimals)
open Set

variable {XL XR W T U V C : Type*} {σL : XL → T} {qL : XL → U} {vL : XL → Set C}
  {σR : XR → T} {qR : XR → V} {vR : XR → Set C} {rL : W → XL} {rR : W → XR}

theorem composed_eq_generated_minSet
    (hL : ∀ t u, ∀ A ∈ VS σL qL vL t u, ∃ B ∈ minimals (VS σL qL vL t u), B ⊆ A)
    (hR : ∀ t v, ∀ A ∈ VS σR qR vR t v, ∃ B ∈ minimals (VS σR qR vR t v), B ⊆ A) (u : U) (v : V) :
    {D | Composed σL qL vL σR qR vR u v D} =
      Generated {D | ∃ t, ∃ A ∈ minimals (VS σL qL vL t u), ∃ B ∈ minimals (VS σR qR vR t v), A ∪ B = D} := by
  rw [composed_eq_generated]
  exact generated_comb (· ∪ ·) (fun _ _ _ _ h h' => union_subset_union h h') _ _ (hL · u) (hR · v)

theorem minSet_admW_of_minimal_below (hσ : ∀ w, σL (rL w) = σR (rR w))
    (hg : GlueCond σL qL vL σR qR vR rL rR)
    (hL : ∀ t u, ∀ A ∈ VS σL qL vL t u, ∃ B ∈ minimals (VS σL qL vL t u), B ⊆ A)
    (hR : ∀ t v, ∀ A ∈ VS σR qR vR t v, ∃ B ∈ minimals (VS σR qR vR t v), B ⊆ A) (u : U) (v : V) :
    minimals {D | AdmW qL vL qR vR rL rR u v D} =
      minimals {D | ∃ t, ∃ A ∈ minimals (VS σL qL vL t u), ∃ B ∈ minimals (VS σR qR vR t v), A ∪ B = D} := by
  simp only [admW_iff_composed σL qL vL σR qR vR rL rR hσ hg]
  rw [composed_eq_generated_minSet hL hR, minSet_generated]

theorem minSet_admW_iff_glueCond (hσ : ∀ w, σL (rL w) = σR (rR w))
    (hfL : ∀ x, (vL x).Finite) (hfR : ∀ y, (vR y).Finite) :
    (∀ u v, minimals {D | AdmW qL vL qR vR rL rR u v D} =
      minimals {D | ∃ t, ∃ A ∈ minimals (VS σL qL vL t u), ∃ B ∈ minimals (VS σR qR vR t v), A ∪ B = D}) ↔
      GlueCond σL qL vL σR qR vR rL rR := by
  refine ⟨fun h => (complete_iff_glueCond σL qL vL σR qR vR rL rR).1 ?_, fun hg u v =>
    minSet_admW_of_minimal_below hσ hg
      (fun _ _ _ h => exists_minSet_subset h (by obtain ⟨x, -, -, rfl⟩ := h; exact hfL x))
      (fun _ _ _ h => exists_minSet_subset h (by obtain ⟨x, -, -, rfl⟩ := h; exact hfR x)) u v⟩
  rintro u v D ⟨t, ⟨x, hx, hu, hxD⟩, ⟨y, hy, hv, hyD⟩⟩
  obtain ⟨A, hA, hAx⟩ := exists_minSet_subset (F := VS σL qL vL t u) ⟨x, hx, hu, rfl⟩ (hfL x)
  obtain ⟨B, hB, hBy⟩ := exists_minSet_subset (F := VS σR qR vR t v) ⟨y, hy, hv, rfl⟩ (hfR y)
  obtain ⟨E, hE, hEA⟩ := exists_minSet_subset
    (F := {D | ∃ t, ∃ A ∈ minimals (VS σL qL vL t u), ∃ B ∈ minimals (VS σR qR vR t v), A ∪ B = D})
    ⟨t, A, hA, B, hB, rfl⟩ (((hfL x).subset hAx).union ((hfR y).subset hBy))
  rw [← h] at hE
  obtain ⟨w, h1, h2, h3⟩ := hE.1
  exact ⟨w, h1, h2, h3.trans (hEA.trans (union_subset (hAx.trans hxD) (hBy.trans hyD)))⟩

theorem on_minimal_not_glueCond :
    let k {X : Type} : X → Unit := fun _ => ()
    let v : Unit → Set ℕ := fun _ => ∅
    (∀ x y, k x = k y → Ici x ∈ minimals (VS k k Ici (k x) (k x)) → v y ∈ minimals (VS k k v (k y) (k y)) →
      ∃ w : Empty, k (w.elim : ℕ) = k x ∧ k (w.elim : Unit) = k y ∧ Ici (w.elim : ℕ) ∪ v w.elim ⊆ Ici x ∪ v y) ∧
      ¬ GlueCond k k Ici k k v (Empty.elim : Empty → ℕ) (Empty.elim : Empty → Unit) := by
  intro k v
  refine ⟨fun x _ _ hx _ => ?_, fun h => (h 0 () rfl).choose.elim⟩
  have h : VS (k (X := ℕ)) k Ici () () = {A | ∃ n, Ici n = A} := by ext A; simp [VS, k]
  have : Ici x ∈ minimals {A : Set ℕ | ∃ n, Ici n = A} := h ▸ hx
  exact absurd this (tails_no_minimal.1 ▸ notMem_empty _)

end Cascade.Withdrawal.Cuts.Composition
