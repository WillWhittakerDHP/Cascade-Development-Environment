import Mathlib
import Research.UpperSetCertificates

/-!
# Scope of the upper-set certificate theorems (critic-1, B013, review of ndm9ca9t)

Which halves of `UpperSetCertificates` need a finite carrier, for families of `Finset α`.

* `exists_minimal_subset'`, `witness_bound'`: hold for every type `α` (no `Fintype`): the
  subsets of a finite set are finitely many, so minimal members always exist below a member.
* `boundary_subset_of_teaches`: the necessity half of `teaches_iff` holds for every `α`.
* `teaches_suff_fails_nat`: the sufficiency half fails on `Finset ℕ`: `U = ∅` is an upper set
  with empty boundary, yet `univ` is an upper set agreeing with it on the boundary.
  The witness is in `Finset ℕ`, not the `infSets` family of `Set ℕ` cited by the card.
-/

namespace UpperSetCertificatesScope

/-- Minimal members below a member exist for families of finsets over any type. -/
theorem exists_minimal_subset' {α : Type*} (U : Set (Finset α)) {s : Finset α} (hs : s ∈ U) :
    ∃ m, m ⊆ s ∧ Minimal (· ∈ U) m := by
  have hfin : ({t | t ∈ U ∧ t ⊆ s} : Set (Finset α)).Finite :=
    (s.powerset.finite_toSet).subset (fun t ht => Finset.mem_coe.mpr (Finset.mem_powerset.mpr ht.2))
  obtain ⟨m, _, hm2⟩ := hfin.exists_le_minimal (show s ∈ {t | t ∈ U ∧ t ⊆ s} from ⟨hs, le_rfl⟩)
  refine ⟨m, hm2.prop.2, hm2.prop.1, fun t ht htm => ?_⟩
  exact hm2.2 ⟨ht, le_trans htm hm2.prop.2⟩ htm

/-- The witness bound needs no finiteness of the carrier (nor an upper set). -/
theorem witness_bound' {α : Type*} (U : Set (Finset α)) (k : ℕ)
    (hk : ∀ m, Minimal (· ∈ U) m → m.card ≤ k) {s : Finset α} (hs : s ∈ U) :
    ∃ t, t ⊆ s ∧ t ∈ U ∧ t.card ≤ k := by
  obtain ⟨m, hms, hm⟩ := exists_minimal_subset' U hs
  exact ⟨m, hms, hm.prop, hk m hm⟩

/-- Necessity half of `teaches_iff`, for any carrier. -/
theorem boundary_subset_of_teaches {α : Type*} {U : Set (Finset α)} (hU : IsUpperSet U)
    (T : Set (Finset α))
    (h : ∀ V, IsUpperSet V → (∀ K ∈ T, K ∈ U ↔ K ∈ V) → V = U) :
    {K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} ⊆ T := by
  intro K hK
  by_contra hKT
  rcases hK with hm | hM
  · have hV : U \ {K} = U := h (U \ {K}) (by
        intro a b hab ha
        refine ⟨hU hab ha.1, ?_⟩
        rintro rfl
        exact ha.2 (le_antisymm hab (hm.2 ha.1 hab)))
      (fun L hL => ⟨fun hLU => ⟨hLU, fun hLK => hKT (by rw [Set.mem_singleton_iff.mp hLK] at hL; exact hL)⟩,
        fun hLV => hLV.1⟩)
    have : K ∈ U \ {K} := by rw [hV]; exact hm.prop
    exact this.2 rfl
  · have hV : insert K U = U := h (insert K U) (by
        intro a b hab ha
        rcases ha with rfl | ha
        · by_cases hb : b ∈ U
          · exact Or.inr hb
          · exact Or.inl (le_antisymm (hM.2 hb hab) hab)
        · exact Or.inr (hU hab ha))
      (fun L hL => ⟨fun hLU => Or.inr hLU, by
        rintro (rfl | hLU)
        · exact absurd hL hKT
        · exact hLU⟩)
    have : K ∈ U := by rw [← hV]; exact Or.inl rfl
    exact (show Maximal (· ∉ U) K from hM).prop this

/-- No finset of naturals is a maximal one. -/
theorem not_maximal_nat (K : Finset ℕ) : ¬ Maximal (fun _ : Finset ℕ => True) K := by
  intro h
  have hsub : K ⊆ insert (K.sup id + 1) K := Finset.subset_insert _ _
  have := h.2 trivial hsub
  have hmem : K.sup id + 1 ∈ K := this (Finset.mem_insert_self _ _)
  have : K.sup id + 1 ≤ K.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Sufficiency of the boundary fails on an infinite carrier, already for `Finset ℕ`:
`U = ∅` is upper, its boundary is empty, and the upper set `univ` agrees with `U` on it. -/
theorem teaches_suff_fails_nat :
    ∃ U : Set (Finset ℕ), IsUpperSet U ∧
      ({K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} : Set (Finset ℕ)) = ∅ ∧
      ∃ V : Set (Finset ℕ), IsUpperSet V ∧ V ≠ U := by
  refine ⟨∅, isUpperSet_empty, ?_, Set.univ, isUpperSet_univ, ?_⟩
  · ext K
    simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false]
    rintro (h | h)
    · exact (show Minimal (fun _ : Finset ℕ => False) K from h).prop
    · have h' : Maximal (fun _ : Finset ℕ => True) K := by
        refine ⟨trivial, fun y _ hy => ?_⟩
        exact (show Maximal (fun x : Finset ℕ => x ∉ (∅ : Set (Finset ℕ))) K from h).2
          (Set.notMem_empty y) hy
      exact not_maximal_nat K h'
  · intro h
    have : (∅ : Finset ℕ) ∈ (Set.univ : Set (Finset ℕ)) := trivial
    rw [h] at this
    exact this

/-- Hence the `Fintype` hypothesis of `teaches_iff` cannot be dropped (the right-to-left half
fails): with `T = ∅ ⊇ boundary U`, `T` does not single out `U`. -/
theorem teaches_iff_needs_finite :
    ∃ U : Set (Finset ℕ), IsUpperSet U ∧
      ({K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} : Set (Finset ℕ)) ⊆ ∅ ∧
      ¬ (∀ V, IsUpperSet V → (∀ K ∈ (∅ : Set (Finset ℕ)), K ∈ U ↔ K ∈ V) → V = U) := by
  obtain ⟨U, hU, hb, V, hV, hne⟩ := teaches_suff_fails_nat
  exact ⟨U, hU, hb.le, fun h => hne (h V hV (fun K hK => absurd hK (Set.notMem_empty K)))⟩

/-- Exactness of the witness bound (argued in the card's reading, proved here): if some minimal
member has more than `k` elements, the bound at `k` fails at that member. -/
theorem witness_bound_sharp {α : Type*} (U : Set (Finset α)) (k : ℕ) {m : Finset α}
    (hm : Minimal (· ∈ U) m) (hk : k < m.card) :
    ¬ ∃ t, t ⊆ m ∧ t ∈ U ∧ t.card ≤ k := by
  rintro ⟨t, htm, htU, htk⟩
  have : m ⊆ t := hm.2 htU htm
  have := Finset.card_le_card this
  omega

end UpperSetCertificatesScope
