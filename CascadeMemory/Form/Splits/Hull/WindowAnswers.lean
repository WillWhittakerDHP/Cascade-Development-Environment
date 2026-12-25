import CascadeMemory.Form.Splits.Hull.Boxes

/-!
# Presentations with the same answers as a listed family

For the questions that each read one window, two families have the same answers iff they have the same local
hull (`hull_eq_iff_same_answers`).  With one window per entry the hull is a box (`hull_singletons`).  A family `K` is
given by implications between conditions on single entries iff it is its own hull over pairs of entries
(`hull_pairs_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

theorem hull_eq_iff_same_answers (u : J → Set ι) (K K' : Set (∀ i, X i)) :
    H u K = H u K' ↔ ∀ j P, ReadsOnly (u j) P → ((∀ x ∈ K, P x) ↔ ∀ x ∈ K', P x) := by
  have key (K K' : Set (∀ i, X i)) :
      K' ⊆ H u K ↔ ∀ j P, ReadsOnly (u j) P → (∀ x ∈ K, P x) → ∀ x ∈ K', P x := by
    refine ⟨fun h j P hP hK x hx => ?_, fun h x hx j => ?_⟩
    · obtain ⟨d, hd, e⟩ := h hx j
      exact (hP _ _ e).2 (hK d hd)
    · refine h j (fun x => ∃ d ∈ K, AgreeOn (u j) x d) (fun x y e => ?_) (fun y hy => ⟨y, hy, fun _ _ => rfl⟩) x hx
      exact exists_congr fun d => and_congr_right fun _ => forall₂_congr fun i hi => by rw [e i hi]
  have least (K K' : Set (∀ i, X i)) : H u K' ⊆ H u K ↔ K' ⊆ H u K :=
    ⟨(subset_hull u K').trans, hull_least u K' _ (hull_localConj u K)⟩
  rw [Set.Subset.antisymm_iff, least, least, key, key]
  exact ⟨fun h j P hP => ⟨h.2 j P hP, h.1 j P hP⟩, fun h => ⟨fun j P hP => (h j P hP).2, fun j P hP => (h j P hP).1⟩⟩

theorem hull_pairs_eq_iff (K : Set (∀ i, X i)) :
    H (fun p : ι × ι => {p.1, p.2}) K = K ↔
      ∃ I : ∀ i j, Set (Set (X i) × Set (X j)),
        K = {x | ∀ i j, ∀ c ∈ I i j, x i ∈ c.1 → x j ∈ c.2} := by
  constructor
  · intro h
    refine ⟨fun i j => {c | ∀ y ∈ K, y i ∈ c.1 → y j ∈ c.2},
      Set.Subset.antisymm (fun x hx i j c hc => hc x hx) fun x hx => h ▸ fun ⟨i, j⟩ => ?_⟩
    by_contra! hn
    refine hx i j ({x i}, {x j}ᶜ) (fun y hy hi hj => hn y hy ?_) rfl rfl
    rintro k (rfl | rfl)
    exacts [Eq.symm hi, Eq.symm hj]
  · rintro ⟨I, h⟩
    refine (hull_least _ _ _ ⟨fun (p : ι × ι) x => ∀ c ∈ I p.1 p.2, x p.1 ∈ c.1 → x p.2 ∈ c.2, fun p x y e => ?_,
      fun x => by
      rw [h]; exact ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩⟩ subset_rfl).antisymm (subset_hull _ _)
    simp only [e p.1 (.inl rfl), e p.2 (.inr rfl)]

end Cascade.Form.Splits.LocalHull
