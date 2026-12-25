import CascadeMemory.Language.PatternSummaries.DescriptionOperations

/-!
# Which tests force which invariants

A family of tests that contains `(· = T)` for each pattern `T` in `A`, and whose tests hold only of patterns in `A`, is
decided exactly by the support in `A` (`exists_iff_supp_on`) and, for counting up to `r`, by the multiplicities on `A`
clipped at `r` (`count_iff_clipped_on`).  All predicates are the case `A = Set.univ`; with `A = {T | T.Nonempty}`
constituents with the empty pattern are left out.  With `n` properties, an invariant that determines the multiplicities
clipped at `r` takes at least `(r + 1) ^ 2 ^ n` values (`clipped_invariant_range`), and one that determines the answers
to all Boolean existential tests at least `2 ^ 2 ^ n` (`RungInclusions.complete_C_invariant_range`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

variable {F : Type} [Fintype F] [DecidableEq F] {X Y : Type} [Fintype X] [Fintype Y]

theorem exists_iff_supp_on (Φ : Set (Finset F → Prop)) (A : Set (Finset F)) (hA : ∀ T ∈ A, (· = T) ∈ Φ)
    (hΦ : ∀ φ ∈ Φ, ∀ T, φ T → T ∈ A) (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ ∈ Φ, (∃ x, φ (t x)) ↔ ∃ y, φ (u y)) ↔ ∀ T ∈ A, T ∈ supp t ↔ T ∈ supp u := by
  simp only [mem_supp]
  refine ⟨fun h T hT => h _ (hA T hT), fun h φ hφ => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (h _ (hΦ φ hφ _ hx)).1 ⟨x, rfl⟩
    exact ⟨y, hy ▸ hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (h _ (hΦ φ hφ _ hy)).2 ⟨y, rfl⟩
    exact ⟨x, hx ▸ hy⟩

theorem count_iff_clipped_on (Φ : Set (Finset F → Prop)) (A : Set (Finset F)) (hA : ∀ T ∈ A, (· = T) ∈ Φ)
    (hΦ : ∀ φ ∈ Φ, ∀ T, φ T → T ∈ A) (r : ℕ) (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ ∈ Φ, ∀ [DecidablePred φ], ∀ j ≤ r,
        j ≤ (univ.filter fun x => φ (t x)).card ↔ j ≤ (univ.filter fun y => φ (u y)).card) ↔
      ∀ T ∈ A, min (mult t T) r = min (mult u T) r := by
  refine ⟨fun h T hT => (clip_iff _ _ _).1 (h _ (hA T hT)), fun h φ hφ _ => ?_⟩
  rw [clip_iff, card_filter_eq_sum_mult t, card_filter_eq_sum_mult u, min_sum_clip, min_sum_clip (a := mult u)]
  exact congrArg (min · r) (sum_congr rfl fun T hT => h T (hΦ φ hφ T (mem_filter.1 hT).2))

theorem iso_iff_mult_on (A : Set (Finset F)) [DecidablePred (· ∈ A)] (t : X → Finset F) (u : Y → Finset F) :
    (∃ e : {x // t x ∈ A} ≃ {y // u y ∈ A}, ∀ x, u (e x) = t x) ↔ ∀ T ∈ A, mult t T = mult u T := by
  rw [← Congruence.desc_eq_iff_iso (fun x : {x // t x ∈ A} => t x) fun y : {y // u y ∈ A} => u y,
    Congruence.desc_sel t (· ∈ A), Congruence.desc_sel u (· ∈ A), Multiset.ext]
  simp only [Congruence.sel, Multiset.count_filter, Congruence.mult_eq_count]
  exact forall_congr' fun T => by split <;> simp [*]

theorem clipped_invariant_range (r : ℕ) {β : Type} (ι : ∀ (X : Type) [Fintype X], (X → Finset F) → β)
    (hι : ∀ (X Y : Type) [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F),
      ι X t = ι Y u → ∀ T, min (mult t T) r = min (mult u T) r) :
    (r + 1) ^ 2 ^ Fintype.card F ≤
      Nat.card (Set.range fun c : Finset F → Fin (r + 1) => ι (Σ T, Fin (c T)) Sigma.fst) := by
  have key (c : Finset F → Fin (r + 1)) (T : Finset F) : mult (fun x : Σ T, Fin (c T) => x.1) T = c T := by
    rw [mult, ← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype T)]
    simp
  rw [Nat.card_range_of_injective fun c d h =>
    funext fun T => Fin.ext (by have := hι _ _ _ _ h T; rw [key, key] at this; omega)]
  simp

theorem RungInclusions.complete_C_invariant_range {β : Type} (ι : ∀ (X : Type) [Fintype X], (X → Finset F) → β)
    (hι : ∀ (X Y : Type) [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F),
      ι X t = ι Y u → ∀ φ : Finset F → Prop, (∃ x, φ (t x)) ↔ ∃ y, φ (u y)) :
    2 ^ 2 ^ Fintype.card F ≤ Nat.card (Set.range fun S : Finset (Finset F) => ι S Subtype.val) := by
  rw [Nat.card_range_of_injective fun S S' h => by simpa [supp] using (bool_iff_supp _ _).1 (hι _ _ _ _ h)]
  simp

end Cascade.Language.PatternSummaries
