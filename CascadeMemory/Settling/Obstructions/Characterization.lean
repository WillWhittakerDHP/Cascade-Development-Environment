import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Settling.Strategies.FreeAccess

/-!
# With finite access, no allowance settles exactly when an obstruction exists

For deterministic non-disturbing tests, a finite accessible set `A` and a nonempty response type,
some allowance settles `Γ` iff every nonempty part of `Γ` that no accessible test can split has a
common acceptable response (`settleable_iff_no_obstruction`), and then every allowance of at least `A.card` does
(`settleable_iff_of_card_le`).  For infinite `A` an unsettleable family need not contain such a part
(`Limits.InfiniteFamily`), and the response type has to be nonempty (`Limits.EmptyCases.empty_Y_zero`).

When `A` is finite, the response type is nonempty and each case of `Γ` has exactly one acceptable response, some
allowance settles `Γ` iff no two of its cases with the same readings have different responses
(`exists_settleable_iff_of_answer`).  When several responses may be acceptable, this comparison of pairs is
not enough (`jointly_blocked` in `Strategies/UnknownBehaviour.lean`).
-/

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X Y ι O : Type}

theorem settleable_iff_of_card_le [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Finset ι} {n : ℕ} {Γ : Set X}
    (hn : A.card ≤ n) : Settleable R t ↑A n Γ ↔ ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t ↑A Δ → Δ ∈ mentionSome R := by
  refine ⟨fun ⟨σ, hw, hs⟩ Δ hΔ hne h => warrant_of_settles_inseparable R t A σ n hw hs hΔ hne h, fun h => ?_⟩
  refine settleable_mono R t subset_rfl (by simpa using hn) subset_rfl
    (FreeAccess.settleable_readAll R t A A.toList (by simp) Γ fun x hx => ?_)
  obtain ⟨y, hy⟩ := h {z ∈ Γ | ∀ i ∈ A, t i z = t i x} (Set.sep_subset ..) ⟨x, hx, fun _ _ => rfl⟩
    fun i hi a ha b hb => (ha.2 i hi).trans (hb.2 i hi).symm
  exact ⟨y, fun z hz h => hy z ⟨hz, fun i hi => h i (by simpa using hi)⟩⟩

theorem settleable_iff_no_obstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A : Set ι) Δ → Δ ∈ mentionSome R :=
  ⟨fun ⟨_, h⟩ => (settleable_iff_of_card_le (le_max_right ..)).1
    (settleable_mono R t subset_rfl (le_max_left ..) subset_rfl h),
    fun h => ⟨_, (settleable_iff_of_card_le le_rfl).2 h⟩⟩

theorem exists_settleable_iff_of_answer [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Finset ι} {Γ : Set X}
    {f : X → Y} (hf : ∀ x ∈ Γ, ∀ y, R x y ↔ y = f x) :
    (∃ n, Settleable R t ↑A n Γ) ↔ ∀ x ∈ Γ, ∀ x' ∈ Γ, (∀ i ∈ A, t i x = t i x') → f x = f x' := by
  rw [settleable_iff_no_obstruction]
  refine ⟨fun h x hx x' hx' he => ?_, fun h Δ hΔ ⟨x, hx⟩ hs => ⟨f x, fun x' hx' => ?_⟩⟩
  · obtain ⟨y, hy⟩ := h {x, x'} (Set.pair_subset hx hx') ⟨x, .inl rfl⟩ (by
      rintro i hi _ (rfl | rfl) _ (rfl | rfl) <;> first | rfl | exact he i hi | exact (he i hi).symm)
    exact ((hf x hx y).1 (hy x (.inl rfl))).symm.trans ((hf x' hx' y).1 (hy x' (.inr rfl)))
  · exact (hf x' (hΔ hx') _).2 (h x (hΔ hx) x' (hΔ hx') fun i hi => hs i hi x hx x' hx')

end Cascade.Settling
