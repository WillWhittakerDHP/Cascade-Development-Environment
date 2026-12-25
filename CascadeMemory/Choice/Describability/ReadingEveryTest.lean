import CascadeMemory.Choice.Describability.AllowanceThreshold

/-!
# An allowance that reads every test

With a response available and at least as many readings as there are tests, a menu settles exactly when it is
sufficient, so the settling menus are described by the obstructions they break (`obsDescribable_of_card_le`), and are
describable (`describable_of_obsDescribable`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Settling _root_.Inquiry.Resolution

theorem settleable_iff_sufficient_of_card_le {X Y ι O : Type} [Fintype ι] [Nonempty Y] {R : X → Y → Prop}
    {t : ι → X → O} {M : Set ι} {n : ℕ} {Γ : Set X} (hn : Fintype.card ι ≤ n) :
    Settleable R t M n Γ ↔ Sufficient (mentionSome R) t M Γ := by
  classical
  refine ⟨sufficient_of_settleable, fun h => ?_⟩
  refine settleable_mono R t subset_rfl ?_ subset_rfl
    (FreeAccess.settleable_readAll R t M M.toFinset.toList (fun i hi => by simpa using hi) Γ fun x hx => ?_)
  · rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans hn
  · obtain ⟨y, hy⟩ := h x hx
    exact ⟨y, fun x' hx' hag => hy x' ⟨hx', fun i hi => hag i (by simpa using hi)⟩⟩

theorem obsDescribable_of_card_le {X Y ι O : Type} [Fintype ι] [Nonempty Y] {R : X → Y → Prop}
    {t : ι → X → O} {n : ℕ} {Γ : Set X} (hn : Fintype.card ι ≤ n) :
    ObsDescribable (mentionSome R) t Γ {M | Settleable R t M n Γ} :=
  (obsDescribable_iff_eq_sufficient (Inquiry.Issues.MentionSome.mentionSome_down R) fun _ => sufficient_of_settleable).2
    (Set.ext fun _ => settleable_iff_sufficient_of_card_le hn)

end Cascade.Choice.Describability
