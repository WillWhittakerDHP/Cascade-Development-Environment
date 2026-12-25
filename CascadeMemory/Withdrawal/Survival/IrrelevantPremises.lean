import CascadeMemory.Withdrawal.Survival.Futures

/-!
# Withdrawing irrelevant premises from a complete catalogue

On a catalogue complete for an exclusion, withdrawing premises that lie in no support changes neither the exclusion, now
or after any further withdrawal (`sameFuture_sdiff_of_irrelevant`, whose `mem_iff` is the present verdict), nor which
premises are essential.  Without completeness the exclusion can be lost (`Limits.irrelevant_withdraw_needs_finite`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Survival

open Cascade.Support

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {C Y : Set P}

theorem sameFuture_sdiff_of_irrelevant (hc : MinComplete (Excluding base prem q X) C)
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) : SameFuture (Excluding base prem q X) (C \ Y) C :=
  (sameFuture_iff_supports (hc.mono Set.sdiff_subset) hc).2 (withdraw_irrelevant_supports hY)

theorem essential_sdiff_iff_of_irrelevant (hc : MinComplete (Excluding base prem q X) C)
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) (r : P) :
    Essential base prem q X (C \ Y) r ↔ Essential base prem q X C r := by
  have h := sameFuture_sdiff_of_irrelevant hc hY
  have h1 : Excludes base prem q X (C \ Y) ↔ Excludes base prem q X C := h.mem_iff
  have h2 : Excludes base prem q X ((C \ Y) \ {r}) ↔ Excludes base prem q X (C \ {r}) :=
    sameFuture_iff_sdiff.1 h {r}
  rw [Essential, Essential, h1, h2]
  refine ⟨fun ⟨hr, h⟩ => ⟨hr.1, h⟩, fun hr => ⟨⟨hr.1, fun hrY => hY r hrY ?_⟩, hr.2⟩⟩
  obtain ⟨S, hS, -⟩ := (excludes_sub_iff hc subset_rfl).1 hr.2.1
  exact ⟨S, hS, Essential.mem_support hr hS⟩

end Cascade.Withdrawal.Survival
