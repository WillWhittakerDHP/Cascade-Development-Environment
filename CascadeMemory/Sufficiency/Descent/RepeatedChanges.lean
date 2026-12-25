import Cascade.Agreement
import Cascade.Sufficiency
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Inquiry.Revision.Acts

open Cascade.Inquiry.DisturbingTests.AdaptivePlans (after)

/-!
# The record needed to keep answering across repeated changes

A key is to answer a question after every finite sequence of commands, the empty sequence included.  Two situations that
no sequence tells apart by the question are future equivalent (`Withdrawal.Ledgers.EntryLedger.Fut`, for the whole
repertoire).

* `after`: the effect of a finite sequence of commands.
* `SuffAlong`: a key that keeps answering after every command sequence.
* `suffAlong_iff_refines`: a key suffices along sequences iff it refines future equivalence.
* `suffAlong_iff_factor`: for a nonempty answer type, iff the answer after each sequence is a function of the key.
* `suffAlong_of_respects`: a view that the question factors through and that every command respects
  (`Cascade.Agreement.Respects`) keeps answering after every sequence, and the view after a sequence is a function of
  the view before it (`answer_descends`).  Respect is not necessary: every key keeps answering a constant question
  (`suffAlong_const`).
* `image_run`: under respecting commands the image of a family after a sequence is a function of its image before.
* `Cycle.agree_now_and_once_not_twice`: in the four-state cycle, states 1 and 2 agree now and after one advance and
  separate after two.  The key that merges them answers now and after one advance (`Cycle.κ_now`, `Cycle.κ_once`) and
  does not suffice along sequences (`Cycle.not_suffAlong`).
* `Cycle.suffAlong_iff_injective`: on the cycle a key suffices for that question iff it is injective.
-/

namespace Cascade.Sufficiency.Descent.RepeatedChanges
open Cascade.Agreement Cascade.Withdrawal.Ledgers.EntryLedger

section General
variable {M C K A ι α : Type}

/-- The key `κ` keeps answering `q` after every finite sequence of commands. -/
def SuffAlong (δ : C → M → M) (κ : M → K) (q : M → A) : Prop :=
  ∀ m m', κ m = κ m' → ∀ w, q (after δ w m) = q (after δ w m')

theorem suffAlong_iff_refines {δ : C → M → M} {κ : M → K} {q : M → A} :
    SuffAlong δ κ q ↔ ∀ m m', κ m = κ m' → Fut (fun s c => δ c s) q Set.univ m m' :=
  forall₂_congr fun _ _ => imp_congr_right fun _ => ⟨fun h w _ => h w, fun h w => h w fun _ _ => trivial⟩

theorem suffAlong_iff_factor [Nonempty A] {δ : C → M → M} {κ : M → K} {q : M → A} :
    SuffAlong δ κ q ↔ ∃ g : List C → K → A, ∀ w m, q (after δ w m) = g w (κ m) := by
  rw [suffAlong_iff_refines, ← Inquiry.Revision.summary_suffices_iff]
  exact ⟨fun ⟨r, h⟩ => ⟨fun w k => r k w, fun w m => h m w fun _ _ => trivial⟩,
    fun ⟨g, h⟩ => ⟨fun k w => g w k, fun m w _ => h w m⟩⟩

theorem suffAlong_of_respects {obs : ι → M → α} {δ : C → M → M} {q : M → A}
    (hq : ∀ m m', Agree obs m m' → q m = q m') (hδ : ∀ c, Respects obs (δ c)) :
    SuffAlong δ (view obs) q := by
  intro m m' he w
  have ha : Agree obs m m' := agree_iff_view.2 he
  clear he
  induction w generalizing m m' with
  | nil => exact hq m m' ha
  | cons c w ih => exact ih _ _ (hδ c m m' ha)

theorem respects_run {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) :
    Respects obs (after δ w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons c w ih => exact fun m m' h => ih _ _ (hδ c m m' h)

theorem answer_descends {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) :
    ∃ F : (ι → α) → (ι → α), ∀ m, view obs (after δ w m) = F (view obs m) :=
  (respects_iff_descends obs (after δ w)).1 (respects_run hδ w)

theorem image_run {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) (Γ : Set M) :
    ∃ F : (ι → α) → (ι → α), view obs '' (after δ w '' Γ) = F '' (view obs '' Γ) := by
  obtain ⟨F, hF⟩ := answer_descends hδ w
  exact ⟨F, image_of_descends obs hF Γ⟩

theorem suffAlong_const (δ : C → M → M) (κ : M → K) (a : A) : SuffAlong δ κ (fun _ => a) :=
  fun _ _ _ _ => rfl

end General

/-! ## The four-state cycle -/

namespace Cycle

/-- One command: advance around a cycle of four states. -/
def adv : Unit → Fin 4 → Fin 4 := fun _ s => s + 1

/-- Whether the state is `0`. -/
def q : Fin 4 → Bool := fun s => s == 0

theorem agree_now_and_once_not_twice :
    q (after adv [] 1) = q (after adv [] 2) ∧ q (after adv [()] 1) = q (after adv [()] 2) ∧
      q (after adv [(), ()] 1) ≠ q (after adv [(), ()] 2) := by decide

/-- The key that merges the states `1` and `2`. -/
def κ : Fin 4 → Fin 4 := fun s => if s = 2 then 1 else s

theorem κ_now : ∀ s s', κ s = κ s' → q s = q s' := by decide
theorem κ_once : ∀ s s', κ s = κ s' → q (after adv [()] s) = q (after adv [()] s') := by decide

theorem not_suffAlong : ¬ SuffAlong adv κ q := fun h =>
  agree_now_and_once_not_twice.2.2 (h 1 2 (by decide) [(), ()])

theorem suffAlong_iff_injective {K : Type} (k : Fin 4 → K) :
    SuffAlong adv k q ↔ Function.Injective k := by
  refine ⟨fun h s s' he => ?_, fun h s s' he w => by rw [h he]⟩
  have h0 := h s s' he []
  have h1 := h s s' he [()]
  have h2 := h s s' he [(), ()]
  have h3 := h s s' he [(), (), ()]
  clear h he
  revert h0 h1 h2 h3
  revert s s'
  decide

end Cycle

end Cascade.Sufficiency.Descent.RepeatedChanges
