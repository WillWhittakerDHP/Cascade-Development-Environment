import CascadeMemory.Histories.Edits.MissingInformation
import Cascade.Family

open Cascade.Family (restrict_restrict)

/-!
# When an edit of one condition reaches the family

An entry contributes a condition `cond` on top of the other admitted conditions, whose family is `Γ₀`.  An edit that
replaces the condition by `cond'`, through a new law, reply or content, leaves the family unchanged iff the two
conditions agree on `Γ₀` (`edit_unchanged_iff`).  In terms of `Cascade.Supply`, the two
conditions on `Γ₀` decide whether the edit is conservative, properly restricting or reopening (`edit_trichotomy`).

* **Correcting a supplied law.**  `Examples.MissingA3.supplied Γ law r l` is by definition `Γ` restricted to the
  preimage of the recorded mark `r` under `law l`, so `edit_trichotomy` applies with `Γ₀ = Γ` and the two preimages of
  `r`.  A correction of the law can therefore be conservative (`Limits.MissingInformation.law_correction_conservative`),
  properly restricting, or reopening (`Examples.MissingA3.law_correction_reopens`).
* **Correcting the reply that supplies the reading law** (`interp_correction_*`).  With the reply's content unchanged on
  `Γ`, the correction changes `famOccI` iff the outcome's preimages under the old and new laws differ on the part of `Γ`
  that the content admits, and `edit_trichotomy` classifies it (`interp_correction_decomposition`); in general, iff the
  joint conditions "content ∧ outcome preimage" differ on `Γ`.  So a correction can reach the result
  (`Examples.MissingB1.interpretive_correction_reaches`) and need not, though the laws differ
  (`Limits.MissingInformation.interpretive_correction_inert`).
* **Correcting a reply that supplies no law** changes `famOcc` iff the old and new contents differ on the cell of the
  outcome (`plain_correction_unchanged_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.ExactConditions

open Cascade.Answer Cascade.Family Cascade.Supply

/-! ## The general lemma -/

section General

variable {M : Type}

theorem edit_unchanged_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    restrict Γ₀ cond' = restrict Γ₀ cond ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m :=
  Set.sep_ext_iff

theorem edit_restricting_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Restricting (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m → cond m := by
  unfold Restricting
  rw [Set.image_id]
  constructor
  · intro h m hm hc
    exact (h ⟨hm, hc⟩).2
  · rintro h m ⟨hm, hc⟩
    exact ⟨hm, h m hm hc⟩

theorem edit_conservative_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m := by
  unfold Conservative
  rw [Set.image_id]
  exact edit_unchanged_iff Γ₀ cond cond'

theorem edit_reopening_iff (Γ₀ : Set M) (cond cond' : M → Prop) :
    Reopening (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∃ m ∈ Γ₀, cond' m ∧ ¬ cond m := by
  show ¬ Restricting _ _ _ ↔ _
  rw [edit_restricting_iff]
  push Not
  exact Iff.rfl

theorem edit_trichotomy (Γ₀ : Set M) (cond cond' : M → Prop) :
    (Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∀ m ∈ Γ₀, cond' m ↔ cond m) ∧
    ((Restricting (restrict Γ₀ cond) (restrict Γ₀ cond') id ∧
        ¬ Conservative (restrict Γ₀ cond) (restrict Γ₀ cond') id) ↔
      (∀ m ∈ Γ₀, cond' m → cond m) ∧ ∃ m ∈ Γ₀, cond m ∧ ¬ cond' m) ∧
    (Reopening (restrict Γ₀ cond) (restrict Γ₀ cond') id ↔ ∃ m ∈ Γ₀, cond' m ∧ ¬ cond m) := by
  refine ⟨edit_conservative_iff Γ₀ cond cond', ?_, edit_reopening_iff Γ₀ cond cond'⟩
  rw [edit_restricting_iff, edit_conservative_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra hc
    push Not at hc
    exact hn fun m hm => ⟨h m hm, hc m hm⟩
  · rintro ⟨h, m, hm, hc, hc'⟩
    exact ⟨h, fun H => hc' ((H m hm).2 hc)⟩

theorem restrict_congr {Γ : Set M} {p q : M → Prop} (h : ∀ m ∈ Γ, p m ↔ q m) :
    restrict Γ p = restrict Γ q :=
  (edit_unchanged_iff Γ q p).2 h

end General

/-! ## Correcting the prompting reply -/

section Reply

open Examples.MissingB1

variable {M Rep Test O : Type}

theorem interp_correction_decomposition (Γ : Set M) (c : Rep → M → Prop)
    (obsI : Rep → Test → M → O) (E : Occasion Rep Test O) (a' : Rep)
    (hc : ∀ m ∈ Γ, c a' m ↔ c E.reply m) :
    famOccI Γ c obsI E =
        restrict (restrict Γ (c E.reply)) (fun m => obsI E.reply E.test m = E.outcome) ∧
      famOccI Γ c obsI (E.correct a') =
        restrict (restrict Γ (c E.reply)) (fun m => obsI a' E.test m = E.outcome) := by
  refine ⟨rfl, ?_⟩
  show restrict (restrict Γ (c a')) _ = _
  rw [restrict_congr hc]
  rfl

theorem interp_correction_unchanged_iff (Γ : Set M) (c : Rep → M → Prop)
    (obsI : Rep → Test → M → O) (E : Occasion Rep Test O) (a' : Rep) :
    famOccI Γ c obsI (E.correct a') = famOccI Γ c obsI E ↔
      ∀ m ∈ Γ, (c a' m ∧ obsI a' E.test m = E.outcome) ↔
        (c E.reply m ∧ obsI E.reply E.test m = E.outcome) := by
  show restrict (restrict Γ (c a')) _ = restrict (restrict Γ (c E.reply)) _ ↔ _
  rw [restrict_restrict, restrict_restrict]
  exact edit_unchanged_iff _ _ _

theorem plain_correction_unchanged_iff (Γ : Set M) (c : Rep → M → Prop) (obs : Test → M → O)
    (E : Occasion Rep Test O) (a' : Rep) :
    famOcc Γ c obs (E.correct a') = famOcc Γ c obs E ↔
      ∀ m ∈ famWithdrawReply Γ obs E, c a' m ↔ c E.reply m := by
  rw [correct_outcome_invariant, famOcc_eq_inter]
  have e : ∀ a : Rep, restrict Γ (c a) ∩ famWithdrawReply Γ obs E =
      restrict (famWithdrawReply Γ obs E) (c a) := fun a => by
    ext m
    exact ⟨fun ⟨⟨hm, hc⟩, _, ho⟩ => ⟨⟨hm, ho⟩, hc⟩, fun ⟨⟨hm, ho⟩, hc⟩ => ⟨⟨hm, hc⟩, hm, ho⟩⟩
  rw [e a', e E.reply]
  exact edit_unchanged_iff _ _ _

end Reply

end Cascade.Histories.Edits.ExactConditions
