import Organization.Occurrence
import Mathlib.Data.Fintype.Option

/-!
# What the endpoints determine about an occurrence

* The image relation fixes a finite occurrence structure among all finite ones only if there are no occurrences
  (`img_fixes_iff`); among those without parallels it always does (`Organization.Occurrence.simple_iso_of_img`).
* A matching of the occurrences of two structures that keeps endpoints is the only such matching exactly when no two
  occurrences are parallel (`matching_unique_iff`).
* That `o` has a property, and that some occurrence with the endpoints of `o` has it, agree for every property exactly
  when `o` has no parallel (`duty_on_endpoints_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.Identification
open _root_.Organization.Occurrence

variable {O O' A B : Type}

theorem img_fixes_iff [Fintype O] [DecidableEq A] [DecidableEq B] (ends : O → A × B) :
    (∀ (O' : Type) [Fintype O'] (ends' : O' → A × B), (∀ a b, img ends a b ↔ img ends' a b) → IsoOver ends ends') ↔
      IsEmpty O := by
  refine ⟨fun h => ⟨fun o => ?_⟩, fun _ O' _ ends' h => ?_⟩
  · obtain ⟨e, -⟩ := h (Option O) (fun x => ends (x.getD o)) fun a b =>
      ⟨fun ⟨x, hx⟩ => ⟨some x, hx⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
    simpa using Fintype.card_congr e
  · have : IsEmpty O' := ⟨fun o => ((h _ _).2 ⟨o, rfl⟩).elim fun o _ => isEmptyElim o⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim⟩

theorem matching_unique_iff {ends : O → A × B} {ends' : O' → A × B} (e : O ≃ O') (he : ∀ o, ends' (e o) = ends o) :
    (∀ e' : O ≃ O', (∀ o, ends' (e' o) = ends o) → e' = e) ↔ Function.Injective ends := by
  classical
  refine ⟨fun h o o' ho => ?_, fun h e' he' => Equiv.ext fun o => ?_⟩
  · have := congrArg (· o) <| h ((Equiv.swap o o').trans e) fun x => by
      rw [Equiv.trans_apply, he, Equiv.swap_apply_def]; split_ifs <;> simp_all
    simpa using this.symm
  · have := he (e.symm (e' o))
    rw [e.apply_symm_apply, he'] at this
    exact (e.symm_apply_eq.1 (h this).symm)

theorem duty_on_endpoints_iff (ends : O → A × B) (o : O) :
    (∀ carries : O → Prop, carries o ↔ ∃ o', ends o' = ends o ∧ carries o') ↔ ∀ o', ends o' = ends o → o' = o :=
  ⟨fun h o' ho => (h (· = o')).2 ⟨o', ho, rfl⟩ |>.symm,
    fun h _ => ⟨fun hc => ⟨o, rfl, hc⟩, fun ⟨o', ho, hc⟩ => h o' ho ▸ hc⟩⟩

end Cascade.Organization.Occurrence.Identification
