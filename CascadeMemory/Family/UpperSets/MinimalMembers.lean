import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Upper sets compared on a lower set

Two upper sets have the same members on a lower set `M` iff they have the same minimal members there, when the order is
well founded on `M` (`forall_mem_iff_iff_minimal`).  Nothing is assumed of the order outside `M`, and `M` may be
infinite with infinitely many elements below one of its own.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets.MinimalMembers

theorem forall_mem_iff_iff_minimal {α : Type*} [Preorder α] {M U V : Set α} (hM : IsLowerSet M)
    (hw : M.WellFoundedOn (· < ·)) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ x ∈ M, (x ∈ U ↔ x ∈ V)) ↔ ∀ x ∈ M, (Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) := by
  have one {U V : Set α} (h : ∀ x ∈ M, (x ∈ U ↔ x ∈ V)) {x} (hx : x ∈ M) (hm : Minimal (· ∈ U) x) :
      Minimal (· ∈ V) x :=
    ⟨(h x hx).1 hm.1, fun y hy hle => hm.2 ((h y (hM hle hx)).2 hy) hle⟩
  have two {U V : Set α} (hV : IsUpperSet V) (h : ∀ x ∈ M, Minimal (· ∈ U) x → Minimal (· ∈ V) x) {x}
      (hx : x ∈ M) : x ∈ U → x ∈ V := by
    refine hw.induction (P := fun x => x ∈ U → x ∈ V) hx fun x hx ih hxU => ?_
    by_cases hm : Minimal (· ∈ U) x
    · exact (h x hx hm).1
    · obtain ⟨y, hlt, hy⟩ := exists_lt_of_not_minimal hxU hm
      exact hV hlt.le (ih y (hM hlt.le hx) hlt hy)
  exact ⟨fun h x hx => ⟨one h hx, one (fun x hx => (h x hx).symm) hx⟩,
    fun h x hx => ⟨two hV (fun x hx => (h x hx).1) hx, two hU (fun x hx => (h x hx).2) hx⟩⟩

end Cascade.Family.UpperSets.MinimalMembers
