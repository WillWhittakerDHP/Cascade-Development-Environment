import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.WellFoundedSet

/-!
# Upper sets compared on a lower set

Two upper sets have the same members on a lower set `M` iff they have the same minimal members there, when the order is
well founded on `M` (`forall_mem_iff_iff_minimal`).  Nothing is assumed of the order outside `M`, and `M` may be
infinite with infinitely many elements below one of its own.

A set and its upper closure have the same minimal members (`minimal_upperClosure_iff`).  If every member of `F` and of
`G` lies above a minimal one, `F` and `G` have the same upper closure iff they have the same minimal members
(`upperClosure_eq_iff_minimal`).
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

section Generated

variable {α : Type*} [PartialOrder α]

theorem minimal_upperClosure_iff (F : Set α) (x : α) : Minimal (· ∈ upperClosure F) x ↔ Minimal (· ∈ F) x := by
  constructor
  · rintro ⟨⟨a, ha, hax⟩, h⟩
    have : a = x := le_antisymm hax (h (subset_upperClosure ha) hax)
    subst this
    exact ⟨ha, fun b hb => h (subset_upperClosure hb)⟩
  · rintro ⟨hx, h⟩
    exact ⟨subset_upperClosure hx, fun y ⟨a, ha, hay⟩ hyx => (h ha (hay.trans hyx)).trans hay⟩

theorem upperClosure_eq_iff_minimal {F G : Set α} (hF : ∀ a ∈ F, ∃ b ≤ a, Minimal (· ∈ F) b)
    (hG : ∀ a ∈ G, ∃ b ≤ a, Minimal (· ∈ G) b) :
    upperClosure F = upperClosure G ↔ ∀ m, Minimal (· ∈ F) m ↔ Minimal (· ∈ G) m := by
  constructor
  · intro h m
    rw [← minimal_upperClosure_iff F, ← minimal_upperClosure_iff G, h]
  · intro h
    have le : ∀ F G : Set α, (∀ a ∈ F, ∃ b ≤ a, Minimal (· ∈ F) b) → (∀ m, Minimal (· ∈ F) m → Minimal (· ∈ G) m) →
        ∀ x ∈ upperClosure F, x ∈ upperClosure G := by
      rintro F G hF h x ⟨a, ha, hax⟩
      obtain ⟨b, hba, hb⟩ := hF a ha
      exact ⟨b, (h b hb).1, hba.trans hax⟩
    exact SetLike.ext fun x => ⟨le F G hF (fun m => (h m).1) x, le G F hG (fun m => (h m).2) x⟩

end Generated

end Cascade.Family.UpperSets.MinimalMembers
