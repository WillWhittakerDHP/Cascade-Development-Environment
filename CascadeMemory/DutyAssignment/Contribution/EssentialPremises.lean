import CascadeMemory.DutyAssignment.Contribution.ButFor
import Cascade.Support

/-!
# But-for contributors are the essential premises

Take the readings `m i = x i` of an admitted configuration as premises over the admitted family, and "outside `C`" as
the unwanted answer.  Then `i` is but-for at `x` exactly when its premise is essential (`essential_iff_pivotal`), and
`i` can matter at its value at `x`, itself admitted and in `C`, exactly when the premise is essential for some admitted
configuration that has this value (`canMatterAt_iff_essential`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Contribution

open Support

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i}

theorem essential_iff_pivotal (hx : x ∈ Γ) :
    Essential Γ (fun j m => m j = x j) (· ∈ C) {False} Set.univ i ↔ Pivotal Γ C i x := by
  have hall : Excludes Γ (fun j m => m j = x j) (· ∈ C) {False} Set.univ ↔ x ∈ C := by
    refine ⟨fun h => by simpa using h x ⟨hx, fun _ _ => rfl⟩, fun h m hm => ?_⟩
    obtain rfl : m = x := funext fun j => hm.2 j trivial
    simpa using h
  simp only [Essential, hall, Pivotal, hx, Set.mem_univ, true_and]
  simp [Excludes, fam, OnlyAt, eq_comm]

theorem canMatterAt_iff_essential :
    CanMatterAt Γ C i x ↔ x ∈ Γ ∧ x ∈ C ∧
      ∃ w ∈ Γ, w i = x i ∧ Essential Γ (fun j m => m j = w j) (· ∈ C) {False} Set.univ i :=
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨e, h⟩ => ⟨h.1, e, (essential_iff_pivotal h.1).2 h⟩, fun ⟨hw, e, h⟩ => ⟨e, (essential_iff_pivotal hw).1 h⟩⟩

end Cascade.DutyAssignment.Contribution
