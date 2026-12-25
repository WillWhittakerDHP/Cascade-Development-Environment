import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Window locality of a verdict is a hull condition

A verdict is local to the window `W` when `W` determines it on the admitted histories
(`Support.Relevance.Determines`).  This holds iff, for each value of the verdict, the admitted histories in the hull of
those with that value, for the one window `W`, have it too (`localOn_iff_hull`).  For membership in a set the condition
on that set suffices (`localOn_mem_iff_hull`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.PumpDuties

open Form.Splits.LocalHull
open Support.Relevance (Determines)

theorem localOn_iff_hull {ι V : Type} {X : ι → Type} (Γ : Set (∀ i, X i)) (W : Set ι) (D : (∀ i, X i) → V) :
    Determines Γ D W ↔ ∀ v, Γ ∩ H (fun _ : Unit => W) (Γ ∩ D ⁻¹' {v}) ⊆ D ⁻¹' {v} := by
  constructor
  · rintro h v x ⟨hx, hH⟩
    obtain ⟨y, ⟨hy, hv⟩, hxy⟩ := hH ()
    exact (h x hx y hy hxy).trans hv
  · exact fun h x hx y hy hxy => h (D y) ⟨hx, fun _ => ⟨y, ⟨hy, rfl⟩, hxy⟩⟩

theorem localOn_mem_iff_hull {ι : Type} {X : ι → Type} (Γ G : Set (∀ i, X i)) (W : Set ι) :
    Determines Γ (· ∈ G) W ↔ Γ ∩ H (fun _ : Unit => W) (Γ ∩ G) ⊆ G := by
  constructor
  · rintro h x ⟨hx, hH⟩
    obtain ⟨y, ⟨hy, hG⟩, hxy⟩ := hH ()
    exact (h x hx y hy hxy).mpr hG
  · exact fun h x hx y hy hxy => propext
      ⟨fun hG => h ⟨hy, fun _ => ⟨x, ⟨hx, hG⟩, fun i hi => (hxy i hi).symm⟩⟩,
        fun hG => h ⟨hx, fun _ => ⟨y, ⟨hy, hG⟩, hxy⟩⟩⟩

end Cascade.DutyAssignment.Services.PumpDuties
