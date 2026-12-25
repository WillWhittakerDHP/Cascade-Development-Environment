import CascadeMemory.DutyAssignment.Rules.WeakestRule
import CascadeMemory.DutyAssignment.Services.Division

/-!
# Duties judged on arbitrary views

Each part `j` is judged on one view `π j` of the history.  Some choice of duties clears the histories of `G` and is
sound for `W` on `Γ` iff the admitted histories in the hull of `G` along the views have the service
(`view_division`).  When the views are restrictions to windows, the hull along them is the local hull (`hull_res`), and
this is the condition of `Services.Division.division`; with one view and the successes to be cleared it is that of
`exists_sound_clearing_iff_descends`.  An exact choice is the case of `LawTransport.relLocal_iff`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment

open Form.Glue.Windows.JoinDependency (res)

theorem view_division {H J : Type*} {Z : J → Type*} (π : ∀ j, H → Z j) (Γ W G : Set H) :
    (∃ A : ∀ j, Set (Z j), G ⊆ ⋂ j, π j ⁻¹' A j ∧ Γ ∩ ⋂ j, π j ⁻¹' A j ⊆ W) ↔ Γ ∩ LawTransport.hull π G ⊆ W :=
  ⟨fun ⟨A, hG, hS⟩ => (Set.inter_subset_inter_right _ (LawTransport.hull_least π ⟨A, rfl⟩ hG)).trans hS,
    fun h => ⟨fun j => π j '' G, LawTransport.subset_hull π G, h⟩⟩

theorem hull_res {ι J : Type} {X : ι → Type} (u : J → Set ι) (G : Set (∀ i, X i)) :
    LawTransport.hull (fun j => res (u j)) G = Form.Splits.LocalHull.H u G := by
  ext x
  simp only [LawTransport.hull, Set.mem_iInter, Set.mem_preimage, Set.mem_image, Form.Splits.LocalHull.H,
    Set.mem_setOf_eq, ← Form.Splits.LocalHull.proj_eq_iff, eq_comm]

/-- Duties on window restrictions and window-local duties exist under the same condition. -/
example {ι J : Type} {X : ι → Type} (u : J → Set ι) (Γ W G : Set (∀ i, X i)) :
    (∃ A : ∀ j, Set (∀ i : u j, X i), G ⊆ ⋂ j, res (u j) ⁻¹' A j ∧ Γ ∩ ⋂ j, res (u j) ⁻¹' A j ⊆ W) ↔
      ∃ D : J → Set (∀ i, X i), Services.Division.WindowLocal u D ∧ Services.Division.Clears G D ∧
        Services.Division.Sound Γ W D := by
  rw [view_division, hull_res, Services.Division.division]

/-- One view and the successes to be cleared: the condition is that `p` separates. -/
example {H V : Type*} (L G : Set H) (p : H → V) :
    (∃ A : Unit → Set V, L ∩ G ⊆ ⋂ j, p ⁻¹' A j ∧ L ∩ ⋂ j, p ⁻¹' A j ⊆ G) ↔ LawTransport.Descends L p G := by
  rw [view_division (fun _ : Unit => p), LawTransport.descends_iff_preimage]
  simp only [LawTransport.hull, Set.iInter_const]
  rfl

end Cascade.DutyAssignment
