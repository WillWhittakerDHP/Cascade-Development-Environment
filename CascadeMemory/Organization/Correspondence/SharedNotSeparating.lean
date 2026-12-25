import Organization.Correspondence

/-!
# A shared portion need not separate the regions that share it

At a seam one fine portion lies in both regions.  Whether it separates them is a matter of the fine relation: with the
same incidence, every chain from one side to the other may pass through the shared portion, or a chain may avoid it.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence
open _root_.Organization.Correspondence Relation

theorem seam_separation_undetermined : Seam.C 1 false ∧ Seam.C 1 true ∧ Seam.C 0 false ∧ Seam.C 2 true ∧
    ∃ R R' : Fin 3 → Fin 3 → Prop, ReflTransGen R 0 2 ∧ ReflTransGen R' 0 2 ∧
      ¬ ReflTransGen (fun a b => R a b ∧ a ≠ 1 ∧ b ≠ 1) 0 2 ∧
      ReflTransGen (fun a b => R' a b ∧ a ≠ 1 ∧ b ≠ 1) 0 2 := by
  refine ⟨.inr (.inl rfl), .inr (.inl rfl), .inl ⟨rfl, rfl⟩, .inr (.inr ⟨rfl, rfl⟩),
    fun a b => b.val = a.val + 1, fun _ _ => True,
    ReflTransGen.head (b := 1) (by decide) (.single (by decide)), .single trivial,
    fun h => ?_, .single ⟨trivial, by decide, by decide⟩⟩
  obtain h | ⟨c, ⟨h, -, h1⟩, -⟩ := h.cases_head
  · exact absurd h (by decide)
  · exact h1 (Fin.ext h)

end Cascade.Organization.Correspondence
