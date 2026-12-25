import Organization.Perspectives

/-!
# Bearers shared by orthogonal components under the printed clause

Harel's printed clause speaks of strict descendants, so it admits a bearer common to two components, but only in one
form: one of the two subblobs is atomic and lies strictly below the other.  `PrintedClause.printed_admits_shared` is
such a case.
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.SharedBearers
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

theorem shared_bearer_at_atom {B D : Type} {H : Higraph B} {M : Model H D} (hO : OrthogonalDisjoint H) {x y z : B}
    (hy : y ∈ H.σ x) (hz : z ∈ H.σ x) (hc : ¬ SameComponent H x y z) {d : D} (h₁ : Const H M y d)
    (h₂ : Const H M z d) :
    ∃ a : atoms H, d ∈ M.μ a ∧ (a.1 = y ∧ a.1 ∈ sigmaPlus H z ∨ a.1 = z ∧ a.1 ∈ sigmaPlus H y) := by
  obtain ⟨a, ha, hda⟩ := h₁
  obtain ⟨b, hb, hdb⟩ := h₂
  obtain rfl : a = b := by_contra fun hab => Set.disjoint_left.1 (M.disjoint a b hab) hda hdb
  rw [sigmaStar_eq_insert] at ha hb
  refine ⟨a, hda, ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · obtain rfl := ha.symm.trans hb
    exact absurd ⟨hy, hz, (H.π x).refl' _⟩ hc
  · exact .inl ⟨ha, hb⟩
  · exact .inr ⟨hb, ha⟩
  · exact (Set.disjoint_left.1 (hO x y z hy hz hc) ha hb).elim

end Cascade.Organization.Perspectives.SharedBearers
