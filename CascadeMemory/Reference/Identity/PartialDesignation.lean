import Cascade.Reference.Consequences

/-!
# Distinctness when a description may refer to nothing

Two descriptions refer to two bearers exactly when each co-refers with itself and they do not co-refer with each other
(`two_referents_iff`); a description co-refers with itself exactly when it refers (`corefA_refl_iff`).  For two
different descriptions, whether they co-refer does not settle whether they refer to two bearers (`coref_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.PartialDesignation

theorem two_referents_iff (W : World) (d e : Nat) :
    (∃ b c, W.ref d = some b ∧ W.ref e = some c ∧ b ≠ c) ↔ corefA W d d ∧ corefA W e e ∧ ¬ corefA W d e := by
  simp only [corefA]
  grind

theorem coref_not_enough {d e : Nat} (hde : d ≠ e) :
    ¬ ∃ g : Prop → Prop, ∀ W : World, (∃ b c, W.ref d = some b ∧ W.ref e = some c ∧ b ≠ c) ↔ g (corefA W d e) := by
  rintro ⟨g, hg⟩
  have h1 := hg ⟨some, fun _ => true, fun _ _ => false⟩
  have h2 := hg ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
  simp [corefA, hde, hde.symm] at h1 h2
  exact h2 h1

end Cascade.Reference.Identity.PartialDesignation
