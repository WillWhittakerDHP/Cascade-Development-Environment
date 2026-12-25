import Organization.Incidence
import Cascade.Observation

/-!
# Membership and reach do not determine reach after a removal

Parts are incident with connections, and every connection ends on some part.  Two arrangements can have the same parts
and the same pairs of parts joined by some connection, hence the same reach within every number of steps, and differ in
whether one part still reaches another once a given connection is removed (`membership_reach_not_resolves`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.RemovedConnection

open Relation Cascade.Observation _root_.Organization.Incidence

theorem membership_reach_not_resolves :
    ¬ Resolves {g : Set Bool × (Bool → Bool → Prop) | (∀ p c, g.2 p c → p ∈ g.1) ∧ ∀ c, ∃ p, g.2 p c}
      (fun g => (g.1, ShareW g.2))
      fun g => ReflTransGen (ShareW fun p c => g.2 p c ∧ c ≠ false) false true := by
  intro h
  have key := h (Set.univ, fun _ _ => True) ⟨fun _ _ _ => trivial, fun _ => ⟨true, trivial⟩⟩
    (Set.univ, fun p c => c = false ∨ p = false) ⟨fun _ _ _ => trivial, fun _ => ⟨false, .inr rfl⟩⟩
    (Prod.ext rfl (funext₂ fun p p' => propext
      ⟨fun _ => ⟨false, .inl rfl, .inl rfl⟩, fun _ => ⟨false, trivial, trivial⟩⟩))
  have w := key.mp (.single ⟨true, by simp, by simp⟩)
  obtain ⟨_, _, _, _, h, hc⟩ := (ReflTransGen.cases_tail_iff _ _ _).1 w |>.resolve_left (by simp)
  exact h.elim hc (by simp)

end Cascade.Organization.Incidence.RemovedConnection
