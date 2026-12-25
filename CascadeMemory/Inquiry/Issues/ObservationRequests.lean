import Cascade.Observation
import Organization.Incidence

/-!
# Asking for an observation

On a nonempty state `Γ`, take observation `o i` to be acceptable when it resolves `q` there.  This is acceptability in
each situation of `Γ`, for some relation between situations and observations, only when every observation offered
resolves `q` outright (`exists_up_eq_resolving_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues

open _root_.Organization.Incidence (up)
open Cascade.Observation (Resolves)

theorem exists_up_eq_resolving_iff {M I O A : Type} (o : I → M → O) (q : M → A) :
    (∃ R : M → I → Prop, ∀ Γ : Set M, Γ.Nonempty → up R Γ = {i | Resolves Γ (o i) q}) ↔
      ∀ i, Resolves Set.univ (o i) q := by
  constructor
  · rintro ⟨R, h⟩ i m _ m' _
    have hR : ∀ x, R x i := fun x =>
      ((Set.ext_iff.1 (h {x} ⟨x, rfl⟩) i).2 (by rintro _ rfl _ rfl _; rfl)) (Set.mem_singleton x)
    exact (Set.ext_iff.1 (h Set.univ ⟨m, trivial⟩) i).1 (fun x _ => hR x) m trivial m' trivial
  · exact fun h => ⟨fun _ _ => True, fun Γ _ => Set.ext fun i =>
      ⟨fun _ m _ m' _ => h i m trivial m' trivial, fun _ _ _ => trivial⟩⟩

end Cascade.Inquiry.Issues
