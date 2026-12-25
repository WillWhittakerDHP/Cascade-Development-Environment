import CascadeMemory.Observation.Coverage.DetectionLimit

/-!
# A null reading applied to a named bearer

A situation is a history together with a placement `p` of the bearer, which fixes the point `at_ p` observed: `p` is its
place, or a place with an orientation when the question concerns a side.  With a positive detection limit and at least
one possible placement, the null reading settles that the quantity at the bearer is below the limit exactly when every
possible placement is covered (`placed_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Coverage
open Cascade.Answer

theorem placed_determined_iff {X V P : Type} [LinearOrder V] [Zero V] {C : Set X} {θ : V} (h0 : 0 < θ) (at_ : P → X)
    {S : Set P} (hS : S.Nonempty) :
    Field.Determined {s : (X → V) × P | s.1 ∈ NotDetected C θ ∧ s.2 ∈ S} (fun s => s.1 (at_ s.2) < θ) True ↔
      ∀ p ∈ S, at_ p ∈ C := by
  classical
  constructor
  · intro h p hp
    by_contra hC
    have := of_eq_true (h.2 (fun x => if x = at_ p then θ else 0, p)
      ⟨fun x hx => by simpa [show x ≠ at_ p from fun e => hC (e ▸ hx)] using h0, hp⟩)
    simp at this
  · obtain ⟨p, hp⟩ := hS
    exact fun h => ⟨⟨(fun _ => 0, p), fun _ _ => h0, hp⟩, fun s hs => eq_true (hs.1 _ (h _ hs.2))⟩

end Cascade.Observation.Coverage
