import CascadeMemory.Inquiry.Wanted
import Form.LeafClaimJoint
import Mathlib.Computability.Partrec

/-!
# Bounded witnesses for joint leaf questions

The `Wanted` statement `joint_witness_bounded`, not proved here, asserts a computable bound on the number of leaves of
some admissible situation that realizes a possible answer to a joint leaf question with its standard presupposition, for
bodies that are positive existential or one universal quantifier over a positive existential matrix.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim

open _root_.Form _root_.Form.Joint _root_.Form.LeafClaim _root_.Form.LeafClaim.JLeafClaim

def joint_witness_bounded : Wanted :=
  ⟨∃ b : ℕ → ℕ, Computable b ∧ ∀ (J : JInput) (φ : PF JF), J.wf = true →
    (φ.PosEx ∨ ∃ i x ψ, φ = .all i x ψ ∧ ψ.PosEx) → ∀ a, JPPossible J (PQ.std φ) a →
      ∃ s, J.JAdm s ∧ jpAns J s (PQ.std φ) = a ∧ s.G.leaves.length ≤ b (sizeOf J + sizeOf φ)⟩

end Cascade.Form.LeafClaim
