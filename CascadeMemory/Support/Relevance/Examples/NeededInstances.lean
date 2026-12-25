import CascadeMemory.Support.Relevance.JointPotentialBridge
import Form.JointPotentialDemo

/-!
# The needed instances need not be the essential instances of any situation

At each situation the essential instances are the least set determining its contribution, and the needed instances are
the union of these sets over the potentially admitted situations.  Where a description has two candidates and the
question reads a slot of it, two instances are needed and no situation reads both.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance.Examples
open _root_.Form.Joint _root_.Form.Joint.JInput Form.JointSlotsDemo JointPotentialBridge

theorem needed_not_least : ∃ (J : JInput) (q : JQ), J.wf = true ∧ J.qOK q = true ∧
    ∀ s, ¬ IsLeast {E | Determines Set.univ (outF J s q) E} {p | J.Needed q p} := by
  let J : JInput := { Jpack [] with pres := { Pone with refs := [0, 1] }, cands := [[some 0, some 1]] }
  let q : JQ := ⟨.tt, .slot "S" [0]⟩
  refine ⟨J, q, by decide, by decide, fun s h => ?_⟩
  have key (b : ℕ) (hb : ("S", [b]) ∈ J.neededInsts q) : s.ref 0 = some b := by
    have he : J.Essential s q ("S", [b]) :=
      h.2 (essential_least J s q).1 ((J.mem_neededInsts (by decide) q _).1 hb)
    have := J.essential_mem he
    cases hr : s.ref 0 <;> simp_all [readInsts, q, J, Jpack, instsF, JF.slotOccs]
  exact absurd ((key 0 (by decide)).symm.trans (key 1 (by decide))) (by decide)

end Cascade.Support.Relevance.Examples
