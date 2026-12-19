import Cascade.Language.LeafClaims
import Cascade.Sufficiency
import Cascade.Exact
import Cascade.Assembly
import Cascade.Language.Identifications
/-! Uniform probe: Lean's `exact?` on each general sampled T statement (restated exactly).
A hit that is the original declaration itself does not count. -/
set_option maxHeartbeats 400000

namespace ReuseBlindProbe
open Cascade

theorem p_listedEval_determined_iff {V : Type} (ws : List V) (f : V → Ans) (a : Ans) :
    Listed.eval ws f = .determined a ↔
      Verdict.ofPoss (possOfList (ws.map f)) = .determined a := by
  exact?

theorem p_same_image {M V : Type} {α : M → V} {e : M → Prop} {m m' : M}
    (hα : α m = α m') (he : e m) (hne : ¬ e m') :
    α '' {m} = α '' {m'} ∧ (Cascade.Family.restrict {m} e).Nonempty ∧
      Cascade.Family.restrict {m'} e = ∅ := by
  exact?

theorem p_eqRep {X Y : Type} (K : X → Y → Prop) :
    Cascade.Assembly.EqRep K ↔ Cascade.Assembly.Difunctional K := by
  exact?

end ReuseBlindProbe
