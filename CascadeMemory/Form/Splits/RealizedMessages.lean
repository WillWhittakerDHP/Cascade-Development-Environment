import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic

/-!
# Completions of a partial verdict agree on realized pairs of messages

A partial verdict `T` on `U × V` has the value `none` at inadmissible pairs, so the marked profiles of `u` and `v` are
the row `T u` and the column `fun x => T x v`. If `(u, v)` is admitted and `u'`, `v'` have the marked profiles of `u`
and `v`, then `(u', v')` is itself admitted, with the same verdict. So total verdicts that agree with `T` where it is
defined can differ only at pairs whose two marked profiles never occur together at an admitted pair. The admitted
verdicts may still leave open rival roots on different cuts, an AND on one and an OR on another
(`RivalRoots.Examples.Pump.andRoot`, `RivalRoots.Examples.Pump.orRoot`). Two states whose profiles occur only
separately are not covered (`RivalRoots.Examples.Pump.hole_1001_decides`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

theorem completions_agree {U V O : Type*} {T : U → V → Option O} {F G : U → V → O}
    (hF : ∀ u v, ∀ o ∈ T u v, F u v = o) (hG : ∀ u v, ∀ o ∈ T u v, G u v = o) {u u' : U} {v v' : V}
    (h : (T u v).isSome) (hu : T u = T u') (hv : (T · v) = (T · v')) :
    T u' v' = T u v ∧ F u' v' = G u' v' := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
  have e : T u' v' = T u v := (congrFun hv u').symm.trans (congrFun hu v).symm
  exact ⟨e, (hF _ _ o (e.trans ho)).trans (hG _ _ o (e.trans ho)).symm⟩

end Cascade.Form.Splits.ProfileTrees
