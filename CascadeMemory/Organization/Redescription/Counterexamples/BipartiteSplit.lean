import Organization.Redescription.Joint
import CascadeMemory.Organization.Redescription.BipartiteSplit

open Cascade.Organization.Redescription.BipartiteSplit (Gtri Gtri_completes K Pf)

/-!
# The bipartite split: a lift that is not a cover, and the four extreme profiles

`Pf`, `K` and `Gtri` are the fine presentation, the coarsening and the triangle of
`Organization/Redescription/BipartiteSplit.lean`; the coarse presentation is `Form.Pres.OneHolder.P`.  A fine completion
that answers every route question as the triangle does need not be a cover of it (`H1_profile`, `H1_agrees`).  The four
extreme profiles, of the greatest and least completions at both grains, do not decide joint conservativity
(`same_extremes`, `extremes_blind`).
-/

namespace Cascade.Organization.Redescription.Counterexamples.BipartiteSplit
open _root_.Form _root_.Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint Cascade.Agreement

theorem structs : OneHolder.P.struct = true ∧ Pf.struct = «true» := by decide

/-- A two-leaf, one-connection fine completion: not a cover of the triangle. -/
def H1 : Comp := ⟨[0, 1], fun a => if a = 0 then some 5 else if a = 1 then some 6 else none, [(0, 1)]⟩

theorem H1_completes : Pf.Completes H1 := (Pf.completesB_iff H1).1 (by decide)

theorem H1_profile : ∀ x ∈ OneHolder.P.refs, ∀ y ∈ OneHolder.P.refs,
    Pf.dist H1 x y = OneHolder.P.dist Gtri x y := by
  intro x hx y hy
  simp only [OneHolder.P, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  subst hx; subst hy
  rw [← distB_eq H1_completes, ← distB_eq Gtri_completes]; decide

theorem H1_agrees : Agree (routeObs OneHolder.P) (K.coarsen H1) Gtri := by
  refine (agree_route_iff_dist_refs structs.1 (K.coarsen_completes H1_completes) Gtri_completes).2 ?_
  intro x hx y hy
  rw [dist_coarsen K H1_completes hx hy]; exact H1_profile x hx y hy

/-! ## The extreme profiles do not decide joint conservativity

`Atomic.K` is not jointly conservative; the identity coarsening of `Atomic.Pc` is; their four
extreme profiles coincide. -/

def Kid : Coarsening Atomic.Pc Atomic.Pc := Coarsening.ofCheck id (by decide)

theorem Kid_joint : JointConservative Kid := by
  refine (jointConservative_iff_lift Kid).2 fun G hG => ⟨G, hG, ?_⟩
  have : Kid.coarsen G = G := by
    cases G with
    | mk l o E =>
      show Comp.mk l (fun a => (o a).map Kid.cmap) E = Comp.mk l o E
      congr 1; funext a; cases o a <;> rfl
  rw [this]; exact agree_iff_view.2 rfl

theorem same_extremes :
    (Atomic.Pc.refs.all fun x => Atomic.Pc.refs.all fun y =>
      Atomic.Pf.distB Atomic.Pf.top x y == Atomic.Pc.distB Atomic.Pc.top x y &&
        Atomic.Pf.distB Atomic.Pf.bot x y == Atomic.Pc.distB Atomic.Pc.bot x y) = true
    ∧ Atomic.Pf.refs = Atomic.Pc.refs := by decide

theorem extremes_blind :
    JointConservative Kid ∧ ¬ JointConservative Organization.Redescription.Joint.Atomic.K :=
  ⟨Kid_joint, Organization.Redescription.Joint.Atomic.single_not_joint.2⟩

end Cascade.Organization.Redescription.Counterexamples.BipartiteSplit
