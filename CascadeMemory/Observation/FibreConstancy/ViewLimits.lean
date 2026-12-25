import Cascade.Abstraction
import Cascade.Observation

/-!
# The limits of views as failures of fibre constancy

`view_limits_not_resolve` gives, for each of five limits in `Cascade.Abstraction`, a view and a quantity that is not
constant on the fibres of that view.  In order: the verdict on a product, seen through one factor; the verdict on a
family of pairs, seen through its marginals; an answer seen through a view that was sufficient before a revision;
reaching a node, seen through a zoom with a disconnected fibre; reaching it in one step, seen through a zoom with
connected fibres.  In the first two the view and the quantity are taken on families, not on situations.
-/

set_option autoImplicit false

namespace Cascade.Observation.FibreConstancy

open Cascade.Abstraction Cascade.Listed Cascade.Decomposition Relation

theorem view_limits_not_resolve :
    ¬ Resolves Set.univ (Prod.fst : List Unit × List Unit → _) (fun p => eval (lprod p.1 p.2) Prod.fst) ∧
    ¬ Resolves Set.univ marginals (fun ws => eval ws fun p => p.1 == p.2) ∧
    ¬ Resolves Set.univ α6 q6 ∧
    ¬ Resolves Set.univ fRoom (ReflTransGen Eroom · 3) ∧
    ¬ Resolves Set.univ fAir (reachB EairB 1 · 3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h ([()], []) trivial ([()], [()]) trivial rfl) (by decide)
  · exact absurd (h [(false, false), (true, true)] trivial (marginals [(false, false), (true, true)]) trivial
      (by decide)) (by decide)
  · exact absurd (h 1 trivial 2 trivial rfl) (by decide)
  · have h12 : ReflTransGen Eroom 1 3 := (h 2 trivial 1 trivial rfl).mp (.single (.inr ⟨rfl, rfl⟩))
    exact room_unreachable (.head (.inl ⟨rfl, rfl⟩) h12)
  · exact absurd (h 1 trivial 2 trivial rfl) (by decide)

end Cascade.Observation.FibreConstancy
