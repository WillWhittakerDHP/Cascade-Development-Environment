import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility
import Cascade.Answer.Field

/-!
# When a condition reported at one stage holds of what continues at another

A point of `D` is a bearer at a stage, and `cont` is a supplied relation of continuity between such points.  A condition
persists when it is the same at points that `cont` relates.  Given only that, and a condition with at least two values,
a report at `x` settles the condition at `y` iff a chain of `cont`, in either direction, joins them
(`condition_carried_iff`).
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Cascade.Answer Agreement.CommonQuestion

theorem condition_carried_iff {D V : Type} [Nontrivial V] (cont : D → D → Prop) (x y : D) (v : V) :
    Field.Determined {c : D → V | (∀ a b, cont a b → c a = c b) ∧ c x = v} (fun c => c y) v ↔
      Relation.EqvGen cont x y := by
  refine ⟨fun h => ?_, fun h => ⟨⟨fun _ => v, fun _ _ _ => rfl, rfl⟩, fun c hc => ?_⟩⟩
  · by_contra hn
    obtain ⟨v', hv⟩ := exists_ne v
    obtain ⟨c, ⟨hx, hc⟩, hy⟩ := (compatible_values cont (fun a => {w | a = x → w = v})
      (fun _ => ⟨v, fun _ _ _ => rfl⟩) y v').2 fun a ha e => (hn (e ▸ ha.symm)).elim
    exact hv (hy.symm.trans (h.2 c ⟨hc, hx x rfl⟩))
  · exact (Language.Identifications.eq_of_eqvGen hc.1 h).symm.trans hc.2

end Cascade.State.Present
