import Ops.Catalogue
import Combined.Admission

/-!
# What the contract of an edge operation leaves out

`Ops.EdgeOp` asks an operation to preserve bounded routes from some source to some target, nothing about the gates it
deletes and nothing about which source reaches which target.

* The route cone meets the contract, yet removes an edge whose gate names a description the input does not declare, while
  preparation reports that description as a problem of the supplied edges (`coneOp_drops_undeclared`).
* Deleting `0 → 2` from `0 → 2, 1 → 2` preserves the routes from `{0, 1}` to `{2}` in every interpretation and loses the
  walk from `0` to `2` (`linkQ_not_pointwise`).  A route evaluated from the region of the actual referent needs walks to be
  preserved for each pair.
-/

set_option autoImplicit false

namespace Cascade.Ops.EdgeOpContract

open Prep _root_.Reduce _root_.Ops

theorem coneOp_drops_undeclared (I : Input) (name ℓ : Nat) (dm : Prep.Descent) (hI : I.nDesc ≤ 99) :
    _root_.Ops.coneOp.run I 4 1 [0] [1] [⟨2, 3, .attr 0 99 true⟩] = [] ∧
      Prep.PNeed.gateDesc name 99 ∈ Prep.Supply.problems I name (Prep.Supply.link [⟨2, 3, .attr 0 99 true⟩] ℓ dm) := by
  refine ⟨by show Reduce.cone 4 _ _ _ 1 = []; decide, ?_⟩
  exact Combined.gateDesc_problem I name _ ℓ dm (List.mem_singleton_self _) (by simp [Prep.Gate.descs]) (by omega)

theorem linkQ_not_pointwise : ∃ es es' : List GEdge,
    (∀ W, LinkQ W 3 1 [0, 1] [2] es' ↔ LinkQ W 3 1 [0, 1] [2] es) ∧
      ∀ W, GWalk W 3 es 1 0 2 ∧ ¬ GWalk W 3 es' 1 0 2 := by
  refine ⟨[⟨0, 2, .always⟩, ⟨1, 2, .always⟩], [⟨1, 2, .always⟩], fun W => ?_, fun W => ⟨?_, fun h => ?_⟩⟩
  · exact iff_of_true
      ⟨1, by simp, 2, by simp, 1, le_rfl, le_rfl, .cons ⟨1, 2, .always⟩ (by simp) rfl rfl trivial (.nil _)⟩
      ⟨1, by simp, 2, by simp, 1, le_rfl, le_rfl, .cons ⟨1, 2, .always⟩ (by simp) rfl rfl trivial (.nil _)⟩
  · exact .cons ⟨0, 2, .always⟩ (by simp) rfl rfl trivial (.nil _)
  · cases h with
    | cons e he hs _ _ _ =>
      obtain rfl := List.mem_singleton.1 he
      simp at hs

end Cascade.Ops.EdgeOpContract
