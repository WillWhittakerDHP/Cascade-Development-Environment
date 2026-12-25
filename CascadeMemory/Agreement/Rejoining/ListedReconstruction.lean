import Cascade.Decomposition
import CascadeMemory.Agreement.Rejoining.Reconstruction

/-!
# The product of listed marginals as a reconstruction

`Cascade.Decomposition.marginalProduct` extracts the two marginals of a listed family and reconstructs from them, on the
carrier of all pairs (`mem_marginalProduct_iff`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Reconstruction
open Cascade.Assembly.Reconstruction

theorem mem_marginalProduct_iff {α β : Type} (W : List (α × β)) (p : α × β) :
    p ∈ Decomposition.marginalProduct W ↔ p ∈ R Set.univ proj (E proj {w | w ∈ W}) := by
  rw [Decomposition.marginalProduct, Decomposition.mem_lprod, List.mem_map, List.mem_map]
  exact ⟨fun h => ⟨trivial, fun | .ins => h.1 | .out => h.2⟩, fun h => ⟨h.2 .ins, h.2 .out⟩⟩

end Cascade.Agreement.Rejoining.Reconstruction
