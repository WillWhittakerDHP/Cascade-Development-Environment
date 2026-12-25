import Ops.Certified
import Prep.Prepare

/-!
# The direct route answers a request that preparation blocks

Preparation checks the gate of every supplied edge. The certified route checks only the gates of the edges its route
cone keeps, so it answers when an undeclared description stands on an edge that no route within the bound can use.
-/

set_option autoImplicit false

namespace Cascade.Reference.BlockedRequest

open Prep

/-- Four atomic blobs, each holding the bearer of its number; description `0` names bearer `0` and `1` names `3`. -/
def input : Input :=
  ⟨2, [[some 0], [some 3]], ⟨4, FinHigraph.mk' 4 [[], [], [], []] [] [(0, 3), (1, 2)], fun x => [x.val]⟩,
    [], [], [], []⟩

/-- A link of at most two edges; the gate of the edge `1 → 2` mentions the undeclared description `99`. -/
def supply : Catalogue := [(0, .link [⟨0, 3, .always⟩, ⟨1, 2, .attr 0 99 true⟩] 2 .all)]

theorem answered_and_blocked : let r : Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩
    (∃ B plan cert, (Ops.runC supply input r B).val.1 = .answered (.determined .yes) plan cert) ∧
      prepare supply input r = .blocked [.gateDesc 0 99] :=
  ⟨⟨1000000, _, _, rfl⟩, rfl⟩

end Cascade.Reference.BlockedRequest
