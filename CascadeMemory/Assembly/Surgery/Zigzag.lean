import Cascade.Assembly
import Mathlib.Logic.Relation

/-!
# Zigzags of links across an interface

Matching interface values are joined by a zigzag iff every inside question resolved from outside factors through the
interface (`iface_converse_iff_zigzag`, in `Observation/Filtering/Counterexamples.lean`).  This is also the interface
map retaining the components of the incidence relation of the two readouts (`zigzag_iff_retainsComp`, in
`Inquiry/EvidenceRestriction/StableDescent.lean`).
-/

namespace Cascade.Assembly.Surgery.Zigzag

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

/-- Two members of the family share their inside or their outside readout. -/
def Link (S : PreSurgery Γ X Y I) (m m' : M) : Prop :=
  m ∈ Γ ∧ m' ∈ Γ ∧ (S.ins m = S.ins m' ∨ S.out m = S.out m')

/-- Matching interface values are joined by a zigzag of links. -/
def Zigzag (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → Relation.EqvGen (Link S) m m'

end Cascade.Assembly.Surgery.Zigzag
