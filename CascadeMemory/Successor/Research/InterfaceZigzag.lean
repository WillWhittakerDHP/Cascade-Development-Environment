import Cascade.Assembly
import Mathlib.Logic.Relation

/-!
# Zigzags of links across an interface

Two definitions on a `Cascade.Assembly.PreSurgery`, first stated by the critic of B3-A06 (whose probe,
`COMMISSIONS/B3-A06/observability/CriticProbe.lean` §3, proves that the zigzag condition is exactly
"every question resolved from outside factors through the interface").  `Research/B041/StableDescent.lean`
identifies `Zigzag` with its retention of components.  The definitions are here so that neither file
imports the other.  Nothing here is adopted.
-/

namespace B3A06.Critic

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

/-- Two members of the family share their inside or their outside readout. -/
def Link (S : PreSurgery Γ X Y I) (m m' : M) : Prop :=
  m ∈ Γ ∧ m' ∈ Γ ∧ (S.ins m = S.ins m' ∨ S.out m = S.out m')

/-- Matching interface values are joined by a zigzag of links. -/
def Zigzag (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → Relation.EqvGen (Link S) m m'

end B3A06.Critic
