import COMMISSIONS.«B3-A08».organized.Formation

/-!
# Controller-input, nature-response viability

For a relational system `B3A08.Formation.Sys`, the domains in which some enabled input keeps every
response inside (`RViabDomain`), and their union (`RViab`).  First stated by the critic of B3-A11
(`COMMISSIONS/B3-A11/synthesis/critic/Critic.lean` §6, which proves `RViab ⊆ Viab` and separates the
two); `Research/ChoicePredecessor/FiniteWitness.lean` obtains `RViab` as an instance of its choice
systems.  The definitions are here so that the second file does not import the critic's examples.
Nothing here is adopted.
-/

namespace B3A11.Critic

open B3A08.Formation

/-- `∃ x ∀ s'`: some input is enabled and every response to it stays inside. -/
def RViabDomain {S X : Type} (T : Sys S X) (D : Set S) : Prop :=
  D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ D

def RViab {S X : Type} (T : Sys S X) : Set S := ⋃₀ {D | RViabDomain T D}

end B3A11.Critic
