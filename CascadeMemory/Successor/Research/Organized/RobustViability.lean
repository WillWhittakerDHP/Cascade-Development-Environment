import COMMISSIONS.«B3-A08».organized.Formation

/-!
# Controller-input, nature-response viability

For a relational system `B3A08.Formation.Sys`, the choice system in which a choice is an enabled
input and its response set is every response to it, inadmissible ones included (`rviabChoice`).  A
set is post-fixed for its predecessor when some input is enabled at each member and every response to
it stays inside (`∃ x ∀ s'`); the kernel `V (rviabChoice T)` of the general construction
(`Research/ChoicePredecessor/Basic.lean`) is controller-input, nature-response viability.  First
stated by the critic of B3-A11 (`COMMISSIONS/B3-A11/synthesis/critic/Critic.lean` §6, which proves it
lies inside A08's viability and separates the two); `Research/ChoicePredecessor/FiniteWitness.lean`
uses it.  The definition is here so that the second file does not import the critic's examples.
Nothing here is adopted.
-/

namespace B3A11.Critic

open B3A08.Formation
open B040.ChoicePredecessor (ChoiceSys)

/-- `∃ x ∀ s'` as a choice system: a choice is an enabled input; its response set is the full set of
responses (inadmissible ones included). -/
def rviabChoice {S X : Type} (T : Sys S X) : ChoiceSys S X where
  adm := T.adm
  en s x := ∃ s', T.step s x s'
  resp s x := {s' | T.step s x s'}

end B3A11.Critic
