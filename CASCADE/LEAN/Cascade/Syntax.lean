import Cascade.Syntax.Core
import Cascade.FinHigraph
/-!
# Cascade.Syntax — what is admitted as input, and what can be asked

**Input layers, kept as different objects** (no layer is derived from another by fiat):

1. *Descriptions* `0 … nDesc-1`.  A description is a token that can be asked about; it is
   **not** a bearer and need not denote.  `cands d` lists the admissible referents of `d`
   (`none` = fails to refer; `some b` = the candidate bearer `b`).
2. *Candidate bearers* — natural-number tokens of the interpreted organization's domain.
   Whether a candidate bearer *exists* is a per-interpretation fact (`World.ex`), not assumed.
3. *Interpreted organization* `Org = (H, μ)`: a finite higraph presentation
   `H = (B, σ, π, E)` (`Cascade.FinHigraph`) and a model `μ : B → List bearer`, read only at
   atomic blobs.  Blob symbols, bearers and descriptions are three different kinds of object.
4. *Reports* — syntax recording that a source asserted `attr(d) = claim`.  A report is data; it
   constrains interpretations **only** through an explicit per-source `Policy`.
5. *Constraints* — closed formulas that restrict the admissible family (world-restricting laws).
6. *Laws* — definitional derived predicates (`law i args`).  They never restrict worlds; they
   define what a derived predicate *means* in each world.  Law `i` may call only laws `< i`.

**Questions.**  A polar question with presupposition `presup` and body `body` (both closed
formulas).  Qualifications live *inside* formulas, as the restrictor `κ` of `allQ κ p` /
`someQ κ p`: they select descriptions per interpretation and never filter worlds.
`Query.which` (mention-some / which-questions) is syntax that the polar procedure does **not**
support; it is answered `unsupported`.  A which-question is an issue whose alternatives need not
form a partition: on the input `IB` they do not (`Inquiry.which_not_partition`).
-/

namespace Cascade

/-! Terms, formulas, laws, reports, policies, questions and queries are those of `Cascade.Syntax.Core`;
this module adds the interpreted organization and the input record that carries one. -/

/-- An interpreted organization over candidate bearers (natural numbers): a finite higraph
presentation and a model `μ` assigning bearers to blobs (read only at atomic blobs). -/
structure Org where
  n : Nat
  H : FinHigraph n
  μ : Fin n → List Nat

structure Input where
  nDesc : Nat
  cands : List (List (Option Nat))
  org : Org
  reports : List Report
  policy : List (Nat × Policy)
  constraints : List Fml
  laws : List Law

/-- The candidate referents of `d`; an undeclared description (`d ≥ nDesc`) is read as
non-denoting.  Well-formed inputs never mention undeclared descriptions. -/
def Input.candOf (I : Input) (d : Nat) : List (Option Nat) :=
  if d < I.nDesc then I.cands.getD d [] else [none]

/-- The policy for reports of `src` (default `record`). -/
def Input.policyOf (I : Input) (src : Nat) : Policy :=
  ((I.policy.find? (fun p => p.1 == src)).map Prod.snd).getD .record

/-- The blob named `X`, if in range. -/
def Org.blob? (O : Org) (X : Nat) : Option (Fin O.n) :=
  if h : X < O.n then some ⟨X, h⟩ else none

end Cascade
