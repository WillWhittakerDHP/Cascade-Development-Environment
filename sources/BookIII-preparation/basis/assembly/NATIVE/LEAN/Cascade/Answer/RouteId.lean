/-!
# Cascade.Answer.RouteId — the identifiers of the certified routes of `Cascade.ask`

Every route registered by the public entry has a value of `RouteId`; registries, replies,
refusal reasons and the coverage account refer to routes by these values, never by strings.
Each identifier belongs to exactly one setting (`RouteId.setting`), and `RouteId.all` enumerates
them (`RouteId.mem_all`).
-/

namespace Cascade.Answer

/-- The settings of the public entry: each has its own question type, answer type and
correctness relation. -/
inductive Setting where
  | polar
  | which
  | request
  | standins
  | standinCandidates
  | orgs
  | presentation
  | joint
  | relational
  deriving DecidableEq, Repr, Inhabited

/-- The certified routes of the public entry, named by the questions they answer. -/
inductive RouteId where
  /-- a polar question about **one description**, whose body is a Boolean combination of its
  region, membership, component, bounded-passage, reference and denotation atoms (free families) -/
  | polarOneDescription
  /-- "does **some** / does **every** description satisfy φ?" for a unary reference formula φ
  (free families) -/
  | polarUnaryQuantifier
  /-- "does **some** / does **every** description satisfying κ satisfy φ?" for unary reference
  formulas κ and φ (free families) -/
  | polarQualified
  /-- a quantifier-, law- and `exists_`-free polar question: answered on the view that keeps only
  the **mentioned** descriptions (free families) -/
  | polarMentioned
  /-- any polar question: answered on its **relevance closure** after the apparent couplings are
  eliminated, with the rest of the input guarded separately -/
  | polarClosure
  /-- a polar question answered on a **separated** component with a global guard (certified
  locality); registered only by the expert registry `Registries.withSeparated` -/
  | polarSeparated
  /-- the **reference** evaluator, as an explicit fallback under a finite state allowance -/
  | polarReference
  /-- a `which` question: the exact status of every declared description -/
  | whichStatus
  /-- a `which` question by the **reference** search per description, as an explicit fallback under
  a finite state allowance -/
  | whichReference
  /-- a request with supplied link meanings, on the admitted, counted direct route -/
  | requestDirect
  /-- any request with supplied link meanings: prepared, then answered by the **relevance closure**
  of the prepared question -/
  | requestPreparedClosure
  /-- a request, prepared and then answered by the reference search (fallback) -/
  | requestPrepared
  /-- a bounded route question over a finite union of route stand-ins, every named endpoint a
  definite referent -/
  | standinUnion
  /-- the same question with the endpoint lists read as candidate sets -/
  | standinCandidates
  /-- a polar question over a listed family of alternative organizations -/
  | listedOrganizations
  /-- a Boolean question over every completion of an open presentation -/
  | presentationBoolean
  /-- a joint question over structure, reference and attributed claims -/
  | jointInquiry
  /-- a joint question whose constraints read domain slots, answered when it is adequate under every
  completion-relative reading of the slots -/
  | jointCompletionRelative
  /-- a polar question over a listed family of finite relational structures -/
  | relationalListed
  /-- a polar question over interval supply without constraints whose answer conditions are
  polarity-consistent: decided at extreme tables -/
  | relationalExtremal
  /-- a polar question over interval supply: one evaluation per subset of the open tuples, under an
  allowance -/
  | relationalEnumerated
  deriving DecidableEq, Repr, Inhabited

/-- The setting of each route. -/
def RouteId.setting : RouteId → Setting
  | .polarOneDescription | .polarUnaryQuantifier | .polarQualified | .polarMentioned
  | .polarClosure | .polarSeparated | .polarReference => .polar
  | .whichStatus | .whichReference => .which
  | .requestDirect | .requestPreparedClosure | .requestPrepared => .request
  | .standinUnion => .standins
  | .standinCandidates => .standinCandidates
  | .listedOrganizations => .orgs
  | .presentationBoolean => .presentation
  | .jointInquiry | .jointCompletionRelative => .joint
  | .relationalListed | .relationalExtremal | .relationalEnumerated => .relational

/-- Whether a route is the reference fallback of its setting (removed by the strict policy). -/
def RouteId.isFallback : RouteId → Bool
  | .polarReference | .whichReference | .requestPrepared => true
  | _ => false

/-- A short label, used in printed replies and generated tables. -/
def RouteId.label : RouteId → String
  | .polarOneDescription => "polar/one-description"
  | .polarUnaryQuantifier => "polar/unary-quantifier"
  | .polarQualified => "polar/qualified-quantifier"
  | .polarMentioned => "polar/mentioned-descriptions"
  | .polarClosure => "polar/relevance-closure"
  | .polarSeparated => "polar/separated-component"
  | .polarReference => "polar/reference"
  | .whichStatus => "which/status"
  | .whichReference => "which/reference"
  | .requestDirect => "request/direct"
  | .requestPreparedClosure => "request/prepared-closure"
  | .requestPrepared => "request/prepared"
  | .standinUnion => "standins/union"
  | .standinCandidates => "standins/candidates"
  | .listedOrganizations => "orgs/listed"
  | .presentationBoolean => "presentation/boolean"
  | .jointInquiry => "joint/progress"
  | .jointCompletionRelative => "joint/completion-relative"
  | .relationalListed => "relational/listed"
  | .relationalExtremal => "relational/extremal"
  | .relationalEnumerated => "relational/enumerated"

def RouteId.all : List RouteId :=
  [.polarOneDescription, .polarUnaryQuantifier, .polarQualified, .polarMentioned, .polarClosure,
   .polarSeparated, .polarReference,
   .whichStatus, .whichReference, .requestDirect, .requestPreparedClosure, .requestPrepared, .standinUnion, .standinCandidates,
   .listedOrganizations, .presentationBoolean, .jointInquiry, .jointCompletionRelative,
   .relationalListed, .relationalExtremal, .relationalEnumerated]

theorem RouteId.mem_all (r : RouteId) : r ∈ RouteId.all := by cases r <;> decide

theorem RouteId.all_nodup : RouteId.all.Nodup := by decide

end Cascade.Answer
