/-!
# Cascade.Syntax.Core — the syntax of reference and attribution questions

Terms, formulas, definitional laws, reports, report policies, polar questions and queries.  Nothing
here mentions how situations are organized.  The formula language has reference primitives
(denotation, existence of a candidate bearer, reference to a candidate bearer, co-reference,
attribute values), definitional laws, quantification over descriptions under a qualification, and
four **structural atom families** — `constituent`, `member`, `inComponent`, `reaches` — whose
meaning is supplied by a structure that interprets them (`Cascade.Reference.Atoms`).  Their
arguments name wholes by natural numbers; the syntax fixes no relation among the four families.
-/

namespace Cascade


/-- A description term: a literal description index, or a de Bruijn-bound description
variable (bound by `allQ` / `someQ` or by a law's parameters). -/
inductive Tm where
  | d (i : Nat)
  | v (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def Tm.eval (env : List Nat) : Tm → Nat
  | .d i => i
  | .v k => env.getD k 0

/-- Formulas over one interpretation. -/
inductive Fml where
  | tt
  | ff
  | not (p : Fml)
  | and (p q : Fml)
  | or (p q : Fml)
  /-- `t` has a referent. -/
  | denotes (t : Tm)
  /-- the candidate bearer `b` exists. -/
  | exists_ (b : Nat)
  /-- `t` refers to candidate bearer `b`. -/
  | refIs (t : Tm) (b : Nat)
  /-- `t` and `u` both refer, to the same bearer (same-interpretation co-reference). -/
  | coref (t u : Tm)
  /-- `t` refers and its bearer's attribute `a` has value `v`. -/
  | attrIs (a : Nat) (t : Tm) (v : Bool)
  /-- `t` refers to a bearer that the supplied structure counts as a constituent of the whole
  named `X`. -/
  | constituent (X : Nat) (t : Tm)
  /-- `t` refers to a bearer that the supplied structure counts as a member of `X` (membership
  may differ from constituency). -/
  | member (X : Nat) (t : Tm)
  /-- `t` refers to a bearer that the supplied structure counts as a constituent of the
  component `c` of `X`. -/
  | inComponent (X c : Nat) (t : Tm)
  /-- `t` refers to a bearer that the supplied structure relates to the whole `Y` by reachability
  within `ℓ` steps.  Reachability is a relation of the supplied structure; it asserts no connection
  between bearers. -/
  | reaches (t : Tm) (Y ℓ : Nat)
  /-- apply definitional law `i`. -/
  | law (i : Nat) (args : List Tm)
  /-- every description `x` (bound as `v 0`) satisfying qualification `κ` satisfies `p`. -/
  | allQ (κ p : Fml)
  /-- some description `x` satisfying qualification `κ` satisfies `p`. -/
  | someQ (κ p : Fml)
  deriving Repr, Inhabited

/-- A definitional law: a body over parameters `v 0 … v (arity-1)`. -/
structure Law where
  arity : Nat
  body : Fml
  deriving Repr, Inhabited

/-- A report: source `source` asserted that attribute `attr` of `desc`'s bearer is `claim`. -/
structure Report where
  source : Nat
  desc : Nat
  attr : Nat
  claim : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Explicit accuracy policy for a source's reports.
* `record` — the report is recorded and constrains nothing;
* `ifDenotes` — *if* the description refers, the report is accurate of its bearer;
* `strict` — the description refers and the report is accurate. -/
inductive Policy where
  | record
  | ifDenotes
  | strict
  deriving DecidableEq, Repr, Inhabited

/-- A polar question with an explicit presupposition. -/
structure Question where
  presup : Fml
  body : Fml
  deriving Repr, Inhabited

/-- The public query syntax.  Only `polar` is in the supported fragment. -/
inductive Query where
  | polar (q : Question)
  | which (κ : Fml) (p : Fml)
  deriving Repr, Inhabited

end Cascade
