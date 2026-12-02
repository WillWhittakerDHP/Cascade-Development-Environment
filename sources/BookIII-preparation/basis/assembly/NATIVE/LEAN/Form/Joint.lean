import Form.Witness
import Form.Typed
import Cascade.Syntax.Core

/-!
# Form.Joint — one inquiry over open structure, uncertain reference, attributed claims and
modeled type membership

## The joint family

A **joint situation** `JSit` fixes three things at once:

* `ref` — for every description, its referent (a declared referent of the presentation) or none;
* `G` — a completion of the open presentation (any number of undeclared members and leaves);
* `v` — values of attributes and of modeled type membership (and of slot instances).

`JAdm J s` (declarative, never defined from a procedure) requires:

* **reference** from the supplied candidate lists (`candOf`, as `Cascade.Reference.InputA.candOf`);
* **denotation implies existence in the completion** (`exist`): a description that refers to `x`
  forces `x` to have a leaf.  Reference and structure are therefore correlated in one situation;
* the completion conditions of the presentation (`comp`);
* every **report** under its **treatment** (`rep`): the source's `Cascade.Policy` decides whether
  the claim *constrains* (`strict`), is *qualified* by denotation (`ifDenotes`), or is merely
  *recorded* (`record`); a source listed in `rejected` has its reports *rejected* (recorded,
  imposing nothing).  Claims may concern an attribute, a referent-level connection, identity of
  two descriptions' referents, or a classification;
* supplied joint **constraints** (`cons`);
* **type content** for the supplied typing entries (`typ`, see `Form.Member`): membership
  implies the type's necessary conditions, sufficient conditions imply membership, types declared
  incompatible (or specializing incompatible types) exclude each other, and membership is
  inherited along the closure of the declared generalizations (`genStar`, `genStar_iff`;
  every declared supertype needs its own typing entry, `needs_nil_inherit`).

A question `⟨pre, body⟩` over descriptions has one answer per situation (`jAns`) and the joint
verdict `jVerdict` is the core's `Verdict.ofPoss` of the possible answers.

## The procedure and its correctness

`jointAsk` enumerates the reference assignments drawn from the candidate lists (finite; the
correlations are kept because each assignment is evaluated together with its own completions),
translates the constraints and the question into the engine's formulas for that assignment
(`trF`, `consLf`; `JAdm_iff`, `trF_correct`), and decides each by `Form.Pres.sat`.  It returns
`malformed` for malformed declarations or a malformed question (`wf`, `qOK`), naming every failing
check (`malformedReasons`; `malformedReasons_nil_iff`: there is nothing to name exactly when both
are well formed).  Well-formedness includes that **every supply is attached and unambiguous**
(`namesChecks`, `bindingsOK`, `policyChecks`, `interpChecks`, `rolesChecks`): candidate lists are
nonempty; meanings, contracts, type content, interpreted types, policy sources, typing entries per
bearer and type, declared generalizations per pair of types, and role slots per entry are unique,
so no supply is chosen by list order; every report's source has a policy or is rejected, and every
rejected source has a report, so no report is treated by a default; incompatibilities and
generalizations relate two different interpreted types, with slot maps between their slots; type
content, classification claims, questions and the memberships supplied content reads name
interpreted types, and content reads only roles that are slots of its type; role bindings fit the
type's slots, and bindings of one bearer agree on every pair of slots identified by a chain of the
declared slot maps that apply to that bearer — maps out of its types and their declared supertypes,
in either direction (`sameSlot`, proved to compute exactly that identification, `sameSlot_iff`).  A legitimacy question built by
`legitJF`/`unexcusedJF` carries the marker `JF.disputes t r V`, so on every route `qOK` checks
that `r` is a requirement of `t` and that the variation records `V` are well formed (`reqOK`,
`varOK`): a record is never silently dropped.  Otherwise the procedure returns `blocked` with the
missing or unusable items (`needs`) — a slot without a meaning, a meaning that cannot be
instantiated at an instance the engine reads, a role reading or type content that cannot be
instantiated, every membership atom of the formula the engine evaluates (question, constraints and
the meanings they use, role content, reports including classification claims, type content)
without a typing entry, every declared supertype of such a type or of a typed type without an entry
for the same bearer (`supNeed`: the whole chain at once), and every slot left unbound although the
interpretation identifies it with a bound slot of the same bearer (`slotBinding`).  A membership
read for a type whose slot maps would identify roles the bearer's bindings give different referents
is named as such (`noCoherentEntry`): no entry for that type could be supplied, and the reading is
not answered.  Otherwise the procedure returns the verdict, which is **exactly** `jVerdict` (`jointAsk_eq`).  Obligations concern the whole input,
not only the question: every typing entry's content enters the evaluated formula and can empty
the family, so a missing supertype entry blocks every question.  **Supply
completeness is proved, not asserted**: when `needs` is empty, no slot instance or role reading
the engine reads falls back to a default (`needs_nil_slot`, `needs_nil_role`), every membership
of the formula the engine evaluates has type content (`needs_nil_mem`; that formula is exactly
what `possRho` decides, `possRho_eq`, `possRho_atoms`), every slot identified with a bound slot is
bound, the content of every typing entry instantiates
(`needs_nil_typing`), and membership is inherited along the whole declared generalization closure
(`needs_nil_inherit`).
The open interior is never capped: each assignment is answered over the presentation's full
completion family by the exact engine of `Form.Witness`.
-/

namespace Form
namespace Joint

/-! ## Schemas: formulas over terms, instantiated to referents -/

/-- Terms of a slot meaning: an argument position, or a fixed declared referent. -/
inductive Arg where
  | arg (i : Nat)
  | ext (x : Nat)
  deriving DecidableEq, Repr

/-- Atoms of a schema over terms `τ`. -/
inductive SAtom (τ : Type) where
  | route (S T : List τ) (ℓ : Nat)
  | ex (t : τ)
  | attr (a : Nat) (t : τ)
  | mem (t : τ) (ty : String)
  deriving DecidableEq, Repr

/-- Schema formulas over terms `τ`. -/
inductive SF (τ : Type) where
  | tt
  | ff
  | atom (a : SAtom τ)
  | not (p : SF τ)
  | and (p q : SF τ)
  | or (p q : SF τ)
  deriving DecidableEq, Repr

def SAtom.inst {τ : Type} (f : τ → Option Nat) : SAtom τ → Option Atom
  | .route S T ℓ => match S.mapM f, T.mapM f with
    | some S', some T' => some (.route S' T' ℓ)
    | _, _ => none
  | .ex t => (f t).map .ex
  | .attr a t => (f t).map (fun b => .attr a b)
  | .mem t ty => (f t).map (fun b => .mem b ty)

/-- Instantiate a schema (fails if a term has no referent). -/
def SF.inst {τ : Type} (f : τ → Option Nat) : SF τ → Option Lf
  | .tt => some .tt
  | .ff => some .ff
  | .atom a => (a.inst f).map .atom
  | .not p => (p.inst f).map .not
  | .and p q => match p.inst f, q.inst f with
    | some a, some b => some (.and a b)
    | _, _ => none
  | .or p q => match p.inst f, q.inst f with
    | some a, some b => some (.or a b)
    | _, _ => none

def SF.conj {τ : Type} : List (SF τ) → SF τ
  | [] => .tt
  | p :: ps => .and p (SF.conj ps)

/-- Argument terms read off a referent list. -/
def argF (args : List Nat) : Arg → Option Nat
  | .arg i => args[i]?
  | .ext x => some x

/-- A typing entry's terms: the bearer, its role bindings, external referents (as `Hyp.inst`). -/
def termF (b : Nat) (β : List (Nat × Nat)) : Term → Option Nat :=
  (⟨b, "", β⟩ : Hyp).inst

/-- A requirement or criterion of the typed layer, as a schema. -/
def rreqSF (r : RReq) : SF Term := .atom (.route r.src r.dst r.bound)

/-- The terms a schema atom mentions. -/
def SAtom.terms {τ : Type} : SAtom τ → List τ
  | .route S T _ => S ++ T
  | .ex t => [t]
  | .attr _ t => [t]
  | .mem t _ => [t]

/-- The terms a schema mentions. -/
def SF.terms {τ : Type} : SF τ → List τ
  | .tt => []
  | .ff => []
  | .atom a => a.terms
  | .not p => SF.terms p
  | .and p q => SF.terms p ++ SF.terms q
  | .or p q => SF.terms p ++ SF.terms q

/-- The declared referent a typed-layer term names directly, if any. -/
def Term.extOf : Term → Option Nat
  | .ext x => some x
  | _ => none

/-- The declared referent a slot-meaning term names directly, if any. -/
def Arg.extOf : Arg → Option Nat
  | .ext x => some x
  | _ => none

/-! ## Supplied content -/

/-- Supplied **membership content** of a type, beyond the interpretation's (necessary) criteria. -/
structure TypeDef where
  name : String
  /-- further necessary conditions for membership -/
  nec : SF Term := .tt
  /-- sufficient conditions for membership -/
  suff : SF Term := .ff
  deriving Repr

/-- A supplied **meaning** of a domain slot (an interpretation of a domain word). -/
structure Meaning where
  name : String
  body : SF Arg
  deriving Repr

/-- A supplied **contract** for a domain slot: every faithful meaning lies between `lo` and `hi`
(`Form.Adequacy`). -/
structure Contract where
  name : String
  lo : SF Arg
  hi : SF Arg
  deriving Repr

/-- What a report claims about the descriptions it names. -/
inductive Claim where
  /-- attribute `a` of `d`'s referent has value `val` -/
  | attr (d a : Nat) (val : Bool)
  /-- some leaf of `d`'s referent connects (`present`) / no leaf connects (`!present`) to some
  leaf of `e`'s referent -/
  | link (d e : Nat) (present : Bool)
  /-- `d` and `e` refer to the same referent (`same`) / to different ones -/
  | ident (d e : Nat) (same : Bool)
  /-- `d`'s referent is (`holds`) / is not of type `ty` -/
  | cls (d : Nat) (ty : String) (holds : Bool)
  deriving DecidableEq, Repr

/-- An attributed claim: what a source asserted. -/
structure JReport where
  source : Nat
  claim : Claim
  deriving DecidableEq, Repr

/-- One way a departure from a requirement can be legitimate (`Form.Variant`). -/
inductive VarClause where
  | notApplicable (cond : SF Term)
  | replacedBy (v : String) (q' : SF Term)
  | permits (cond : SF Term) (q' : SF Term)
  deriving DecidableEq, Repr

/-- A supplied variation structure for requirement `req` (by label) of type `type`. -/
structure Variation where
  type : String
  req : String
  clauses : List VarClause
  deriving DecidableEq, Repr

/-- Joint formulas over descriptions. -/
inductive JF where
  | tt
  | ff
  | denotes (d : Nat)
  | refIs (d x : Nat)
  | coref (d e : Nat)
  | attrIs (a d : Nat) (val : Bool)
  /-- some denoting description of `Ds` has a referent with a leaf reaching, in `1 … ℓ`
  connections, a leaf of the referent of some denoting description of `Es` -/
  | route (Ds Es : List Nat) (ℓ : Nat)
  /-- the declared referent `x` exists (has a leaf) -/
  | exists_ (x : Nat)
  /-- `d` refers to a member of type `t` -/
  | member (d : Nat) (t : String)
  /-- the domain slot `name` holds of the referents of `Ds` (all must refer) -/
  | slot (name : String) (Ds : List Nat)
  /-- the role-level condition `φ` holds of `d`'s referent read as a `t` (through the supplied
  role bindings of its typing entry) -/
  | role (d : Nat) (t : String) (φ : SF Term)
  /-- a marker carried by every legitimacy question (`Form.Joint.JInput.legitJF`, `unexcusedJF`): the
  question disputes requirement `r` of type `t` under the variation records `V`.  It holds in every
  situation; it exists so that the well-formedness check `qOK` sees the disputed requirement and
  the records on every route -/
  | disputes (t : String) (r : RReq) (V : List Variation)
  | not (p : JF)
  | and (p q : JF)
  | or (p q : JF)
  deriving DecidableEq, Repr

/-- A polar question with a presupposition. -/
structure JQ where
  pre : JF
  body : JF
  deriving DecidableEq, Repr

/-- **A joint input.** -/
structure JInput where
  pres : Pres
  nDesc : Nat
  cands : List (List (Option Nat))
  reports : List JReport := []
  policy : List (Nat × Cascade.Policy) := []
  rejected : List Nat := []
  constraints : List JF := []
  interp : Interp := ⟨[], [], []⟩
  tdefs : List TypeDef := []
  /-- typing entries: bearer referent, type, role bindings (slot ↦ referent) -/
  typing : List (Nat × String × List (Nat × Nat)) := []
  meanings : List Meaning := []
  contracts : List Contract := []

/-- How a report is treated. -/
inductive Treat where
  | constrains
  | qualifies
  | records
  | rejects
  deriving DecidableEq, Repr

namespace JInput
variable (J : JInput)

def candOf (d : Nat) : List (Option Nat) := if d < J.nDesc then J.cands.getD d [] else [none]

def policyOf (src : Nat) : Cascade.Policy :=
  ((J.policy.find? (fun p => p.1 == src)).map Prod.snd).getD .record

/-- The treatment of a source's reports. -/
def treatOf (src : Nat) : Treat :=
  if src ∈ J.rejected then .rejects
  else match J.policyOf src with
    | .strict => .constrains
    | .ifDenotes => .qualifies
    | .record => .records

def tdefOf (t : String) : Option TypeDef := J.tdefs.find? (fun D => D.name == t)

/-- Necessary conditions for membership in `t`: the interpretation's criteria and the supplied
further conditions. -/
def necSF (t : String) : SF Term :=
  SF.conj (((J.interp.spec t).map (fun T => T.criteria.map rreqSF)).getD [] ++
    [((J.tdefOf t).map TypeDef.nec).getD .tt])

/-- Sufficient conditions for membership in `t` (none if no content is supplied). -/
def suffSF (t : String) : SF Term := ((J.tdefOf t).map TypeDef.suff).getD .ff

def necLf (e : Nat × String × List (Nat × Nat)) : Option Lf := (J.necSF e.2.1).inst (termF e.1 e.2.2)
def suffLf (e : Nat × String × List (Nat × Nat)) : Option Lf := (J.suffSF e.2.1).inst (termF e.1 e.2.2)

def meaningOf (name : String) : Option (SF Arg) := (J.meanings.find? (fun m => m.name == name)).map Meaning.body

/-- The supplied meaning of slot `name` at referent arguments `args`. -/
def slotLf (name : String) (args : List Nat) : Option Lf := (J.meaningOf name).bind (SF.inst (argF args))

/-- The supplied role bindings of bearer `b` as a `t` (its typing entry, unique in a well-formed input by `namesChecks`). -/
def bindingOf (b : Nat) (t : String) : Option (List (Nat × Nat)) :=
  (J.typing.find? (fun e => e.1 == b && e.2.1 == t)).map (fun e => e.2.2)

/-- A role-level condition, read for bearer `b` as a `t`. -/
def roleLf (b : Nat) (t : String) (φ : SF Term) : Option Lf :=
  (J.bindingOf b t).bind (fun β => φ.inst (termF b β))

end JInput

/-! ## Joint situations and their admissibility (declarative) -/

structure JSit where
  ref : Nat → Option Nat
  G : Comp
  v : Val

namespace JInput
variable (J : JInput)

/-- Meaning of a joint formula in one situation, with the slot instances read from `σ`. -/
def jholdsS (s : JSit) (σ : String → List Nat → Prop) : JF → Prop
  | .tt => True
  | .ff => False
  | .denotes d => s.ref d ≠ none
  | .refIs d x => s.ref d = some x
  | .coref d e => ∃ x, s.ref d = some x ∧ s.ref e = some x
  | .attrIs a d val => ∃ b, s.ref d = some b ∧ s.v.attr a b = val
  | .route Ds Es ℓ => J.pres.Ans s.G (Ds.filterMap s.ref) (Es.filterMap s.ref) ℓ
  | .exists_ x => J.pres.Exists s.G x
  | .member d t => ∃ b, s.ref d = some b ∧ s.v.mem b t = true
  | .slot name Ds => match Ds.mapM s.ref with
    | some args => σ name args
    | none => False
  | .role d t φ => ∃ b, s.ref d = some b ∧ ∃ ψ, J.roleLf b t φ = some ψ ∧ ψ.holds J.pres s.G s.v
  | .disputes _ _ _ => True
  | .not p => ¬ jholdsS s σ p
  | .and p q => jholdsS s σ p ∧ jholdsS s σ q
  | .or p q => jholdsS s σ p ∨ jholdsS s σ q

/-- The meaning of joint formulas depends only on the presentation and the typing entries. -/
theorem jholdsS_congr {J' : JInput} (hp : J'.pres = J.pres) (ht : J'.typing = J.typing)
    (s : JSit) (σ : String → List Nat → Prop) : ∀ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ
  | .tt => Iff.rfl
  | .ff => Iff.rfl
  | .denotes _ => Iff.rfl
  | .refIs _ _ => Iff.rfl
  | .coref _ _ => Iff.rfl
  | .attrIs _ _ _ => Iff.rfl
  | .route Ds Es ℓ => by simp only [jholdsS, hp]
  | .exists_ x => by simp only [jholdsS, hp]
  | .member _ _ => Iff.rfl
  | .slot _ _ => Iff.rfl
  | .role d t φ => by simp only [jholdsS, hp, roleLf, bindingOf, ht]
  | .disputes _ _ _ => Iff.rfl
  | .not p => by simp only [jholdsS, jholdsS_congr hp ht s σ p]
  | .and p q => by simp only [jholdsS, jholdsS_congr hp ht s σ p, jholdsS_congr hp ht s σ q]
  | .or p q => by simp only [jholdsS, jholdsS_congr hp ht s σ p, jholdsS_congr hp ht s σ q]

/-- Slot instances read through the supplied meanings. -/
def slotSem (s : JSit) (name : String) (args : List Nat) : Prop :=
  ∃ φ, J.slotLf name args = some φ ∧ φ.holds J.pres s.G s.v

/-- Meaning of a joint formula in one situation, under the supplied slot meanings. -/
def jholds (s : JSit) (φ : JF) : Prop := J.jholdsS s (J.slotSem s) φ

theorem jholds_congr {J' : JInput} (hp : J'.pres = J.pres) (ht : J'.typing = J.typing)
    (hm : J'.meanings = J.meanings) (s : JSit) (φ : JF) : J'.jholds s φ ↔ J.jholds s φ := by
  have : J'.slotSem s = J.slotSem s := by
    funext n args; simp only [slotSem, slotLf, meaningOf, hm, hp]
  simp only [jholds, this]; exact J.jholdsS_congr hp ht s _ φ

def Claim.descs : Claim → List Nat
  | .attr d _ _ => [d]
  | .link d e _ => [d, e]
  | .ident d e _ => [d, e]
  | .cls d _ _ => [d]

/-- The claim's descriptions all refer. -/
def claimDen (s : JSit) (c : Claim) : Prop := ∀ d ∈ Claim.descs c, s.ref d ≠ none

/-- What the claim says of the referents, where they refer. -/
def claimBody (s : JSit) : Claim → Prop
  | .attr d a val => ∀ b, s.ref d = some b → s.v.attr a b = val
  | .link d e p => ∀ x y, s.ref d = some x → s.ref e = some y → (J.pres.Ans s.G [x] [y] 1 ↔ p = true)
  | .ident d e same => ∀ x y, s.ref d = some x → s.ref e = some y → (x = y ↔ same = true)
  | .cls d ty h => ∀ b, s.ref d = some b → s.v.mem b ty = h

/-- **A report under its treatment.**  Constraining: the descriptions refer and the claim holds;
qualified: the claim holds where they refer; recorded or rejected: nothing is imposed. -/
def reportOK (s : JSit) (r : JReport) : Prop :=
  match J.treatOf r.source with
  | .constrains => claimDen s r.claim ∧ J.claimBody s r.claim
  | .qualifies => J.claimBody s r.claim
  | .records => True
  | .rejects => True

/-- One supplied direct generalization step `x ⊑ y` in the edge list `E`. -/
def GStep (E : List (String × String × List (Nat × Nat))) (x y : String) : Prop := ∃ m, (x, y, m) ∈ E

/-- Reachability along `E` with fuel `n`; a step out of `a` removes every edge out of `a`, so a
search never returns to a type it has left. -/
def genR : Nat → List (String × String × List (Nat × Nat)) → String → String → Bool
  | 0, _, a, b => a == b
  | n + 1, E, a, b => a == b || E.any (fun g => g.1 == a && genR n (E.filter (fun g' => g'.1 != a)) g.2.1 b)

theorem gstep_filter_mono {E : List (String × String × List (Nat × Nat))}
    {p : String × String × List (Nat × Nat) → Bool} {a b : String}
    (h : Relation.ReflTransGen (GStep (E.filter p)) a b) : Relation.ReflTransGen (GStep E) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
    obtain ⟨m, hm⟩ := hst
    exact ih.tail ⟨m, (List.mem_filter.1 hm).1⟩

theorem genR_sound : ∀ (n : Nat) (E : List (String × String × List (Nat × Nat))) (a b : String),
    genR n E a b = true → Relation.ReflTransGen (GStep E) a b
  | 0, E, a, b, h => by
    simp only [genR, beq_iff_eq] at h; subst h; exact .refl
  | n + 1, E, a, b, h => by
    simp only [genR, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with rfl | ⟨g, hg, hga, hr⟩
    · exact .refl
    · have ih := genR_sound n _ _ _ hr
      have hmono : Relation.ReflTransGen (GStep E) g.2.1 b := gstep_filter_mono ih
      refine Relation.ReflTransGen.head ⟨g.2.2, ?_⟩ hmono
      subst hga; exact hg

theorem genR_succ : ∀ (n : Nat) (E : List (String × String × List (Nat × Nat))) (a b : String),
    genR n E a b = true → genR (n + 1) E a b = true
  | 0, E, a, b, h => by simp only [genR] at h ⊢; simp [h]
  | n + 1, E, a, b, h => by
    have e1 : genR (n + 1) E a b =
        (a == b || E.any (fun g => g.1 == a && genR n (E.filter (fun g' => g'.1 != a)) g.2.1 b)) := rfl
    have e2 : genR (n + 1 + 1) E a b =
        (a == b || E.any (fun g => g.1 == a && genR (n + 1) (E.filter (fun g' => g'.1 != a)) g.2.1 b)) := rfl
    rw [e1] at h; rw [e2]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨g, hg, hga, hr⟩
    · exact .inl h
    · exact .inr ⟨g, hg, hga, genR_succ n _ _ _ hr⟩

theorem genR_le {n m : Nat} (hnm : n ≤ m) {E : List (String × String × List (Nat × Nat))}
    {a b : String} (h : genR n E a b = true) : genR m E a b = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact genR_succ _ _ _ _ ih

/-- A path either is trivial or leaves `a` once and never returns to `a`'s outgoing steps. -/
theorem gstep_split {E : List (String × String × List (Nat × Nat))} {a b : String}
    (h : Relation.ReflTransGen (GStep E) a b) :
    a = b ∨ ∃ g ∈ E, g.1 = a ∧
      Relation.ReflTransGen (GStep (E.filter (fun g' => g'.1 != a))) g.2.1 b := by
  induction h with
  | refl => exact .inl rfl
  | @tail c d _ hcd ih =>
    obtain ⟨m, hm⟩ := hcd
    by_cases hda : d = a
    · exact .inl hda.symm
    by_cases hca : c = a
    · subst hca; exact .inr ⟨(c, d, m), hm, rfl, .refl⟩
    rcases ih with rfl | ⟨g, hg, hga, hp⟩
    · exact absurd rfl hca
    · refine .inr ⟨g, hg, hga, hp.tail ⟨m, List.mem_filter.2 ⟨hm, ?_⟩⟩⟩
      simpa using hca

theorem genR_complete : ∀ (E : List (String × String × List (Nat × Nat))) (a b : String),
    Relation.ReflTransGen (GStep E) a b → genR E.length E a b = true := by
  intro E
  induction hE : E.length using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    intro a b h
    rcases gstep_split h with rfl | ⟨g, hg, hga, hp⟩
    · cases k <;> simp [genR]
    · have hlt : (E.filter (fun g' => g'.1 != a)).length < k := by
        rw [← hE]; apply List.length_filter_lt_length_iff_exists.2
        exact ⟨g, hg, by simp [hga]⟩
      have hr := ih _ hlt _ rfl _ _ hp
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [genR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact .inr ⟨g, hg, hga, genR_le (by omega) hr⟩

/-- **Generalization closure** used by the joint family: the reflexive–transitive closure of the
supplied direct generalizations (`genStar_iff`).  The Typed layer's `Interp.genB` stays direct; the
joint family applies a generalization chain even when no typing entry names the intermediate types. -/
def genStar (sub sup : String) : Bool := genR J.interp.generalizes.length J.interp.generalizes sub sup

/-- **`genStar` is exactly the generalization closure.** -/
theorem genStar_iff (a b : String) :
    J.genStar a b = true ↔ Relation.ReflTransGen (GStep J.interp.generalizes) a b :=
  ⟨genR_sound _ _ _ _, genR_complete _ _ _⟩

/-- The slot identifications declared by the generalizations' slot maps: slot `i` of `sub` is slot
`j` of `sup`. -/
def slotEdges : List ((String × Nat) × (String × Nat)) :=
  J.interp.generalizes.flatMap (fun g => g.2.2.map (fun ij => ((g.1, ij.1), (g.2.1, ij.2))))

/-- The identifications that apply to bearer `b`: those of generalizations whose specialization is
a type `b` is typed as or a declared supertype of one (a common *subtype* that `b` is not typed as
relates nothing for `b`). -/
def slotEdgesFor (b : Nat) : List ((String × Nat) × (String × Nat)) :=
  J.slotEdges.filter (fun e => J.typing.any (fun en => en.1 == b && J.genStar en.2.1 e.1.1))

/-- One identification step, in either direction. -/
def SlotStep (E : List ((String × Nat) × (String × Nat))) (x y : String × Nat) : Prop :=
  ∃ e ∈ E, (e.1 = x ∧ e.2 = y) ∨ (e.2 = x ∧ e.1 = y)

/-- **The identified class, computed**: absorb, one at a time, an edge touching the class, until
none is left (each step consumes an edge, so the fuel `E.length` suffices; quadratic, not a path
search). -/
def slotComp : Nat → List ((String × Nat) × (String × Nat)) → List (String × Nat) → List (String × Nat)
  | 0, _, S => S
  | n + 1, E, S => match E.find? (fun e => S.contains e.1 || S.contains e.2) with
    | none => S
    | some e => slotComp n (E.erase e) (e.1 :: e.2 :: S)

theorem slotComp_sound (E0 : List ((String × Nat) × (String × Nat))) (a : String × Nat) :
    ∀ (n : Nat) (E : List ((String × Nat) × (String × Nat))) (S : List (String × Nat)),
      (∀ e ∈ E, e ∈ E0) → (∀ x ∈ S, Relation.ReflTransGen (SlotStep E0) a x) →
      ∀ x ∈ slotComp n E S, Relation.ReflTransGen (SlotStep E0) a x
  | 0, _, _, _, hS => hS
  | n + 1, E, S, hE, hS => by
    unfold slotComp
    split
    · exact hS
    · rename_i e he
      have hmem : e ∈ E := List.mem_of_find?_eq_some he
      have htouch := List.find?_some he
      apply slotComp_sound E0 a n (E.erase e)
      · exact fun e' h' => hE e' (List.mem_of_mem_erase h')
      · have he0 := hE e hmem
        simp only [Bool.or_eq_true, List.contains_iff_mem] at htouch
        intro x hx
        simp only [List.mem_cons] at hx
        rcases htouch with h1 | h2
        · rcases hx with rfl | rfl | hx
          · exact hS _ h1
          · exact (hS _ h1).tail ⟨e, he0, .inl ⟨rfl, rfl⟩⟩
          · exact hS x hx
        · rcases hx with rfl | rfl | hx
          · exact (hS _ h2).tail ⟨e, he0, .inr ⟨rfl, rfl⟩⟩
          · exact hS _ h2
          · exact hS x hx

theorem slotComp_closed (E0 : List ((String × Nat) × (String × Nat))) :
    ∀ (n : Nat) (E : List ((String × Nat) × (String × Nat))) (S : List (String × Nat)),
      E.length ≤ n → (∀ e ∈ E0, e ∈ E ∨ (e.1 ∈ S ∧ e.2 ∈ S)) →
      (∀ x ∈ S, x ∈ slotComp n E S) ∧
      ∀ e ∈ E0, (e.1 ∈ slotComp n E S ↔ e.2 ∈ slotComp n E S)
  | 0, E, S, hl, hinv => by
    have hE : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hE
    refine ⟨fun x hx => hx, fun e he => ?_⟩
    rcases hinv e he with h | ⟨h1, h2⟩
    · cases h
    · exact ⟨fun _ => h2, fun _ => h1⟩
  | n + 1, E, S, hl, hinv => by
    unfold slotComp
    split
    · rename_i hnone
      refine ⟨fun x hx => hx, fun e he => ?_⟩
      rcases hinv e he with h | ⟨h1, h2⟩
      · have := List.find?_eq_none.1 hnone e h
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at this
        exact ⟨fun h' => absurd h' this.1, fun h' => absurd h' this.2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
    · rename_i e0 he0
      have hm : e0 ∈ E := List.mem_of_find?_eq_some he0
      have hl' : (E.erase e0).length ≤ n := by
        rw [List.length_erase_of_mem hm]; omega
      have hinv' : ∀ e ∈ E0, e ∈ E.erase e0 ∨ (e.1 ∈ e0.1 :: e0.2 :: S ∧ e.2 ∈ e0.1 :: e0.2 :: S) := by
        intro e he
        rcases hinv e he with h | ⟨h1, h2⟩
        · by_cases heq : e = e0
          · subst heq; exact .inr ⟨by simp, by simp⟩
          · exact .inl ((List.mem_erase_of_ne heq).2 h)
        · exact .inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
      obtain ⟨hk, hc⟩ := slotComp_closed E0 n (E.erase e0) _ hl' hinv'
      exact ⟨fun x hx => hk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), hc⟩

/-- **`slotComp` computes exactly the identified class**: started from `[a]` with all the edges, it
contains `x` iff `x` is reachable from `a` by identification steps in either direction. -/
theorem slotComp_iff (E : List ((String × Nat) × (String × Nat))) (a x : String × Nat) :
    x ∈ slotComp E.length E [a] ↔ Relation.ReflTransGen (SlotStep E) a x := by
  constructor
  · exact slotComp_sound E a _ E [a] (fun e h => h) (fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact .refl) x
  · intro h
    obtain ⟨hk, hc⟩ := slotComp_closed E E.length E [a] le_rfl (fun e he => .inl he)
    have ha : a ∈ slotComp E.length E [a] := hk a (by simp)
    induction h with
    | refl => exact ha
    | tail _ hst ih =>
      obtain ⟨e, he, h1 | h2⟩ := hst
      · rw [← h1.2]; exact (hc e he).1 (h1.1 ▸ ih)
      · rw [← h2.2]; exact (hc e he).2 (h2.1 ▸ ih)

/-- **The same role for bearer `b`**: two type slots are identified, for `b`, by a chain of the
declared slot maps that apply to `b` (`slotEdgesFor`), in either direction (`sameSlot_iff`).
Bindings of one bearer must agree on identified slots. -/
def sameSlot (b : Nat) (x y : String × Nat) : Bool :=
  (slotComp (J.slotEdgesFor b).length (J.slotEdgesFor b) [x]).contains y

theorem sameSlot_iff (b : Nat) (x y : String × Nat) :
    J.sameSlot b x y = true ↔ Relation.ReflTransGen (SlotStep (J.slotEdgesFor b)) x y := by
  rw [sameSlot, List.contains_iff_mem]
  exact slotComp_iff _ x y

/-- The role slots of an interpreted type (typing entries name interpreted types, `declChecks`). -/
def slotsOf (t : String) : List Nat := ((J.interp.spec t).map TypeSpec.slots).getD []

/-- **Exclusion inherited downward** along the generalization closure. -/
def exclStar (a b : String) : Bool :=
  J.interp.exclusive.any (fun p =>
    (J.genStar a p.1 && J.genStar b p.2) || (J.genStar a p.2 && J.genStar b p.1))

/-- **Type content** for the typing entries. -/
def typingOK (s : JSit) : Prop :=
  (∀ e ∈ J.typing, ∀ n, J.necLf e = some n → s.v.mem e.1 e.2.1 = true → n.holds J.pres s.G s.v) ∧
  (∀ e ∈ J.typing, ∀ f, J.suffLf e = some f → f.holds J.pres s.G s.v → s.v.mem e.1 e.2.1 = true) ∧
  (∀ e ∈ J.typing, ∀ e' ∈ J.typing, e.1 = e'.1 → e.2.1 ≠ e'.2.1 → J.exclStar e.2.1 e'.2.1 = true →
      ¬ (s.v.mem e.1 e.2.1 = true ∧ s.v.mem e'.1 e'.2.1 = true)) ∧
  (∀ e ∈ J.typing, ∀ e' ∈ J.typing, e.1 = e'.1 → J.genStar e.2.1 e'.2.1 = true →
      s.v.mem e.1 e.2.1 = true → s.v.mem e'.1 e'.2.1 = true)

/-- Type content depends only on the interpretation, the typing entries and the supplied type
content. -/
theorem typingOK_congr {J' : JInput} (hp : J'.pres = J.pres) (hi : J'.interp = J.interp)
    (ht : J'.typing = J.typing) (hd : J'.tdefs = J.tdefs) (s : JSit) :
    J'.typingOK s ↔ J.typingOK s := by
  have hg : ∀ a b, J'.genStar a b = J.genStar a b := by
    intro a b; simp only [genStar, hi]
  have hx : ∀ a b, J'.exclStar a b = J.exclStar a b := by
    intro a b; simp only [exclStar, hi, hg]
  have hn : ∀ e, J'.necLf e = J.necLf e := by
    intro e; simp only [necLf, necSF, tdefOf, hi, hd]
  have hs : ∀ e, J'.suffLf e = J.suffLf e := by
    intro e; simp only [suffLf, suffSF, tdefOf, hd]
  simp only [typingOK, ht, hx, hg, hn, hs, hp]

/-- **Joint admissibility** (declarative). -/
structure JAdm (s : JSit) : Prop where
  dom : ∀ d, s.ref d ∈ J.candOf d
  exist : ∀ d x, s.ref d = some x → J.pres.Exists s.G x
  comp : J.pres.Completes s.G
  rep : ∀ r ∈ J.reports, J.reportOK s r
  cons : ∀ c ∈ J.constraints, J.jholds s c
  typ : J.typingOK s

open Classical in
/-- The answer of a question in one joint situation. -/
noncomputable def jAns (s : JSit) (q : JQ) : Cascade.Ans :=
  if J.jholds s q.pre then (if J.jholds s q.body then .yes else .no) else .inapplicable

def JPossible (q : JQ) (a : Cascade.Ans) : Prop := ∃ s, J.JAdm s ∧ J.jAns s q = a

open Classical in
/-- **The joint semantic verdict.** -/
noncomputable def jVerdict (q : JQ) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (J.JPossible q .yes), decide (J.JPossible q .no),
    decide (J.JPossible q .inapplicable)⟩

/-! ## Translation for one reference assignment -/

/-- Translate a joint formula for the reference assignment `ρ`, slot instances given by `sl`. -/
def trF (ρ : Nat → Option Nat) (sl : String → List Nat → Lf) : JF → Lf
  | .tt => .tt
  | .ff => .ff
  | .denotes d => if (ρ d).isSome then .tt else .ff
  | .refIs d x => if ρ d = some x then .tt else .ff
  | .coref d e => if (ρ d).isSome && ρ d == ρ e then .tt else .ff
  | .attrIs a d val => match ρ d with
    | some b => if val then .atom (.attr a b) else .not (.atom (.attr a b))
    | none => .ff
  | .route Ds Es ℓ => .atom (.route (Ds.filterMap ρ) (Es.filterMap ρ) ℓ)
  | .exists_ x => .atom (.ex x)
  | .member d t => match ρ d with
    | some b => .atom (.mem b t)
    | none => .ff
  | .slot name Ds => match Ds.mapM ρ with
    | some args => sl name args
    | none => .ff
  | .role d t φ => match ρ d with
    | some b => (J.roleLf b t φ).getD .ff
    | none => .ff
  | .disputes _ _ _ => .tt
  | .not p => .not (trF ρ sl p)
  | .and p q => .and (trF ρ sl p) (trF ρ sl q)
  | .or p q => .or (trF ρ sl p) (trF ρ sl q)

/-- Slot instances through the supplied meanings (`ff` where none is supplied). -/
def slotSupplied (name : String) (args : List Nat) : Lf := (J.slotLf name args).getD .ff

theorem trF_correct (ρ : Nat → Option Nat) (G : Comp) (v : Val) (sl : String → List Nat → Lf)
    (σ : String → List Nat → Prop) (hsl : ∀ n args, (sl n args).holds J.pres G v ↔ σ n args) :
    ∀ φ : JF, J.jholdsS ⟨ρ, G, v⟩ σ φ ↔ (J.trF ρ sl φ).holds J.pres G v
  | .tt => by simp [jholdsS, trF, Lf.holds]
  | .ff => by simp [jholdsS, trF, Lf.holds]
  | .denotes d => by
    simp only [jholdsS, trF]
    cases ρ d <;> simp [Lf.holds]
  | .refIs d x => by
    simp only [jholdsS, trF]
    split <;> simp_all [Lf.holds]
  | .coref d e => by
    simp only [jholdsS, trF]
    cases h1 : ρ d with
    | none => simp [Lf.holds]
    | some x =>
      cases h2 : ρ e with
      | none => simp [Lf.holds]
      | some y =>
        by_cases hxy : x = y
        · subst hxy; simp [Lf.holds]
        · simp [Lf.holds, hxy, Ne.symm hxy]
  | .attrIs a d val => by
    simp only [jholdsS, trF]
    cases ρ d with
    | none => simp [Lf.holds]
    | some b => cases val <;> simp [Lf.holds, Pres.AHolds]
  | .route Ds Es ℓ => by simp [jholdsS, trF, Lf.holds, Pres.AHolds]
  | .exists_ x => by simp [jholdsS, trF, Lf.holds, Pres.AHolds]
  | .member d t => by
    simp only [jholdsS, trF]
    cases ρ d <;> simp [Lf.holds, Pres.AHolds]
  | .slot name Ds => by
    simp only [jholdsS, trF]
    cases Ds.mapM ρ with
    | none => simp [Lf.holds]
    | some args => exact (hsl name args).symm
  | .role d t φ => by
    simp only [jholdsS, trF]
    cases ρ d with
    | none => simp [Lf.holds]
    | some b =>
      simp only [exists_eq_left', Option.some.injEq]
      cases h : J.roleLf b t φ with
      | none => simp [Lf.holds]
      | some ψ => simp
  | .disputes _ _ _ => by simp [jholdsS, trF, Lf.holds]
  | .not p => by simp only [jholdsS, trF, Lf.holds, trF_correct ρ G v sl σ hsl p]
  | .and p q => by
    simp only [jholdsS, trF, Lf.holds, trF_correct ρ G v sl σ hsl p, trF_correct ρ G v sl σ hsl q]
  | .or p q => by
    simp only [jholdsS, trF, Lf.holds, trF_correct ρ G v sl σ hsl p, trF_correct ρ G v sl σ hsl q]

theorem slotSupplied_holds (ρ : Nat → Option Nat) (G : Comp) (v : Val) (n : String) (args : List Nat) :
    (J.slotSupplied n args).holds J.pres G v ↔ J.slotSem ⟨ρ, G, v⟩ n args := by
  unfold slotSupplied slotSem
  cases J.slotLf n args <;> simp [Lf.holds]

/-- Translation under the supplied meanings is correct. -/
theorem trF_supplied (ρ : Nat → Option Nat) (G : Comp) (v : Val) (φ : JF) :
    J.jholds ⟨ρ, G, v⟩ φ ↔ (J.trF ρ J.slotSupplied φ).holds J.pres G v :=
  J.trF_correct ρ G v _ _ (fun n args => J.slotSupplied_holds ρ G v n args) φ

/-- A literal. -/
def lit (a : Atom) (b : Bool) : Lf := if b then .atom a else .not (.atom a)

theorem lit_holds {P : Pres} {G : Comp} {v : Val} {a : Atom} {b : Bool} :
    (lit a b).holds P G v ↔ (P.AHolds G v a ↔ b = true) := by
  cases b <;> simp [lit, Lf.holds]

/-- The claim, for the reference assignment `ρ`, where its descriptions refer. -/
def bodyLf (ρ : Nat → Option Nat) : Claim → Lf
  | .attr d a val => match ρ d with
    | some b => lit (.attr a b) val
    | none => .tt
  | .link d e p => match ρ d, ρ e with
    | some x, some y => lit (.route [x] [y] 1) p
    | _, _ => .tt
  | .ident d e same => match ρ d, ρ e with
    | some x, some y => if decide (x = y) = same then .tt else .ff
    | _, _ => .tt
  | .cls d ty h => match ρ d with
    | some b => lit (.mem b ty) h
    | none => .tt

def denB (ρ : Nat → Option Nat) (c : Claim) : Bool := (Claim.descs c).all (fun d => (ρ d).isSome)

def reportLf (ρ : Nat → Option Nat) (r : JReport) : Lf :=
  match J.treatOf r.source with
  | .constrains => if denB ρ r.claim then bodyLf ρ r.claim else .ff
  | .qualifies => bodyLf ρ r.claim
  | .records => .tt
  | .rejects => .tt

theorem claimDen_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (c : Claim) :
    claimDen ⟨ρ, G, v⟩ c ↔ denB ρ c = true := by
  simp only [claimDen, denB, List.all_eq_true, ne_eq, Option.isSome_iff_ne_none]

theorem claimBody_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (c : Claim) :
    J.claimBody ⟨ρ, G, v⟩ c ↔ (bodyLf ρ c).holds J.pres G v := by
  cases c with
  | attr d a val =>
    simp only [claimBody, bodyLf]
    cases ρ d with
    | none => simp [Lf.holds]
    | some b => cases val <;> simp [lit_holds, Pres.AHolds]
  | link d e p =>
    simp only [claimBody, bodyLf]
    cases ρ d <;> cases ρ e <;> simp [Lf.holds, lit_holds, Pres.AHolds]
  | ident d e same =>
    simp only [claimBody, bodyLf]
    cases ρ d <;> cases ρ e <;> simp [Lf.holds]
    rename_i x y
    cases same <;> by_cases h : x = y <;> simp [h, Lf.holds]
  | cls d ty h =>
    simp only [claimBody, bodyLf]
    cases ρ d with
    | none => simp [Lf.holds]
    | some b => cases h <;> simp [lit_holds, Pres.AHolds]

theorem reportOK_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (r : JReport) :
    J.reportOK ⟨ρ, G, v⟩ r ↔ (J.reportLf ρ r).holds J.pres G v := by
  unfold reportOK reportLf
  cases J.treatOf r.source with
  | constrains =>
    simp only [claimDen_iff, J.claimBody_iff]
    cases denB ρ r.claim <;> simp [Lf.holds]
  | qualifies => exact J.claimBody_iff ρ G v r.claim
  | records => simp [Lf.holds]
  | rejects => simp [Lf.holds]

/-- Type content of one entry, as a formula. -/
def entryLf (e : Nat × String × List (Nat × Nat)) : Lf :=
  .and (match J.necLf e with
      | some n => Lf.imp (.atom (.mem e.1 e.2.1)) n
      | none => .tt)
    (match J.suffLf e with
      | some f => Lf.imp f (.atom (.mem e.1 e.2.1))
      | none => .tt)

/-- Incompatibility and generalization between two entries, as a formula. -/
def pairLf (e e' : Nat × String × List (Nat × Nat)) : Lf :=
  .and (if e.1 = e'.1 ∧ e.2.1 ≠ e'.2.1 ∧ J.exclStar e.2.1 e'.2.1 = true then
      .not (.and (.atom (.mem e.1 e.2.1)) (.atom (.mem e'.1 e'.2.1))) else .tt)
    (if e.1 = e'.1 ∧ J.genStar e.2.1 e'.2.1 = true then
      Lf.imp (.atom (.mem e.1 e.2.1)) (.atom (.mem e'.1 e'.2.1)) else .tt)

def typingLf : Lf :=
  Lf.conj (J.typing.map J.entryLf ++ J.typing.flatMap (fun e => J.typing.map (J.pairLf e)))

theorem typingOK_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) :
    J.typingOK ⟨ρ, G, v⟩ ↔ J.typingLf.holds J.pres G v := by
  simp only [typingLf, Lf.holds_conj, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ p (⟨e, he, rfl⟩ | ⟨e, he, e', he', rfl⟩)
    · simp only [entryLf, Lf.holds]
      refine ⟨?_, ?_⟩
      · cases hn : J.necLf e with
        | none => trivial
        | some n => exact Lf.holds_imp.2 (fun hm => h1 e he n hn hm)
      · cases hf : J.suffLf e with
        | none => trivial
        | some f => exact Lf.holds_imp.2 (fun hs => h2 e he f hf hs)
    · simp only [pairLf, Lf.holds]
      refine ⟨?_, ?_⟩
      · split
        · rename_i hc; exact fun hm => h3 e he e' he' hc.1 hc.2.1 hc.2.2 hm
        · trivial
      · split
        · rename_i hc; exact Lf.holds_imp.2 (fun hm => h4 e he e' he' hc.1 hc.2 hm)
        · trivial
  · intro h
    refine ⟨fun e he n hn hm => ?_, fun e he f hf hs => ?_, fun e he e' he' h1 h2 h3 hm => ?_,
      fun e he e' he' h1 h2 hm => ?_⟩
    · have := (h _ (Or.inl ⟨e, he, rfl⟩))
      simp only [entryLf, Lf.holds, hn] at this
      exact Lf.holds_imp.1 this.1 hm
    · have := (h _ (Or.inl ⟨e, he, rfl⟩))
      simp only [entryLf, Lf.holds, hf] at this
      exact Lf.holds_imp.1 this.2 hs
    · have := (h _ (Or.inr ⟨e, he, e', he', rfl⟩))
      simp only [pairLf, Lf.holds] at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h1, h2, h3⟩ :
        e.1 = e'.1 ∧ e.2.1 ≠ e'.2.1 ∧ J.exclStar e.2.1 e'.2.1 = true))] at this
      exact this.1 hm
    · have := (h _ (Or.inr ⟨e, he, e', he', rfl⟩))
      simp only [pairLf, Lf.holds] at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h1, h2⟩ :
        e.1 = e'.1 ∧ J.genStar e.2.1 e'.2.1 = true))] at this
      exact Lf.holds_imp.1 this.2 hm

/-- Denoted referents exist. -/
def existLf (ρ : Nat → Option Nat) : Lf :=
  Lf.conj ((List.range J.nDesc).filterMap (fun d => (ρ d).map (fun x => .atom (.ex x))))

/-- **All joint constraints for the reference assignment `ρ`.** -/
def consLf (ρ : Nat → Option Nat) : Lf :=
  Lf.conj [J.existLf ρ, Lf.conj (J.reports.map (J.reportLf ρ)),
    Lf.conj (J.constraints.map (J.trF ρ J.slotSupplied)), J.typingLf]

theorem candOf_out {d : Nat} (h : J.nDesc ≤ d) : J.candOf d = [none] := by
  simp [candOf]; omega

/-- **The semantic correspondence**: a joint situation is admissible iff its reference is drawn
from the candidate lists, its completion completes the presentation, and it satisfies the
translated constraints of its own reference assignment. -/
theorem JAdm_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) :
    J.JAdm ⟨ρ, G, v⟩ ↔ (∀ d, ρ d ∈ J.candOf d) ∧ J.pres.Completes G ∧ (J.consLf ρ).holds J.pres G v := by
  simp only [consLf, Lf.holds_conj, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨hdom, hex, hc, hrep, hcons, htyp⟩
    refine ⟨hdom, hc, ?_, fun r hr => (J.reportOK_iff ρ G v r).1 (hrep r hr),
      fun c hc' => (J.trF_supplied ρ G v c).1 (hcons c hc'), (J.typingOK_iff ρ G v).1 htyp⟩
    simp only [existLf, Lf.holds_conj, List.mem_filterMap, List.mem_range]
    rintro p ⟨d, -, hp⟩
    cases hd : ρ d with
    | none => simp [hd] at hp
    | some x =>
      simp only [hd, Option.map_some, Option.some.injEq] at hp; subst hp
      exact hex d x hd
  · rintro ⟨hdom, hc, hex, hrep, hcons, htyp⟩
    refine ⟨hdom, fun d x hd => ?_, hc, fun r hr => (J.reportOK_iff ρ G v r).2 (hrep r hr),
      fun c hc' => (J.trF_supplied ρ G v c).2 (hcons c hc'), (J.typingOK_iff ρ G v).2 htyp⟩
    have hd' : ρ d = some x := hd
    by_cases hdn : d < J.nDesc
    · simp only [existLf, Lf.holds_conj, List.mem_filterMap, List.mem_range] at hex
      exact hex (Lf.atom (.ex x)) ⟨d, hdn, by simp [hd']⟩
    · have := hdom d
      rw [J.candOf_out (by omega), List.mem_singleton, hd'] at this; cases this

/-! ## Reference assignments -/

/-- All reference assignments drawn from the candidate lists. -/
def refChoices : List (List (Option Nat)) := ((List.range J.nDesc).map J.candOf).sections

def rhoOf (l : List (Option Nat)) (d : Nat) : Option Nat := l.getD d none

theorem rhoOf_dom {l : List (Option Nat)} (hl : l ∈ J.refChoices) : ∀ d, rhoOf l d ∈ J.candOf d := by
  intro d
  rw [refChoices, List.mem_sections] at hl
  have hlen := hl.length_eq
  simp only [List.length_map, List.length_range] at hlen
  by_cases hd : d < J.nDesc
  · have := (List.forall₂_iff_get.1 hl).2 d (by omega) (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
    simp only [rhoOf]
    rw [Pres.getD_in (by omega)]; exact this
  · rw [J.candOf_out (by omega)]
    simp only [rhoOf, List.mem_singleton]
    exact Pres.getD_out (by omega)

theorem rho_mem {ρ : Nat → Option Nat} (hρ : ∀ d, ρ d ∈ J.candOf d) :
    (List.range J.nDesc).map ρ ∈ J.refChoices ∧ rhoOf ((List.range J.nDesc).map ρ) = ρ := by
  refine ⟨?_, funext fun d => ?_⟩
  · rw [refChoices, List.mem_sections]
    exact List.forall₂_map_right_iff.2 (List.forall₂_map_left_iff.2
      (List.forall₂_same.2 (fun d _ => hρ d)))
  · by_cases hd : d < J.nDesc
    · simp only [rhoOf]; rw [Pres.getD_in (by simpa using hd)]; simp
    · have := hρ d
      rw [J.candOf_out (by omega), List.mem_singleton] at this
      simp only [rhoOf, this]
      exact Pres.getD_out (by simp; omega)

/-! ## The procedure -/

/-- The possible answers for one reference assignment. -/
def possRho (q : JQ) (l : List (Option Nat)) : Cascade.Poss :=
  let ρ := rhoOf l
  let C := J.consLf ρ
  let pre := J.trF ρ J.slotSupplied q.pre
  let body := J.trF ρ J.slotSupplied q.body
  ⟨J.pres.sat (C.and (pre.and body)), J.pres.sat (C.and (pre.and body.not)), J.pres.sat (C.and pre.not)⟩

def possAll (q : JQ) : Cascade.Poss :=
  J.refChoices.foldr (fun l p => Cascade.Poss.join (J.possRho q l) p) ⟨false, false, false⟩

theorem possAll_yes (q : JQ) : (J.possAll q).yes = true ↔ ∃ l ∈ J.refChoices, (J.possRho q l).yes = true := by
  unfold possAll
  induction J.refChoices with
  | nil => simp
  | cons l L ih =>
    rw [List.foldr_cons]
    show ((J.possRho q l).yes || (List.foldr (fun l p => Cascade.Poss.join (J.possRho q l) p) _ L).yes) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

theorem possAll_no (q : JQ) : (J.possAll q).no = true ↔ ∃ l ∈ J.refChoices, (J.possRho q l).no = true := by
  unfold possAll
  induction J.refChoices with
  | nil => simp
  | cons l L ih =>
    rw [List.foldr_cons]
    show ((J.possRho q l).no || (List.foldr (fun l p => Cascade.Poss.join (J.possRho q l) p) _ L).no) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

theorem possAll_inap (q : JQ) : (J.possAll q).inap = true ↔ ∃ l ∈ J.refChoices, (J.possRho q l).inap = true := by
  unfold possAll
  induction J.refChoices with
  | nil => simp
  | cons l L ih =>
    rw [List.foldr_cons]
    show ((J.possRho q l).inap || (List.foldr (fun l p => Cascade.Poss.join (J.possRho q l) p) _ L).inap) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

theorem jPossible_iff (hs : J.pres.struct = true) (q : JQ) (a : Cascade.Ans) :
    J.JPossible q a ↔ ∃ l ∈ J.refChoices,
      (match a with
        | .yes => (J.possRho q l).yes
        | .no => (J.possRho q l).no
        | .inapplicable => (J.possRho q l).inap) = true := by
  constructor
  · rintro ⟨⟨ρ, G, v⟩, hA, ha⟩
    obtain ⟨hdom, hG, hC⟩ := (J.JAdm_iff ρ G v).1 hA
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    simp only [possRho, hρ]
    unfold jAns at ha
    have hp := J.trF_supplied ρ G v q.pre
    have hb := J.trF_supplied ρ G v q.body
    cases a with
    | yes =>
      rw [J.pres.sat_iff hs]
      split at ha
      · split at ha
        · exact ⟨G, v, hG, hC, (hp.1 (by assumption)), (hb.1 (by assumption))⟩
        · cases ha
      · cases ha
    | no =>
      rw [J.pres.sat_iff hs]
      split at ha
      · split at ha
        · cases ha
        · exact ⟨G, v, hG, hC, (hp.1 (by assumption)), fun h => (by assumption : ¬ _) (hb.2 h)⟩
      · cases ha
    | inapplicable =>
      rw [J.pres.sat_iff hs]
      split at ha
      · split at ha <;> cases ha
      · exact ⟨G, v, hG, hC, fun h => (by assumption : ¬ _) (hp.2 h)⟩
  · rintro ⟨l, hl, h⟩
    have hdom := J.rhoOf_dom hl
    simp only [possRho] at h
    cases a with
    | yes =>
      obtain ⟨G, v, hG, hC, hp, hb⟩ := (J.pres.sat_iff hs _).1 h
      refine ⟨⟨rhoOf l, G, v⟩, (J.JAdm_iff _ G v).2 ⟨hdom, hG, hC⟩, ?_⟩
      unfold jAns
      rw [ite_eq_left ((J.trF_supplied _ G v q.pre).2 hp), ite_eq_left ((J.trF_supplied _ G v q.body).2 hb)]
    | no =>
      obtain ⟨G, v, hG, hC, hp, hb⟩ := (J.pres.sat_iff hs _).1 h
      refine ⟨⟨rhoOf l, G, v⟩, (J.JAdm_iff _ G v).2 ⟨hdom, hG, hC⟩, ?_⟩
      unfold jAns
      rw [ite_eq_left ((J.trF_supplied _ G v q.pre).2 hp),
        ite_eq_right (fun h' => hb ((J.trF_supplied _ G v q.body).1 h'))]
    | inapplicable =>
      obtain ⟨G, v, hG, hC, hp⟩ := (J.pres.sat_iff hs _).1 h
      refine ⟨⟨rhoOf l, G, v⟩, (J.JAdm_iff _ G v).2 ⟨hdom, hG, hC⟩, ?_⟩
      unfold jAns
      rw [ite_eq_right (fun h' => hp ((J.trF_supplied _ G v q.pre).1 h'))]

/-! ## Needs: what must be supplied before the question is answered -/

/-- The slot occurrences of a joint formula: name and argument descriptions. -/
def _root_.Form.Joint.JF.slotOccs : JF → List (String × List Nat)
  | .slot name Ds => [(name, Ds)]
  | .not p => JF.slotOccs p
  | .and p q => JF.slotOccs p ++ JF.slotOccs q
  | .or p q => JF.slotOccs p ++ JF.slotOccs q
  | _ => []

/-- The slot instances a joint formula reads under reference assignment `ρ` (occurrences whose
argument descriptions all refer; a slot over a non-referring description is false by the
semantics, `jholdsS`, not by a default). -/
def instsF (ρ : Nat → Option Nat) (φ : JF) : List (String × List Nat) :=
  (JF.slotOccs φ).filterMap (fun p => (p.2.mapM ρ).map (fun a => (p.1, a)))

/-- The membership atoms of a formula. -/
def _root_.Form.Lf.memOf (φ : Lf) : List (Nat × String) :=
  φ.atoms.filterMap (fun a => match a with
    | .mem b t => some (b, t)
    | _ => none)

theorem _root_.Form.Lf.mem_memOf {φ : Lf} {b : Nat} {t : String} :
    (b, t) ∈ φ.memOf ↔ Atom.mem b t ∈ φ.atoms := by
  unfold Lf.memOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> simp at h
    obtain ⟨rfl, rfl⟩ := h; exact ha
  · intro h; exact ⟨_, h, rfl⟩

/-- A missing or unusable item, named. -/
inductive JNeed where
  /-- no meaning is supplied for the domain slot -/
  | meaning (name : String)
  /-- the supplied meaning of the slot cannot be instantiated at these referent arguments (it
  names an argument position the instance does not have): unusable supply, never read as false -/
  | meaningAt (name : String) (args : List Nat)
  /-- no typing entry (type content with role bindings) is supplied for a referent and a type that
  the engine reads it as, or that is a declared supertype of a type it has, or needs, an entry
  for -/
  | typeContent (b : Nat) (t : String)
  /-- a typing entry's content cannot be instantiated (a role slot is unbound) -/
  | binding (b : Nat) (t : String)
  /-- slot `slot` of the bearer's `t` entry is unbound although the interpretation identifies it
  with a slot of the same bearer bound to `x` — the one referent it may be bound to (named, not
  malformed) -/
  | slotBinding (b : Nat) (t : String) (slot : Nat) (x : Nat)
  /-- membership of `b` in `t` is read, but `t` has no entry for `b` and the slot maps of `t` and
  its supertypes would identify roles that `b`'s bindings give different referents: no entry for
  `t` could be supplied without making the input malformed.  The reading cannot be completed; it
  is named, not answered -/
  | noCoherentEntry (b : Nat) (t : String)
  deriving DecidableEq, Repr

def JF.slots : JF → List String
  | .slot name _ => [name]
  | .not p => JF.slots p
  | .and p q => JF.slots p ++ JF.slots q
  | .or p q => JF.slots p ++ JF.slots q
  | _ => []

def JF.members : JF → List (Nat × String)
  | .member d t => [(d, t)]
  | .role d t _ => [(d, t)]
  | .not p => JF.members p
  | .and p q => JF.members p ++ JF.members q
  | .or p q => JF.members p ++ JF.members q
  | _ => []

/-- The role-level readings of a joint formula. -/
def JF.roles : JF → List (Nat × String × SF Term)
  | .role d t φ => [(d, t, φ)]
  | .not p => JF.roles p
  | .and p q => JF.roles p ++ JF.roles q
  | .or p q => JF.roles p ++ JF.roles q
  | _ => []

/-- Some typing entry reads referent `b` as a `t`. -/
def hasEntry (b : Nat) (t : String) : Bool := J.typing.any (fun e => e.1 == b && e.2.1 == t)

/-- **The formula the engine evaluates** for `q` under the reference assignment of `l`: the joint
constraints (existence, reports under their treatments, constraints through the supplied meanings,
type content) together with the translated presupposition and body.  The three formulas `possRho`
passes to `Form.Pres.sat` have exactly its atoms. -/
def engineLf (q : JQ) (l : List (Option Nat)) : Lf :=
  (J.consLf (rhoOf l)).and ((J.trF (rhoOf l) J.slotSupplied q.pre).and (J.trF (rhoOf l) J.slotSupplied q.body))

/-- **What `possRho` decides**: the three formulas whose atoms `possRho_atoms` relates to
`engineLf`. -/
theorem possRho_eq (q : JQ) (l : List (Option Nat)) :
    J.possRho q l =
      ⟨J.pres.sat ((J.consLf (rhoOf l)).and ((J.trF (rhoOf l) J.slotSupplied q.pre).and
          (J.trF (rhoOf l) J.slotSupplied q.body))),
       J.pres.sat ((J.consLf (rhoOf l)).and ((J.trF (rhoOf l) J.slotSupplied q.pre).and
          (J.trF (rhoOf l) J.slotSupplied q.body).not)),
       J.pres.sat ((J.consLf (rhoOf l)).and (J.trF (rhoOf l) J.slotSupplied q.pre).not)⟩ := rfl

/-- **`engineLf` is what the engine evaluates**: every atom of the
three formulas that `possRho` passes to `Form.Pres.sat` (`possRho_eq`) is an atom of `engineLf`,
and conversely. -/
theorem possRho_atoms (q : JQ) (l : List (Option Nat)) (a : Atom) :
    (a ∈ ((J.consLf (rhoOf l)).and ((J.trF (rhoOf l) J.slotSupplied q.pre).and
        (J.trF (rhoOf l) J.slotSupplied q.body))).atoms ∨
      a ∈ ((J.consLf (rhoOf l)).and ((J.trF (rhoOf l) J.slotSupplied q.pre).and
        (J.trF (rhoOf l) J.slotSupplied q.body).not)).atoms ∨
      a ∈ ((J.consLf (rhoOf l)).and (J.trF (rhoOf l) J.slotSupplied q.pre).not).atoms) ↔
    a ∈ (J.engineLf q l).atoms := by
  simp only [engineLf, Lf.atoms, List.mem_append]
  tauto

/-- The membership atoms of the formula the engine evaluates, over all reference assignments. -/
def memAtoms (q : JQ) : List (Nat × String) := J.refChoices.flatMap (fun l => (J.engineLf q l).memOf)

/-- The slot instances the engine reads (question and constraints), over all reference
assignments. -/
def slotInsts (q : JQ) : List (String × List Nat) :=
  J.refChoices.flatMap (fun l => (q.pre :: q.body :: J.constraints).flatMap (instsF (rhoOf l)))

/-- Would an entry for `t` make `b`'s existing bindings disagree?  (The slot maps out of `t` and
its supertypes, added to those that already apply to `b`.) -/
def wouldConflict (b : Nat) (t : String) : Bool :=
  let E := J.slotEdgesFor b ++ J.slotEdges.filter (fun ed => J.genStar t ed.1.1)
  let ents := J.typing.filter (fun e => e.1 == b)
  ents.any (fun e1 => e1.2.2.any (fun p1 =>
    let cls := slotComp E.length E [(e1.2.1, p1.1)]
    ents.any (fun e2 => e2.2.2.any (fun p2 =>
      !(e1 == e2 && p1.1 == p2.1) && decide ((e2.2.1, p2.1) ∈ cls) && p1.2 != p2.2))))

/-- The item named for a membership `b ∈ t` the engine reads without an entry. -/
def missingEntry (b : Nat) (t : String) : JNeed :=
  if J.wouldConflict b t then JNeed.noCoherentEntry b t else JNeed.typeContent b t

/-- **The missing or unusable items** for question `q` (and the supplied constraints).  The
coverage is stated and proved against what the engine reads (`needs_nil_slot`, `needs_nil_role`,
`needs_nil_mem`): a slot without a meaning; a meaning that cannot be instantiated at an instance
the engine reads; a role reading or a typing entry whose content cannot be instantiated; and every
membership atom of the formula the engine evaluates — in the question, the constraints and the slot
meanings they use, the role content, the reports (classification claims included) and the type
content — without a typing entry supplying content.  A missing or unusable item is never read as
false: the procedures decline instead. -/
def needsBase (q : JQ) : List JNeed :=
  let fs := q.pre :: q.body :: J.constraints
  (((fs.flatMap JF.slots).filter (fun n => (J.meaningOf n).isNone)).map JNeed.meaning ++
  ((J.slotInsts q).filterMap (fun p =>
      if (J.meaningOf p.1).isSome && (J.slotLf p.1 p.2).isNone then some (JNeed.meaningAt p.1 p.2)
      else none)) ++
  ((fs.flatMap JF.members).flatMap (fun p => (J.candOf p.1).filterMap (fun o => match o with
      | some b => if J.hasEntry b p.2 then none else some (J.missingEntry b p.2)
      | none => none))) ++
  ((fs.flatMap JF.roles).flatMap (fun r => (J.candOf r.1).filterMap (fun o => match o with
      | some b => if J.hasEntry b r.2.1 && (J.roleLf b r.2.1 r.2.2).isNone then some (JNeed.binding b r.2.1)
          else none
      | none => none))) ++
  ((J.memAtoms q).filterMap (fun p =>
      if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2))) ++
  (J.typing.filter (fun e => (J.necLf e).isNone || (J.suffLf e).isNone)).map
    (fun e => JNeed.binding e.1 e.2.1) ++
  J.typing.flatMap (fun e => (J.interp.specs.map TypeSpec.name).filterMap (fun t' =>
    if t' != e.2.1 && J.genStar e.2.1 t' && !J.hasEntry e.1 t' then some (JNeed.typeContent e.1 t')
    else none)) ++
  J.typing.flatMap (fun e => (J.slotsOf e.2.1).filterMap (fun j =>
    if !(e.2.2.any (fun p => p.1 == j)) &&
        J.typing.any (fun e' => e'.1 == e.1 && e'.2.2.any (fun p' => J.sameSlot e.1 (e.2.1, j) (e'.2.1, p'.1)))
    then some (JNeed.slotBinding e.1 e.2.1 j (((J.typing.filter (fun e' => e'.1 == e.1)).flatMap (fun e' =>
      e'.2.2.filter (fun p' => J.sameSlot e.1 (e.2.1, j) (e'.2.1, p'.1)))).map Prod.snd |>.headD 0))
    else none)))

/-- The declared supertypes of `t` lacking an entry for `b`, named with a needed entry for `t`
(obligations are named for the whole chain at once). -/
def supNeed : JNeed → List JNeed
  | .typeContent b t => (J.interp.specs.map TypeSpec.name).filterMap (fun t' =>
      if t' != t && J.genStar t t' && !J.hasEntry b t' then some (J.missingEntry b t') else none)
  | _ => []

/-- **What is missing for `q`**, every item named once. -/
def needs (q : JQ) : List JNeed := (J.needsBase q ++ (J.needsBase q).flatMap J.supNeed).dedup

/-! ### Coverage of `needs`, proved -/

theorem slotOccs_slots : ∀ (φ : JF) {n : String} {Ds : List Nat}, (n, Ds) ∈ JF.slotOccs φ → n ∈ JF.slots φ
  | .slot _ _, _, _, h => by simp [JF.slotOccs, JF.slots] at h ⊢; exact h.1
  | .not p, _, _, h => by simp only [JF.slotOccs, JF.slots] at h ⊢; exact slotOccs_slots p h
  | .and p q, _, _, h => by
    simp only [JF.slotOccs, JF.slots, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (slotOccs_slots p h)
    · exact Or.inr (slotOccs_slots q h)
  | .or p q, _, _, h => by
    simp only [JF.slotOccs, JF.slots, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (slotOccs_slots p h)
    · exact Or.inr (slotOccs_slots q h)
  | .tt, _, _, h => by simp [JF.slotOccs] at h
  | .ff, _, _, h => by simp [JF.slotOccs] at h
  | .denotes _, _, _, h => by simp [JF.slotOccs] at h
  | .refIs _ _, _, _, h => by simp [JF.slotOccs] at h
  | .coref _ _, _, _, h => by simp [JF.slotOccs] at h
  | .attrIs _ _ _, _, _, h => by simp [JF.slotOccs] at h
  | .route _ _ _, _, _, h => by simp [JF.slotOccs] at h
  | .exists_ _, _, _, h => by simp [JF.slotOccs] at h
  | .member _ _, _, _, h => by simp [JF.slotOccs] at h
  | .role _ _ _, _, _, h => by simp [JF.slotOccs] at h
  | .disputes _ _ _, _, _, h => by simp [JF.slotOccs] at h

theorem instsF_slots {ρ : Nat → Option Nat} {φ : JF} {p : String × List Nat} (h : p ∈ instsF ρ φ) :
    p.1 ∈ JF.slots φ := by
  unfold instsF at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨n, Ds⟩, hm, he⟩ := h
  cases e : Ds.mapM ρ with
  | none => simp [e] at he
  | some a =>
    simp only [e, Option.map_some, Option.some.injEq] at he
    subst he
    exact slotOccs_slots φ hm

theorem roles_members : ∀ (φ : JF) {d : Nat} {t : String} {ψ : SF Term},
    (d, t, ψ) ∈ JF.roles φ → (d, t) ∈ JF.members φ
  | .role _ _ _, _, _, _, h => by simp [JF.roles, JF.members] at h ⊢; exact ⟨h.1, h.2.1⟩
  | .not p, _, _, _, h => by simp only [JF.roles, JF.members] at h ⊢; exact roles_members p h
  | .and p q, _, _, _, h => by
    simp only [JF.roles, JF.members, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (roles_members p h)
    · exact Or.inr (roles_members q h)
  | .or p q, _, _, _, h => by
    simp only [JF.roles, JF.members, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (roles_members p h)
    · exact Or.inr (roles_members q h)
  | .tt, _, _, _, h => by simp [JF.roles] at h
  | .ff, _, _, _, h => by simp [JF.roles] at h
  | .denotes _, _, _, _, h => by simp [JF.roles] at h
  | .refIs _ _, _, _, _, h => by simp [JF.roles] at h
  | .coref _ _, _, _, _, h => by simp [JF.roles] at h
  | .attrIs _ _ _, _, _, _, h => by simp [JF.roles] at h
  | .route _ _ _, _, _, _, h => by simp [JF.roles] at h
  | .exists_ _, _, _, _, h => by simp [JF.roles] at h
  | .member _ _, _, _, _, h => by simp [JF.roles] at h
  | .slot _ _, _, _, _, h => by simp [JF.roles] at h
  | .disputes _ _ _, _, _, _, h => by simp [JF.roles] at h

theorem needs_base_nil {q : JQ} (h : J.needs q = []) : J.needsBase q = [] := by
  unfold needs at h
  simp only [List.dedup_eq_nil, List.append_eq_nil_iff] at h
  exact h.1

set_option maxHeartbeats 1000000 in
/-- The segments of `needs`, each empty when `needs` is. -/
theorem needs_nil {q : JQ} (h : J.needs q = []) :
    (∀ φ ∈ q.pre :: q.body :: J.constraints, ∀ n ∈ JF.slots φ, (J.meaningOf n).isSome = true) ∧
    (∀ p ∈ J.slotInsts q, (J.meaningOf p.1).isSome = true → (J.slotLf p.1 p.2).isSome = true) ∧
    (∀ φ ∈ q.pre :: q.body :: J.constraints, ∀ m ∈ JF.members φ, ∀ b, some b ∈ J.candOf m.1 →
      J.hasEntry b m.2 = true) ∧
    (∀ φ ∈ q.pre :: q.body :: J.constraints, ∀ r ∈ JF.roles φ, ∀ b, some b ∈ J.candOf r.1 →
      J.hasEntry b r.2.1 = true → (J.roleLf b r.2.1 r.2.2).isSome = true) ∧
    (∀ m ∈ J.memAtoms q, J.hasEntry m.1 m.2 = true) ∧
    (∀ e ∈ J.typing, (J.necLf e).isSome = true ∧ (J.suffLf e).isSome = true) ∧
    (∀ e ∈ J.typing, ∀ t' ∈ J.interp.specs.map TypeSpec.name, t' ≠ e.2.1 → J.genStar e.2.1 t' = true →
      J.hasEntry e.1 t' = true) ∧
    (∀ e ∈ J.typing, ∀ j ∈ J.slotsOf e.2.1, (∃ e' ∈ J.typing, e'.1 = e.1 ∧ ∃ p' ∈ e'.2.2,
      J.sameSlot e.1 (e.2.1, j) (e'.2.1, p'.1) = true) → e.2.2.any (fun p => p.1 == j) = true) := by
  replace h := J.needs_base_nil h
  unfold needsBase at h
  simp only [List.dedup_eq_nil, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.filterMap_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_flatMap] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ n hn
    have := h1 n ⟨φ, hφ, hn⟩
    cases e : J.meaningOf n <;> simp_all
  · intro p hp hm
    have := h2 p hp
    rw [hm] at this
    cases e : (J.slotLf p.1 p.2) <;> simp_all
  · intro φ hφ m hm b hb
    have := h3 m ⟨φ, hφ, hm⟩ (some b) hb
    cases e : J.hasEntry b m.2 <;> simp_all
  · intro φ hφ r hr b hb he
    have := h4 r ⟨φ, hφ, hr⟩ (some b) hb
    cases e : (J.roleLf b r.2.1 r.2.2) <;> simp_all
  · intro m hm
    have := h5 m hm
    cases e : J.hasEntry m.1 m.2 <;> simp_all
  · intro e he
    have := h6 e he
    cases e1 : J.necLf e <;> cases e2 : J.suffLf e <;> simp_all
  · intro e he t' ht' hne hg
    have := h7 e he t' ht'
    cases e1 : J.hasEntry e.1 t' <;> simp_all
  · rintro e he j hj ⟨e', he', hb, p', hp', hs⟩
    have := h8 e he j hj
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    have hany : J.typing.any (fun e' => e'.1 == e.1 && e'.2.2.any (fun p' => J.sameSlot e.1 (e.2.1, j) (e'.2.1, p'.1))) = true :=
      List.any_eq_true.2 ⟨e', he', by simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]; exact ⟨hb, p', hp', hs⟩⟩
    simp [hc, hany] at this


/-- **No supplied meaning is defaulted**: when nothing is missing, every slot instance the engine
reads, for every reference assignment drawn from the candidate lists, instantiates the supplied
meaning. -/
theorem needs_nil_slot {q : JQ} (h : J.needs q = []) {ρ : Nat → Option Nat} (hρ : ∀ d, ρ d ∈ J.candOf d)
    {φ : JF} (hφ : φ ∈ q.pre :: q.body :: J.constraints) {p : String × List Nat} (hp : p ∈ instsF ρ φ) :
    ∃ ψ, J.slotLf p.1 p.2 = some ψ := by
  obtain ⟨h1, h2, -, -, -, -, -, -⟩ := J.needs_nil h
  obtain ⟨hl, hρl⟩ := J.rho_mem hρ
  have hp' : p ∈ J.slotInsts q := by
    unfold slotInsts
    rw [List.mem_flatMap]
    exact ⟨_, hl, List.mem_flatMap.2 ⟨φ, hφ, by rw [hρl]; exact hp⟩⟩
  have := h2 p hp' (h1 φ hφ p.1 (instsF_slots hp))
  exact Option.isSome_iff_exists.1 this

/-- **No role reading is defaulted**: when nothing is missing, every role reading of the question
and the constraints instantiates for every candidate referent. -/
theorem needs_nil_role {q : JQ} (h : J.needs q = []) {φ : JF} (hφ : φ ∈ q.pre :: q.body :: J.constraints)
    {d : Nat} {t : String} {ψ : SF Term} (hr : (d, t, ψ) ∈ JF.roles φ) {b : Nat} (hb : some b ∈ J.candOf d) :
    ∃ χ, J.roleLf b t ψ = some χ := by
  obtain ⟨-, -, h3, h4, -, -, -, -⟩ := J.needs_nil h
  have he := h3 φ hφ (d, t) (roles_members φ hr) b hb
  exact Option.isSome_iff_exists.1 (h4 φ hφ (d, t, ψ) hr b hb he)

/-- **Every membership the engine reads has supplied type content**: when nothing is missing, every
membership atom of the formula the engine evaluates, for every reference assignment, has a typing
entry. -/
theorem needs_nil_mem {q : JQ} (h : J.needs q = []) {l : List (Option Nat)} (hl : l ∈ J.refChoices)
    {b : Nat} {t : String} (hm : Atom.mem b t ∈ (J.engineLf q l).atoms) : J.hasEntry b t = true := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := J.needs_nil h
  exact h5 (b, t) (List.mem_flatMap.2 ⟨l, hl, Lf.mem_memOf.2 hm⟩)

/-- **No type content is defaulted**: when nothing is missing, the necessary and sufficient content
of every typing entry instantiates (the `tt` fallbacks of `entryLf` are never used). -/
theorem needs_nil_typing {q : JQ} (h : J.needs q = []) {e : Nat × String × List (Nat × Nat)}
    (he : e ∈ J.typing) : (∃ n, J.necLf e = some n) ∧ ∃ f, J.suffLf e = some f := by
  obtain ⟨-, -, -, -, -, h6, -, -⟩ := J.needs_nil h
  exact ⟨Option.isSome_iff_exists.1 (h6 e he).1, Option.isSome_iff_exists.1 (h6 e he).2⟩

theorem hasEntry_iff {b : Nat} {t : String} :
    J.hasEntry b t = true ↔ ∃ e ∈ J.typing, e.1 = b ∧ e.2.1 = t := by
  simp [hasEntry]

/-- **Membership is inherited along the whole declared generalization closure**: when nothing is
missing, every interpreted supertype `t'` of a typing entry's type has a
typing entry for the same bearer — so its type content is imposed — and in every situation meeting
the type content a member of the entry's type is a member of `t'`. -/
theorem needs_nil_inherit {q : JQ} (h : J.needs q = []) {e : Nat × String × List (Nat × Nat)}
    (he : e ∈ J.typing) {t' : String} (hi : (J.interp.spec t').isSome = true)
    (hg : J.genStar e.2.1 t' = true) :
    (∃ e' ∈ J.typing, e'.1 = e.1 ∧ e'.2.1 = t') ∧
      ∀ s : JSit, J.typingOK s → s.v.mem e.1 e.2.1 = true → s.v.mem e.1 t' = true := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := J.needs_nil h
  have hex : ∃ e' ∈ J.typing, e'.1 = e.1 ∧ e'.2.1 = t' := by
    by_cases hne : t' = e.2.1
    · exact ⟨e, he, rfl, hne.symm⟩
    · have hn : t' ∈ J.interp.specs.map TypeSpec.name := by
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hi
        have := List.find?_some hT
        have hm := List.mem_of_find?_eq_some hT
        simp only [beq_iff_eq] at this
        exact List.mem_map.2 ⟨T, hm, this⟩
      exact (J.hasEntry_iff).1 (h7 e he t' hn hne hg)
  refine ⟨hex, fun s hs hm => ?_⟩
  obtain ⟨e', he', h1, h2⟩ := hex
  have := hs.2.2.2 e he e' he' h1.symm (by rw [h2]; exact hg) hm
  rw [← h1, ← h2]; exact this

/-- Outcomes of the joint procedure, pairwise distinct. -/
inductive JOut where
  /-- malformed declarations or question (`wf`, `qOK`) -/
  | malformed (why : String)
  /-- something needed is not supplied; nothing is answered -/
  | blocked (ns : List JNeed)
  /-- the exact joint verdict -/
  | verdict (v : Cascade.Verdict)
  deriving DecidableEq, Repr

/-- The descriptions a joint formula mentions. -/
def JF.descs : JF → List Nat
  | .denotes d => [d]
  | .refIs d _ => [d]
  | .coref d e => [d, e]
  | .attrIs _ d _ => [d]
  | .route Ds Es _ => Ds ++ Es
  | .member d _ => [d]
  | .slot _ Ds => Ds
  | .role d _ _ => [d]
  | .not p => JF.descs p
  | .and p q => JF.descs p ++ JF.descs q
  | .or p q => JF.descs p ++ JF.descs q
  | _ => []

/-- The declared referents a joint formula names directly. -/
def JF.refsNamed : JF → List Nat
  | .refIs _ x => [x]
  | .exists_ x => [x]
  | .role _ _ φ => (SF.terms φ).filterMap Term.extOf
  | .not p => JF.refsNamed p
  | .and p q => JF.refsNamed p ++ JF.refsNamed q
  | .or p q => JF.refsNamed p ++ JF.refsNamed q
  | _ => []

/-- The membership types a schema reads. -/
def _root_.Form.Joint.SF.memTys {τ : Type} : SF τ → List String
  | .atom (.mem _ ty) => [ty]
  | .not p => SF.memTys p
  | .and p q => SF.memTys p ++ SF.memTys q
  | .or p q => SF.memTys p ++ SF.memTys q
  | _ => []

/-- The types a joint formula reads (membership, role readings, and memberships inside role content). -/
def JF.typesOf (φ : JF) : List String :=
  (JF.members φ).map Prod.snd ++ (JF.roles φ).flatMap (fun r => SF.memTys r.2.2)

/-- The legitimacy markers of a joint formula. -/
def JF.disputesOf : JF → List (String × RReq × List Variation)
  | .disputes t r V => [(t, r, V)]
  | .not p => JF.disputesOf p
  | .and p q => JF.disputesOf p ++ JF.disputesOf q
  | .or p q => JF.disputesOf p ++ JF.disputesOf q
  | _ => []

/-- The disputed requirement is a requirement of the focal type, and its label (by which variation
clauses are attached) is unique among that type's requirements. -/
def reqOK (t : String) (r : RReq) : Bool :=
  match J.interp.spec t with
  | some T => decide (r ∈ T.reqs) && (T.reqs.filter (fun x => x.label == r.label)).length == 1
  | none => false

/-- **Well-formed variation records**: each names a type of the interpretation and a requirement
label occurring exactly once among its requirements, and every replacing type is an interpreted,
declared (possibly indirect) specialization of the record's type, other than itself (a misnamed
record would otherwise be silently dropped). -/
def varOK (V : List Variation) : Bool :=
  V.all (fun vr => match J.interp.spec vr.type with
    | some T => (T.reqs.filter (fun x => x.label == vr.req)).length == 1 &&
        vr.clauses.all (fun c => match c with
          | .replacedBy v _ => (J.interp.spec v).isSome && v != vr.type && J.genStar v vr.type
          | _ => true)
    | none => false)

/-- The role slot a term names, if any. -/
def _root_.Form.Joint.roleSlotOf : Term → Option Nat
  | .role k => some k
  | _ => none

/-- The roles that terms read are slots of type `t` (otherwise the missing binding could never be
supplied without making the input malformed).  An uninterpreted `t`
is reported by its own check. -/
def rolesFit (t : String) (ts : List Term) : Bool :=
  match J.interp.spec t with
  | some T => (ts.filterMap roleSlotOf).all (fun k => decide (k ∈ T.slots))
  | none => true

/-- **The named checks on a joint formula.**  Each pair is a reason and its test; `fmlOK` is their
conjunction, and a failing test is reported by its reason (`malformedReasons`). -/
def fmlChecks (φ : JF) : List (String × Bool) :=
  [("names an undeclared description", (JF.descs φ).all (fun d => decide (d < J.nDesc))),
   ("names an undeclared referent", (JF.refsNamed φ).all (fun x => decide (x ∈ J.pres.refs))),
   ("names a type outside the interpretation", (JF.typesOf φ).all (fun t => (J.interp.spec t).isSome)),
   ("reads a role that is not a slot of its type", (JF.roles φ).all (fun r => J.rolesFit r.2.1 r.2.2.terms)),
   ("disputes a requirement its type lacks, or whose label is not unique",
     (JF.disputesOf φ).all (fun x => J.reqOK x.1 x.2.1)),
   ("rests on ill-formed variation records", (JF.disputesOf φ).all (fun x => J.varOK x.2.2))]

/-- A joint formula names only the input's descriptions, declared referents and interpreted types,
reads only roles that are slots of their types, and every legitimacy question in it disputes a
requirement of its type under well-formed records. -/
def fmlOK (φ : JF) : Bool := (J.fmlChecks φ).all (fun c => c.2)

/-- A well-formed question (an undeclared description or referent is malformed, not a question
with an answer). -/
def qOK (q : JQ) : Bool := J.fmlOK q.pre && J.fmlOK q.body

/-- **Named supplies are unambiguous and attached**: candidate
lists are nonempty; meanings, contracts, type content, interpreted types and policy sources have
unique names; at most one typing entry per bearer and type and one declared generalization per pair
of types; type content and classification claims name interpreted types; memberships read by
meanings, contracts and type content name interpreted types.  These supplies are never chosen by
list order. -/
def namesChecks : List (String × Bool) :=
  let interp := fun (t : String) => (J.interp.spec t).isSome
  [("a candidate list is empty", J.cands.all (fun l => !l.isEmpty)),
   ("two meanings have the same name", decide (J.meanings.map Meaning.name).Nodup),
   ("two contracts have the same name", decide (J.contracts.map Contract.name).Nodup),
   ("two type contents name the same type", decide (J.tdefs.map TypeDef.name).Nodup),
   ("two interpreted types have the same name", decide (J.interp.specs.map TypeSpec.name).Nodup),
   ("a source has two policies", decide (J.policy.map Prod.fst).Nodup),
   ("a bearer has two typing entries for one type", decide (J.typing.map (fun e => (e.1, e.2.1))).Nodup),
   ("two generalizations relate the same pair of types",
     decide (J.interp.generalizes.map (fun g => (g.1, g.2.1))).Nodup),
   ("type content names a type outside the interpretation", J.tdefs.all (fun D => interp D.name)),
   ("a classification claim names a type outside the interpretation", J.reports.all (fun r => match r.claim with
     | .cls _ ty _ => interp ty
     | _ => true)),
   ("a meaning reads membership in a type outside the interpretation",
     J.meanings.all (fun m => (SF.memTys m.body).all interp)),
   ("a contract reads membership in a type outside the interpretation",
     J.contracts.all (fun c => (SF.memTys c.lo ++ SF.memTys c.hi).all interp)),
   ("type content reads membership in a type outside the interpretation",
     J.tdefs.all (fun D => (SF.memTys D.nec ++ SF.memTys D.suff).all interp))]

/-- **Role bindings fit the interpretation**: every bound role slot is a slot of the entry's type and is bound once, and two bindings of
one bearer on slots that the slot maps applying to that bearer identify (`sameSlot`: the maps out of
its typed types and their declared supertypes, through any chain of them, in either direction,
whether or not the intermediate types have entries; computed here once per bound slot) name the
same referent.  A slot left
unbound although an identified slot is bound is not malformed: `needs` names it
(`JNeed.slotBinding`).  An uninterpreted type is reported by its own check. -/
def bindingChecks : List (String × Bool) :=
  [("a typing entry binds a slot its type does not have", J.typing.all (fun e => match J.interp.spec e.2.1 with
      | some T => e.2.2.all (fun p => decide (p.1 ∈ T.slots))
      | none => true)),
   ("a typing entry binds a slot twice", J.typing.all (fun e => decide (e.2.2.map Prod.fst).Nodup)),
   ("two bindings of one bearer disagree on a role the interpretation identifies",
     J.typing.all (fun e =>
       let E := J.slotEdgesFor e.1
       e.2.2.all (fun p =>
         let cls := slotComp E.length E [(e.2.1, p.1)]
         J.typing.all (fun e' => !(e.1 == e'.1) || e'.2.2.all (fun p' => (e == e' && p.1 == p'.1) ||
           !decide ((e'.2.1, p'.1) ∈ cls) || p.2 == p'.2)))))]

def bindingsOK : Bool := J.bindingChecks.all (fun c => c.2)

/-- **Every report has its treatment supplied**: a report's source has
a policy or is rejected, and a rejected source has a report.  No report is treated by a default.
The two supplies differ on purpose: a policy is a standing treatment of a source and may precede
its reports, while a rejection is an act on reports, so rejecting a source that filed none
rejects nothing and is a misattached supply.  A rejected source's reports are rejected whatever its
policy (the rejection overrides). -/
def policyChecks : List (String × Bool) :=
  [("a report's source has no policy and is not rejected",
     J.reports.all (fun r => J.rejected.contains r.source || J.policy.any (fun p => p.1 == r.source))),
   ("a rejected source has no report", J.rejected.all (fun x => J.reports.any (fun r => r.source == x)))]

/-- **The interpretation's relations name its types**:
incompatibilities and generalizations relate two different interpreted types, and a
generalization's slot map sends slots of the specialization to slots of the generalization,
functionally.  (An uninhabitable type is declared by necessary content that cannot hold, or by
declaring it incompatible with one of its own generalizations, not by self-incompatibility.) -/
def interpChecks : List (String × Bool) :=
  let I := J.interp
  let ok := fun (t : String) => (I.spec t).isSome
  [("an incompatibility names a type outside the interpretation, or a type with itself",
     I.exclusive.all (fun p => ok p.1 && ok p.2 && p.1 != p.2)),
   ("a generalization names a type outside the interpretation, or a type with itself",
     I.generalizes.all (fun g => ok g.1 && ok g.2.1 && g.1 != g.2.1)),
   ("a generalization's slot map does not fit the slots of its types",
     I.generalizes.all (fun g => match I.spec g.1, I.spec g.2.1 with
       | some A, some B => g.2.2.all (fun ij => decide (ij.1 ∈ A.slots) && decide (ij.2 ∈ B.slots)) &&
           decide (g.2.2.map Prod.fst).Nodup
       | _, _ => true))]

/-- **Supplied content reads only roles of its type.** -/
def rolesChecks : List (String × Bool) :=
  [("an interpreted type's criteria or requirements read a role that is not one of its slots",
     J.interp.specs.all (fun T => (((T.criteria ++ T.reqs).flatMap (fun r => r.src ++ r.dst)).filterMap
       roleSlotOf).all (fun k => decide (k ∈ T.slots)))),
   ("type content reads a role that is not a slot of its type",
     J.tdefs.all (fun D => J.rolesFit D.name (D.nec.terms ++ D.suff.terms)))]

/-- The supplied content names only declared referents.  This includes the criteria and
requirements of every interpreted type, used or not: interpretations are presentation-relative, so
a type library shared across presentations must be restricted to each (this check is stricter
than the semantics requires). -/
def extsDeclared : Bool :=
  let ok := fun (x : Nat) => decide (x ∈ J.pres.refs)
  J.meanings.all (fun m => (m.body.terms.filterMap Arg.extOf).all ok) &&
  J.contracts.all (fun c => ((c.lo.terms ++ c.hi.terms).filterMap Arg.extOf).all ok) &&
  J.tdefs.all (fun D => ((D.nec.terms ++ D.suff.terms).filterMap Term.extOf).all ok) &&
  J.interp.specs.all (fun T => (T.criteria ++ T.reqs).all (fun r =>
    ((r.src ++ r.dst).filterMap Term.extOf).all ok))

/-- **The named checks on the declarations.** -/
def declChecks : List (String × Bool) :=
  [("the candidate table does not match the descriptions", J.cands.length == J.nDesc),
   ("a candidate list names an undeclared referent", J.cands.all (fun l => l.all (fun o => match o with
      | some x => decide (x ∈ J.pres.refs)
      | none => true))),
   ("a report names an undeclared description",
     J.reports.all (fun r => (Claim.descs r.claim).all (fun d => decide (d < J.nDesc)))),
   ("a typing entry names an undeclared bearer or role referent",
     J.typing.all (fun e => decide (e.1 ∈ J.pres.refs) && e.2.2.all (fun p => decide (p.2 ∈ J.pres.refs)))),
   ("a typing entry names a type outside the interpretation",
     J.typing.all (fun e => (J.interp.spec e.2.1).isSome))] ++
  J.namesChecks ++ J.bindingChecks ++ J.policyChecks ++ J.interpChecks ++ J.rolesChecks ++
  [("a joint constraint is malformed (it names an undeclared description or referent or a type outside \
     the interpretation, reads a role outside its type, or is an ill-formed legitimacy question)",
     J.constraints.all J.fmlOK),
   ("supplied content names an undeclared referent", J.extsDeclared)]

/-- The declarations other than the presentation are well formed: every named check holds
(`declChecks`).  In particular a typing entry names a type of the interpretation, so that a type's
criteria and requirements are never read as an empty default. -/
def declsOK : Bool := J.declChecks.all (fun c => c.2)

/-- Well-formed declarations. -/
def wf : Bool := J.pres.wellDeclared && J.declsOK

/-- **What is malformed, named**: the reasons of every failing check, for the declarations and for
the question.  Empty exactly when the declarations and the question are well formed
(`malformedReasons_nil_iff`). -/
def malformedReasons (q : JQ) : List String :=
  ((("the presentation is not well declared", J.pres.wellDeclared) :: J.declChecks ++
    (J.fmlChecks q.pre ++ J.fmlChecks q.body).map (fun c => ("the question " ++ c.1, c.2))).filter
      (fun c => !c.2)).map Prod.fst |>.dedup

/-- The message of a malformed outcome, naming its reasons. -/
def msgMalformed (rs : List String) : String :=
  "malformed joint declarations or question: " ++ "; ".intercalate rs

def whyMalformed (q : JQ) : String := msgMalformed (J.malformedReasons q)

/-- **The joint procedure.** -/
def jointAsk (q : JQ) : JOut :=
  if !(J.wf && J.qOK q) then .malformed (J.whyMalformed q)
  else if !(J.needs q).isEmpty then .blocked (J.needs q)
  else .verdict (Cascade.Verdict.ofPoss (J.possAll q))

/-- **The malformed outcome names exactly the failing checks**: there is no reason to report
exactly when the declarations and the question are well formed. -/
theorem malformedReasons_nil_iff (q : JQ) :
    J.malformedReasons q = [] ↔ J.wf = true ∧ J.qOK q = true := by
  simp only [malformedReasons, List.dedup_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.mem_cons, List.mem_append, List.mem_map, Bool.not_eq_true', Bool.not_eq_false, wf, declsOK,
    qOK, fmlOK, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro h
    refine ⟨⟨by simpa using h _ (.inl (.inl rfl)), fun c hc => h c (.inl (.inr hc))⟩, fun c hc => ?_,
      fun c hc => ?_⟩
    · simpa using h ("the question " ++ c.1, c.2) (.inr ⟨c, .inl hc, rfl⟩)
    · simpa using h ("the question " ++ c.1, c.2) (.inr ⟨c, .inr hc, rfl⟩)
  · rintro ⟨⟨hp, hd⟩, hpre, hbody⟩ c hc
    rcases hc with (rfl | hc) | ⟨c', hc', rfl⟩
    · exact hp
    · exact hd c hc
    · rcases hc' with hc' | hc'
      · exact hpre c' hc'
      · exact hbody c' hc'

theorem wf_struct (h : J.wf = true) : J.pres.struct = true := by
  simp only [wf, Bool.and_eq_true] at h
  exact J.pres.wellDeclared_struct h.1

open Classical in
/-- **The joint procedure is exact**: whenever it returns a verdict, that verdict is the joint
semantic verdict. -/
theorem jointAsk_eq {q : JQ} {v : Cascade.Verdict} (h : J.jointAsk q = .verdict v) :
    v = J.jVerdict q := by
  unfold jointAsk at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  split at h; · cases h
  simp only [JOut.verdict.injEq] at h; subst h
  have hs := J.wf_struct hw.1
  unfold jVerdict
  congr 1
  rcases hp : J.possAll q with ⟨y, n, i⟩
  have hy := J.possAll_yes q; have hn := J.possAll_no q; have hi := J.possAll_inap q
  rw [hp] at hy hn hi
  simp only at hy hn hi
  have ey : y = decide (J.JPossible q .yes) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hy, J.jPossible_iff hs]
  have en : n = decide (J.JPossible q .no) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hn, J.jPossible_iff hs]
  have ei : i = decide (J.JPossible q .inapplicable) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hi, J.jPossible_iff hs]
  rw [ey, en, ei]

/-- The procedure answers exactly when the declarations and the question are well formed and
nothing is missing. -/
theorem jointAsk_verdict_iff (q : JQ) :
    (∃ v, J.jointAsk q = .verdict v) ↔ J.wf = true ∧ J.qOK q = true ∧ J.needs q = [] := by
  unfold jointAsk
  constructor
  · rintro ⟨v, h⟩
    split at h; · cases h
    rename_i hw
    split at h; · cases h
    rename_i hn
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at hn
    exact ⟨hw.1, hw.2, hn⟩
  · rintro ⟨hw, hq, hn⟩
    simp [hw, hq, hn]

theorem jointAsk_blocked {q : JQ} {ns : List JNeed} (h : J.jointAsk q = .blocked ns) :
    J.wf = true ∧ J.qOK q = true ∧ ns = J.needs q ∧ ns ≠ [] := by
  unfold jointAsk at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  split at h
  · rename_i hn
    simp only [JOut.blocked.injEq] at h; subst h
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
    exact ⟨hw.1, hw.2, rfl, hn⟩
  · cases h

end JInput
end Joint
end Form
