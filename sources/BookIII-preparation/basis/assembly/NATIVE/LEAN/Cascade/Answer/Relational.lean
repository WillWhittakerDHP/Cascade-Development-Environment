import Cascade.Answer.Contract
import Cascade.Answer.RouteId
import Cascade.Language.Table

/-!
# Cascade.Answer.Relational — polar questions over finite families of finite relational structures

A question of this setting gives a signature by its arities (sorts and relation symbols are
numbered), the sorts of its constant names, a family of interpretations and a polar question in
the general language of `Cascade.Language`.  The family is either **listed** (explicit tables with
constraint sentences) or given by **interval supply** (known tuples, open tuples, constraint
sentences).  The answer is correct when it is the semantic verdict of the question over the
family the input denotes (`RelationalCorrect`).

Validation refuses a question or constraint that is not well typed for the declared arities and
constant sorts.  Three routes, tried in order:

* `relational/listed` — every listed family; never declines (`relationalListed_answers`);
* `relational/extremal` — interval supply without constraints, every answer condition
  polarity-consistent: three evaluations at extreme tables, whatever the number of open tuples;
  never declines in its class (`relationalExtremal_answers`);
* `relational/enumerated` — every interval supply: one evaluation per subset of the open tuples
  (`2 ^ n` for `n` open tuples), declining at the open-tuple allowance of the policy
  (`relationalEnumerated_declines_resource`).

Every answer is the semantic verdict (`relationalListed_agree`, `relationalExtremal_agree`,
`relationalEnumerated_agree`); a decline is never an answer.
-/

namespace Cascade.Answer
open Cascade Cascade.Language

/-- The signature with numbered sorts and relation symbols and the given arities. -/
def codedSig (arity : ℕ → List ℕ) : Signature := ⟨ℕ, ℕ, arity⟩

instance (arity : ℕ → List ℕ) : DecidableEq (codedSig arity).rel := inferInstanceAs (DecidableEq ℕ)
instance (arity : ℕ → List ℕ) : DecidableEq (codedSig arity).sort := inferInstanceAs (DecidableEq ℕ)
instance (arity : ℕ → List ℕ) (n : ℕ) : OfNat (codedSig arity).rel n := ⟨(n : ℕ)⟩
instance (arity : ℕ → List ℕ) (n : ℕ) : OfNat (codedSig arity).sort n := ⟨(n : ℕ)⟩
instance (arity : ℕ → List ℕ) : Repr (codedSig arity).rel := inferInstanceAs (Repr ℕ)

/-- How the family of a relational question is supplied. -/
inductive RelationalFamily (arity : ℕ → List ℕ) where
  | listed (L : Language.Listed (codedSig arity))
  | interval (V : IntervalSpec (codedSig arity))

/-- The family an input denotes. -/
def RelationalFamily.denote {arity : ℕ → List ℕ} : RelationalFamily arity → Set (Interp (codedSig arity) ℕ)
  | .listed L => L.family
  | .interval V => V.family

/-- The constraint sentences of an input. -/
def RelationalFamily.constraints {arity : ℕ → List ℕ} : RelationalFamily arity → List (Formula (codedSig arity))
  | .listed L => L.constraints
  | .interval V => V.constraints

/-- **A relational question.** -/
structure RelationalAsk where
  arity : ℕ → List ℕ
  constSort : ℕ → Option ℕ
  family : RelationalFamily arity
  q : Language.Question (codedSig arity)

/-- Correct: the semantic verdict over the family the input denotes. -/
def RelationalCorrect (a : RelationalAsk) (v : Verdict) : Prop := v = a.q.verdict a.family.denote

theorem relationalCorrect_functional :
    ∀ a v w, RelationalCorrect a v → RelationalCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- Validation: the question and the constraints are well typed. -/
def relationalOK (a : RelationalAsk) : Bool :=
  a.q.wellTyped a.constSort && a.family.constraints.all (fun c => c.wellTyped a.constSort (fun _ => none))

def validateRelational (a : RelationalAsk) : Option Decline :=
  if relationalOK a then none else some (.malformed "a question or constraint formula is not well typed")

/-! ## The listed route -/

def relationalListedCls (a : RelationalAsk) : Bool :=
  match a.family with
  | .listed _ => true
  | .interval _ => false

def relationalListedExec (a : RelationalAsk) : RouteOut Verdict :=
  match a.family with
  | .listed L => .answer (L.verdict a.q)
  | .interval _ => .decline (.outsideClass "not a listed family")

theorem relationalListed_agree (a : RelationalAsk) (v : Verdict) (_ : relationalListedCls a = true)
    (h : relationalListedExec a = .answer v) : RelationalCorrect a v := by
  unfold relationalListedExec at h
  unfold RelationalCorrect RelationalFamily.denote
  split at h
  · rename_i L hL
    cases h
    rw [hL, Language.Listed.verdict_eq]
  · cases h

theorem relationalListed_answers (a : RelationalAsk) (h : relationalListedCls a = true) :
    ∃ v, relationalListedExec a = .answer v := by
  unfold relationalListedCls at h
  unfold relationalListedExec
  split
  · exact ⟨_, rfl⟩
  · rename_i hf; rw [hf] at h; cases h

/-- **The listed route.** -/
def relationalListedRoute : Route RouteId RelationalAsk Verdict RelationalCorrect where
  id := .relationalListed
  Pre := fun a => relationalListedCls a = true
  cls := relationalListedCls
  cls_sound := fun _ h => h
  exec := relationalListedExec
  agree := relationalListed_agree

/-! ## The extremal route -/

def relationalExtremalCls (a : RelationalAsk) : Bool :=
  match a.family with
  | .listed _ => false
  | .interval V => V.extremalApplies a.q

def relationalExtremalExec (a : RelationalAsk) : RouteOut Verdict :=
  match a.family with
  | .listed _ => .decline (.outsideClass "not interval supply")
  | .interval V =>
    match V.extremalVerdict a.q with
    | some v => .answer v
    | none => .decline (.outsideClass "constraints present, or an answer condition with mixed polarity")

theorem relationalExtremal_agree (a : RelationalAsk) (v : Verdict) (_ : relationalExtremalCls a = true)
    (h : relationalExtremalExec a = .answer v) : RelationalCorrect a v := by
  unfold relationalExtremalExec at h
  unfold RelationalCorrect RelationalFamily.denote
  split at h
  · cases h
  · rename_i V hV
    rw [hV]
    split at h
    · rename_i w hw; cases h; exact V.extremalVerdict_eq hw
    · cases h

theorem relationalExtremal_answers (a : RelationalAsk) (h : relationalExtremalCls a = true) :
    ∃ v, relationalExtremalExec a = .answer v := by
  unfold relationalExtremalCls at h
  unfold relationalExtremalExec
  split
  · rename_i hf; rw [hf] at h; cases h
  · rename_i V hV
    rw [hV] at h
    obtain ⟨w, hw⟩ := V.extremalVerdict_isSome h
    rw [hw]; exact ⟨_, rfl⟩

/-- **The extremal route.** -/
def relationalExtremalRoute : Route RouteId RelationalAsk Verdict RelationalCorrect where
  id := .relationalExtremal
  Pre := fun a => relationalExtremalCls a = true
  cls := relationalExtremalCls
  cls_sound := fun _ h => h
  exec := relationalExtremalExec
  agree := relationalExtremal_agree

/-! ## The enumeration route -/

def relationalEnumeratedCls (a : RelationalAsk) : Bool :=
  match a.family with
  | .listed _ => false
  | .interval _ => true

def relationalEnumeratedExec (allowance : ℕ) (a : RelationalAsk) : RouteOut Verdict :=
  match a.family with
  | .listed _ => .decline (.outsideClass "not interval supply")
  | .interval V =>
    match V.enumVerdict allowance a.q with
    | some v => .answer v
    | none => .decline (.resource "open tuples" allowance)

theorem relationalEnumerated_agree (allowance : ℕ) (a : RelationalAsk) (v : Verdict)
    (_ : relationalEnumeratedCls a = true) (h : relationalEnumeratedExec allowance a = .answer v) :
    RelationalCorrect a v := by
  unfold relationalEnumeratedExec at h
  unfold RelationalCorrect RelationalFamily.denote
  split at h
  · cases h
  · rename_i V hV
    rw [hV]
    split at h
    · rename_i w hw; cases h; exact V.enumVerdict_eq hw
    · cases h

/-- In its class the enumeration route declines only at its allowance. -/
theorem relationalEnumerated_declines_resource (allowance : ℕ) (a : RelationalAsk)
    (h : relationalEnumeratedCls a = true) {d : Decline}
    (hd : relationalEnumeratedExec allowance a = .decline d) : d.isSupplyOrResource = true := by
  unfold relationalEnumeratedCls at h
  unfold relationalEnumeratedExec at hd
  split at hd
  · rename_i hf; rw [hf] at h; cases h
  · split at hd
    · cases hd
    · cases hd; rfl

/-- **The enumeration route**, under an allowance on the number of open tuples. -/
def relationalEnumeratedRoute (allowance : ℕ) : Route RouteId RelationalAsk Verdict RelationalCorrect where
  id := .relationalEnumerated
  Pre := fun a => relationalEnumeratedCls a = true
  cls := relationalEnumeratedCls
  cls_sound := fun _ h => h
  exec := relationalEnumeratedExec allowance
  agree := relationalEnumerated_agree allowance

/-- The routes of the setting, in order. -/
def relationalRoutes (allowance : ℕ) : List (Route RouteId RelationalAsk Verdict RelationalCorrect) :=
  [relationalListedRoute, relationalExtremalRoute, relationalEnumeratedRoute allowance]

end Cascade.Answer
