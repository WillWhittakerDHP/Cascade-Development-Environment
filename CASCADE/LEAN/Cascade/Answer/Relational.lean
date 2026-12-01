import Cascade.Answer.Setting
import Cascade.Answer.RelationalImplication

/-!
# Cascade.Answer.Relational — polar questions over finite families of finite relational structures

The question (`RelationalAsk`), its correctness relation (`RelationalCorrect`: the semantic verdict over
the family the input denotes) and the identifiers of the routes (`RelationalRoute`) are
`Cascade.Answer.RelationalQuestion`; the implication route is `Cascade.Answer.RelationalImplication`.
This module states the other three routes, the registry, the setting value and its account.

Validation refuses a question or constraint that is not well typed for the declared arities and
constant sorts.  Four routes, tried in order:

* `relational/listed` — every listed family; never declines (`relationalListed_answers`);
* `relational/extremal` — interval supply without constraints, every answer condition
  polarity-consistent: three evaluations at extreme tables, whatever the number of open tuples;
  never declines in its class (`relationalExtremal_answers`);
* `relational/implication` — interval supply whose every constraint is an implication between ground
  atoms naming elements, and whose answer conditions each have an orientation that no implication
  chain crosses: the forced and excluded tuples, the guard, three evaluations at constructed upper
  tables; its counted work is bounded in the number of implications alone; never declines in its
  class (`relationalImplication_answers`), and answers *no admissible situation* exactly when the
  guard fails (`relationalImplication_noAdmissible`);
* `relational/enumerated` — every interval supply: one evaluation per subset of the open tuples
  (`2 ^ n` for `n` open tuples), declining at the open-tuple allowance of the policy
  (`relationalEnumerated_declines_resource`) and answering within it (`relationalEnumerated_answers`).

Every answer is the semantic verdict (`relationalListed_agree`, `relationalExtremal_agree`,
`relationalImplication_agree`, `relationalEnumerated_agree`); a decline is never an answer.

The setting is the value `Setting.relational`: route identifiers `RelationalRoute`, resource policy
`RelationalPolicy` (the open-tuple allowance of enumeration; 16 by default).  The class of the listed
route is disjoint from the other three; the extremal class lies inside the implication class, which
lies inside the enumeration class (`extremal_within_implication`, `implication_within_enumerated`),
and `RelationalCorrect` is functional, so the order of the three changes the cost, never the answer.
The account (`Setting.Account.relational`) has five classes: validation refusals, listed families
(`relational/listed`, never declines), interval supply in the extremal class (`relational/extremal`,
never declines), other interval supply in the implication class (`relational/implication`, never
declines), other interval supply (`relational/enumerated`, declines only at its allowance, and answers
under every allowance at least the question's open tuples, `relationalEnumerated_above`).  The first
three of these classes are claimed *answered*, the last *covered*.
-/

namespace Cascade.Answer
open Cascade Cascade.Language

/-- The resource policy of the relational setting. -/
structure RelationalPolicy where
  /-- the most open tuples the enumeration route enumerates the subsets of -/
  openTuples : Nat
  deriving Repr, DecidableEq

/-- The default: at most sixteen open tuples. -/
def RelationalPolicy.default : RelationalPolicy := ⟨16⟩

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
def relationalListedRoute : Route RelationalRoute RelationalAsk Verdict RelationalCorrect where
  id := .listed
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
def relationalExtremalRoute : Route RelationalRoute RelationalAsk Verdict RelationalCorrect where
  id := .extremal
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

/-- The open tuples of a question's interval supply (none for a listed family). -/
def RelationalAsk.openCount (a : RelationalAsk) : ℕ :=
  match a.family with
  | .listed _ => 0
  | .interval V => V.openTuples.length

/-- Within its allowance the enumeration route answers. -/
theorem relationalEnumerated_answers (allowance : ℕ) (a : RelationalAsk)
    (hc : relationalEnumeratedCls a = true) (hle : a.openCount ≤ allowance) :
    ∃ v, relationalEnumeratedExec allowance a = .answer v := by
  unfold relationalEnumeratedCls at hc
  unfold RelationalAsk.openCount at hle
  unfold relationalEnumeratedExec
  split
  · rename_i L hf; rw [hf] at hc; cases hc
  · rename_i V hf
    rw [hf] at hle
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((V.enumVerdict_isSome_iff allowance a.q).2 hle)
    rw [hv]; exact ⟨v, rfl⟩

/-- **The enumeration route**, under an allowance on the number of open tuples. -/
def relationalEnumeratedRoute (allowance : ℕ) : Route RelationalRoute RelationalAsk Verdict RelationalCorrect where
  id := .enumerated
  Pre := fun a => relationalEnumeratedCls a = true
  cls := relationalEnumeratedCls
  cls_sound := fun _ h => h
  exec := relationalEnumeratedExec allowance
  agree := relationalEnumerated_agree allowance

/-- The routes of the setting, in order. -/
def relationalRoutes (allowance : ℕ) : List (Route RelationalRoute RelationalAsk Verdict RelationalCorrect) :=
  [relationalListedRoute, relationalExtremalRoute, relationalImplicationRoute, relationalEnumeratedRoute allowance]

/-- What is documented of each relational route. -/
def RelationalRoute.info : RelationalRoute → RouteInfo
  | .listed =>
    { label := "relational/listed"
      question := "polar question over a listed family of finite relational structures with constraint sentences"
      routeDecl := ``Cascade.Answer.relationalListedRoute
      agreement := ``Cascade.Answer.relationalListed_agree
      classTest := "the family is listed"
      procedure := "Cascade.Language.Listed.verdict: evaluation of the question on every listed table that satisfies the constraints (no allowance)"
      declines := "never in its class (relationalListed_answers)" }
  | .extremal =>
    { label := "relational/extremal"
      question := "polar question over interval supply (known and open tuples) without constraints, every answer condition polarity-consistent"
      routeDecl := ``Cascade.Answer.relationalExtremalRoute
      agreement := ``Cascade.Answer.relationalExtremal_agree
      classTest := "interval supply, no constraints, each answer condition polarity-consistent (Cascade.Language.IntervalSpec.extremalApplies)"
      procedure := "Cascade.Language.IntervalSpec.extremalVerdict: three evaluations at extreme tables, independent of the number of open tuples"
      declines := "never in its class (relationalExtremal_answers)" }
  | .implication =>
    { label := "relational/implication"
      question := "polar question over interval supply whose constraints are implications between ground atoms naming elements"
      routeDecl := ``Cascade.Answer.relationalImplicationRoute
      agreement := ``Cascade.Answer.relationalImplication_agree
      classTest := "interval supply, every constraint an implication between ground atoms whose constants denote, each answer condition with an orientation no implication chain crosses (Cascade.Language.IntervalSpec.implicationApplies)"
      procedure := "Cascade.Language.IntervalSpec.implicationVerdict: forced and excluded tuples by counted reachability, the guard, three evaluations at constructed upper tables; counted work at most 5k(k+1)+2k for k implications, independent of the number of open tuples"
      declines := "never in its class (relationalImplication_answers); no admissible situation is an answer (relationalImplication_noAdmissible)" }
  | .enumerated =>
    { label := "relational/enumerated"
      question := "polar question over interval supply with constraint sentences"
      routeDecl := ``Cascade.Answer.relationalEnumeratedRoute
      agreement := ``Cascade.Answer.relationalEnumerated_agree
      classTest := "interval supply"
      procedure := "Cascade.Language.IntervalSpec.enumVerdict: one evaluation per subset of the open tuples (2^n), under the open-tuple allowance"
      declines := "the open-tuple allowance only (relationalEnumerated_declines_resource)" }

/-- The label of a route, as printed in replies and tables. -/
def RelationalRoute.label (r : RelationalRoute) : String := (RelationalRoute.info r).label

/-- **The relational setting**: polar questions over finite families of finite relational
structures. -/
@[reducible] def Setting.relational : Setting where
  name := "relational structures"
  Q := RelationalAsk
  A := Verdict
  Correct := RelationalCorrect
  Id := RelationalRoute
  routes := [.listed, .extremal, .implication, .enumerated]
  routes_complete := fun r => by cases r <;> decide
  info := RelationalRoute.info
  Policy := RelationalPolicy
  default := RelationalPolicy.default
  validate := validateRelational
  registry := fun p => relationalRoutes p.openTuples
  distinct := fun _ => ids_nodup_of_eq (l := [.listed, .extremal, .implication, .enumerated]) rfl (by decide)

theorem relational_functional : Setting.relational.Functional := relationalCorrect_functional

/-! ## The account -/

/-- The kind of a relational question: a listed family; interval supply in the class of extremal
evaluation; other interval supply in the class of the implication procedure; any other interval
supply. -/
inductive RelationalKind where
  | listed
  | extremal
  | implication
  | general
  deriving DecidableEq, Repr

/-- The kind of a relational question. -/
def relationalKind (a : RelationalAsk) : RelationalKind :=
  match a.family with
  | .listed _ => .listed
  | .interval V =>
    if V.extremalApplies a.q then .extremal
    else if V.implicationApplies a.q then .implication
    else .general

theorem relationalKind_cls (a : RelationalAsk) :
    (relationalKind a = .listed → relationalListedCls a = true) ∧
    (relationalKind a = .extremal → relationalExtremalCls a = true) ∧
    (relationalKind a = .implication → relationalImplicationCls a = true) ∧
    (relationalKind a = .general → relationalEnumeratedCls a = true) := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam with
  | listed L => simp [relationalKind, relationalListedCls]
  | interval V =>
    by_cases h : V.extremalApplies q = true <;> by_cases h' : V.implicationApplies q = true <;>
      simp [relationalKind, relationalExtremalCls, relationalImplicationCls, relationalEnumeratedCls, h, h']

/-- `p'` allows at least the open tuples `p` allows. -/
def RelationalPolicy.le (p p' : RelationalPolicy) : Prop := p.openTuples ≤ p'.openTuples

/-- The enumeration route answers every question of the general interval class under every allowance on
open tuples at least the question's open tuples. -/
def relationalEnumerated_above :
    Setting.relational.AnswersAbove
      (fun q => Setting.relational.classifyValid relationalKind q = some .general) .enumerated where
  le := RelationalPolicy.le
  le_refl _ := Nat.le_refl _
  order := "open tuples, `RelationalPolicy.le`"
  enough q hq := by
    obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
    have hc := (relationalKind_cls q).2.2.2 hk
    refine ⟨⟨q.openCount⟩, fun p hp => ⟨hv, relationalEnumeratedRoute p.openTuples,
      by simp [Setting.relational, relationalRoutes], rfl, hc, fun d hd => ?_⟩⟩
    obtain ⟨v, hv'⟩ := relationalEnumerated_answers p.openTuples q hc hp
    change relationalEnumeratedExec _ q = _ at hd
    rw [hv'] at hd; cases hd

/-- **The account of the relational setting.** -/
def Setting.Account.relational : Setting.relational.Account where
  Class := Option RelationalKind
  classes := [none, some .listed, some .extremal, some .implication, some .general]
  complete := fun c => by rcases c with _ | _ | _ | _ | _ <;> decide
  classify := Setting.relational.classifyValid relationalKind
  label
    | none => "relational: refused by validation"
    | some .listed => "relational, listed family"
    | some .extremal => "relational, interval supply, polarity-consistent, no constraints"
    | some .implication => "relational, interval supply, implications between ground atoms crossing no condition's orientation"
    | some .general => "relational, interval supply"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some .listed => .answers .listed fun _ q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc := (relationalKind_cls q).1 hk
      refine ⟨hv, relationalListedRoute, List.mem_cons_self .., rfl, hc, fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := relationalListed_answers q hc
      change relationalListedExec q = _ at hd
      rw [hv'] at hd; cases hd
    | some .extremal => .answers .extremal fun _ q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc := (relationalKind_cls q).2.1 hk
      refine ⟨hv, relationalExtremalRoute, by simp [Setting.relational, relationalRoutes], rfl, hc,
        fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := relationalExtremal_answers q hc
      change relationalExtremalExec q = _ at hd
      rw [hv'] at hd; cases hd
    | some .implication => .answers .implication fun _ q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc := (relationalKind_cls q).2.2.1 hk
      refine ⟨hv, relationalImplicationRoute, by simp [Setting.relational, relationalRoutes], rfl, hc,
        fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := relationalImplication_answers q hc
      change relationalImplicationExec q = _ at hd
      rw [hv'] at hd; cases hd
    | some .general => .covers .enumerated (fun p q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc := (relationalKind_cls q).2.2.2 hk
      exact ⟨hv, relationalEnumeratedRoute p.openTuples, by simp [Setting.relational, relationalRoutes],
        rfl, hc, fun d hd => relationalEnumerated_declines_resource _ q hc hd⟩)
      (some relationalEnumerated_above)

/-! ## Where the route classes overlap

The listed class is disjoint from the other three; the extremal class lies inside the implication
class, and the implication class inside the enumeration class.  `RelationalCorrect` is functional
(`relational_functional`), so on the overlaps the routes give the same answer
(`Setting.answers_agree`); the order decides the cost. -/

theorem listed_extremal_disjoint (a : RelationalAsk) (h : relationalListedCls a = true) :
    relationalExtremalCls a = false := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam <;> simp_all [relationalListedCls, relationalExtremalCls]

theorem listed_implication_disjoint (a : RelationalAsk) (h : relationalListedCls a = true) :
    relationalImplicationCls a = false := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam <;> simp_all [relationalListedCls, relationalImplicationCls]

theorem listed_enumerated_disjoint (a : RelationalAsk) (h : relationalListedCls a = true) :
    relationalEnumeratedCls a = false := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam <;> simp_all [relationalListedCls, relationalEnumeratedCls]

/-- The extremal class lies inside the implication class: without constraints the two class tests
coincide (`Cascade.Language.IntervalSpec.implicationApplies_of_nil`). -/
theorem extremal_within_implication (a : RelationalAsk) (h : relationalExtremalCls a = true) :
    relationalImplicationCls a = true := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam with
  | listed L => simp [relationalExtremalCls] at h
  | interval V =>
    simp only [relationalExtremalCls] at h
    have hn : V.constraints = [] := by
      simp only [IntervalSpec.extremalApplies, Bool.and_eq_true, List.isEmpty_iff] at h
      exact h.1.1.1
    simp only [relationalImplicationCls]
    rw [V.implicationApplies_of_nil hn q]; exact h

theorem implication_within_enumerated (a : RelationalAsk) (h : relationalImplicationCls a = true) :
    relationalEnumeratedCls a = true := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam <;> simp_all [relationalImplicationCls, relationalEnumeratedCls]

theorem extremal_within_enumerated (a : RelationalAsk) (h : relationalExtremalCls a = true) :
    relationalEnumeratedCls a = true :=
  implication_within_enumerated a (extremal_within_implication a h)

end Cascade.Answer
