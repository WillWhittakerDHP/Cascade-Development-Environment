import Cascade.Ask

/-!
# Cascade.Answer.Coverage — which questions the certified routes of `Cascade.ask` cover

**The authority is the account of each setting.**  Every setting of `Cascade.ask` carries an account
(`Setting.Account`, listed in `AskSetting.all`): a finite list of classes of its questions, a total
classification, and for each class a claim proved from the setting's registry —

* **answers** (`Setting.Claim.answers r h`) — `h` proves, for every policy and every question of the
  class, that the question passes validation and that the route `r` is registered, accepts the question
  by its class test, and never declines it (`Setting.AnswersAt`).  By `Setting.AnswersAt.reply` the
  dispatcher then answers the question (correctly, `Setting.askWith_sound`);
* **covers** (`Setting.Claim.covers r h above`) — `h` proves the same except that the route may decline
  the question at an allowance or for a missing or defective supplied meaning (`Setting.CoversAt`).  By
  `Setting.CoversAt.reply` the dispatcher then answers the question or refuses it after validation with
  `r`'s reason an allowance or a missing or defective supply — never `outsideClass`.  This promises no
  answer: a route that declines every question at an allowance covers every question.  Where `above`
  is given (`Setting.AnswersAbove`), it proves that `r` answers every question of the class under every
  policy above one depending on the question, in a stated order of allowances;
* **invalid** — validation refuses every question of the class, before any route runs
  (`Setting.askWith_invalid`); the named gap `invalid` (out of scope);
* **gap** — no question-directed route, with the name of the gap: leaf claims whose body is neither
  positive existential nor universal over a positive existential matrix (`leaf-body`).

`AskSetting.reply` states the claim of its class for every question of `Cascade.ask`.  The classes are
stated exactly: validation refusals, then the classes of validated questions by the features the routes'
class tests read (for polar questions, whether the family is free and the shape of the question; for
relational questions, whether the family is listed, extremal, implication or general interval supply;
and so on, as each setting's module states).  Every class of validated questions of the library's
settings but one is answered or covered; the one named gap is a class of leaf claims.  Ten classes are
answered; the others are covered, and two of these — general interval supply of the relational setting
and the supplied setting — are proved answered under every large enough allowance
(`Cascade.Answer.relationalEnumerated_above`, `Cascade.Answer.suppliedEvaluator_above`); the counts
are `coverage_counts`.

An answering or covering claim is not a cost claim.  Several covering routes search:
`polar/mentioned-descriptions` on the mention view, `which/status` and `orgs/listed` once per description or alternative, and
`polar/relevance-closure` on the question's relevance closure and, separately, on the rest of the input;
when the closure is the whole reduced problem, that route's first search is a frontier search of all of
it.  No theorem bounds the cost of any route as a function of the input.

A reference fallback registered by the default policy (`RouteInfo.fallback`) may still answer a question
under its allowance; that is **not** question-directed coverage and no claim counts it as such.

The table this module computes (`coverageRows`) is a report read off the accounts; it is what the
documentation prints.  The build fails if an answering or covering claim loses its registered route (its
proof no longer exists), if a class is added without a claim (the account stops being exhaustive), or if a cited Lean
name does not exist.
-/

namespace Cascade.Answer
open Cascade

/-! ## Gaps -/

inductive GapKind where
  /-- the mathematics is clear; the route is not written -/
  | missingRoute
  /-- the mathematics is not done -/
  | unfinished
  /-- not a question the route language decides -/
  | outOfScope
  deriving DecidableEq, Repr

/-- The named gaps of the public language. -/
inductive Gap where
  | invalid
  /-- leaf claims outside the two classes of the leaf procedure -/
  | leafBody
  deriving DecidableEq, Repr

def Gap.all : List Gap :=
  [.invalid, .leafBody]

theorem Gap.mem_all (g : Gap) : g ∈ Gap.all := by cases g <;> decide

def Gap.kind : Gap → GapKind
  | .invalid => .outOfScope
  | .leafBody => .unfinished

def Gap.label : Gap → String
  | .invalid => "invalid"
  | .leafBody => "leaf-body"

def Gap.why : Gap → String
  | .invalid => "not a question of the language: malformed input or vocabulary out of scope; refused by validation with its reason"
  | .leafBody => "leaf claims with negation, alternating quantifiers or combinations of universal claims: a semantics and an exact translation into the completion signature, no procedure; refused as unsupported"

/-- The library's declarations a gap rests on; each name is resolved when this
module is elaborated. -/
def Gap.leads : Gap → List Lean.Name
  | .invalid => [``Cascade.Reference.run_malformed_reason, ``Cascade.Reference.run_outOfScope_reason,
      ``Cascade.Answer.dispatch_invalid, ``Cascade.Answer.Setting.askWith_invalid]
  | .leafBody => [``Form.LeafClaim.Claim.ask_refuses_unsupported, ``Cascade.Answer.leafClaim_declines_unsupported,
      ``Cascade.Language.Completions.tr_correct]

/-! ## The coverage table, read off the accounts -/

/-- One row of the coverage table: a class of one setting, with its claim. -/
structure ClassRow where
  setting : String
  label : String
  kind : Setting.ClaimKind
  /-- the label of the route of an answering or covering claim -/
  route : Option String
  /-- for a covering claim proved to answer under every large enough allowance, the order of
  allowances -/
  above : Option String
  /-- the name of the gap of a gap claim -/
  gap : Option String
  /-- the reference fallbacks the default policy registers for the class (not coverage) -/
  fallbacks : List String
  deriving Repr

/-- The rows of one setting of `Cascade.ask`. -/
def _root_.Cascade.AskSetting.rows (e : AskSetting) : List ClassRow :=
  let fbs := ((e.setting.registry (e.policy AskPolicy.default)).filter
    (fun rt => (e.setting.info rt.id).fallback)).map (fun rt => e.setting.label rt.id)
  e.account.classes.map fun c =>
    let cl := e.account.claim c
    { setting := e.setting.name, label := e.account.label c, kind := cl.kind
      route := cl.route?.map e.setting.label
      above := cl.above?
      gap := cl.why?
      fallbacks := if cl.kind == .invalid then [] else fbs }

/-- **The coverage table of `Cascade.ask`.** -/
def coverageRows : List ClassRow := AskSetting.all.flatMap (·.rows)

/-- The kinds of the claims of every class of every setting of `Cascade.ask`. -/
def claimKinds : List Setting.ClaimKind := AskSetting.all.flatMap (·.account.kinds)

/-- For each class of each setting of `Cascade.ask`, whether its claim proves an answer under every
large enough allowance. -/
def claimAboves : List Bool := AskSetting.all.flatMap (·.account.aboves)

/-- 52 classes; 39 of them are questions (13 are validation refusals).  10 are answered: their route
never declines them.  28 are covered: their route answers them or stops at an allowance or for a missing
or defective supply, and for 2 of these an answer under every large enough allowance is proved.  One is
a named gap (`leaf-body`).  No claim is a cost claim. -/
theorem coverage_counts :
    claimKinds.length = 52 ∧
    (claimKinds.filter (· == .invalid)).length = 13 ∧
    (claimKinds.filter (· == .answers)).length = 10 ∧
    (claimKinds.filter (· == .covers)).length = 28 ∧
    (claimAboves.filter id).length = 2 ∧
    (claimKinds.filter (· == .gap)).length = 1 := by
  decide

/-! ## Checks, decided in the kernel -/

/-- Every named gap is the claim of some class, and every gap claim names a gap of the table. -/
theorem gaps_used :
    claimKinds.contains .invalid = true ∧ coverageRows.filterMap (·.gap) = [Gap.leafBody.label] := by
  decide

/-- The strict policy's request registry holds the direct route and the prepared closure. -/
theorem strict_request_routes :
    (Setting.request.registry AskPolicy.strict.toSearchPolicy).map (·.id) = [.direct, .preparedClosure] := by
  decide

/-- The default request registry: the direct route, the prepared closure, then the fallback. -/
theorem default_request_routes :
    (Setting.request.registry AskPolicy.default.toSearchPolicy).map (·.id) =
      [.direct, .preparedClosure, .prepared] := by
  decide

/-- The strict policy's polar registry holds the question-directed routes only. -/
theorem strict_polar_routes :
    (Setting.polar.registry AskPolicy.strict.toSearchPolicy).map (·.id) =
      [.oneDescription, .unaryQuantifier, .qualified, .mentioned, .closure] := by
  decide

/-- The policy with certified locality registers it after the free-family routes, before the relevance
closure and the reference. -/
theorem separated_polar_routes :
    (Setting.polar.registry AskPolicy.withSeparated.toSearchPolicy).map (·.id) =
      [.oneDescription, .unaryQuantifier, .qualified, .mentioned, .separated, .closure, .reference] := by
  decide

/-- The relational registry: listed, extremal, implication, then enumeration. -/
theorem default_relational_routes :
    (Setting.relational.registry AskPolicy.default.toRelationalPolicy).map (·.id) =
      [.listed, .extremal, .implication, .enumerated] := by
  decide

/-- The stand-in registries have the same identifiers at every size. -/
theorem standins_ids (n : Nat) (p : SearchPolicy) :
    ((Setting.standins n).registry p).map (·.id) = [.union] ∧
      ((Setting.standinCandidates n).registry p).map (·.id) = [.candidates] := ⟨rfl, rfl⟩

/-- Route labels are distinct across the settings of `Cascade.ask`. -/
theorem labels_distinct :
    (AskSetting.all.flatMap fun e => e.setting.routes.map e.setting.label).Nodup := by
  decide

end Cascade.Answer
