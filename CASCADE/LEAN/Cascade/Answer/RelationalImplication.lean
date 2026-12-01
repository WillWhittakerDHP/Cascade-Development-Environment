import Cascade.Answer.RelationalQuestion
import Cascade.Language.ImplicationTable

/-!
# Cascade.Answer.RelationalImplication — a certified route for interval supply with implications

A route of the relational setting (`RelationalAsk`, correct when the answer is the semantic verdict
over the denoted family, `RelationalCorrect`), with the identifier `RelationalRoute.implication`.  Its class is
interval supply whose every constraint is an implication between ground atoms naming elements, and
whose three answer conditions each have an orientation along which no implication leads from a
positive to a negative symbol (`IntervalSpec.implicationApplies_iff`).  In its class it never
declines (`relationalImplication_answers`); it answers *no admissible situation* exactly when the
guard fails (`relationalImplication_noAdmissible_iff`); its counted work is bounded in the number of
implications alone (`IntervalSpec.implicationWork_le`).  Outside its class it declines with the
position of the first constraint that is not such an implication, or the answer condition whose
orientation an implication chain crosses (`relationalImplication_declines_iff`).  A listed family
is outside its class.

The registry of the setting (`Cascade.Answer.Relational`) tries it after `relational/extremal`, whose
class lies inside its own (with no constraint the class is the extremal class and the upper tables are
the extreme tables: `Cascade.Language.IntervalSpec.implicationApplies_of_nil`), and before
`relational/enumerated`, whose class contains it.
-/

namespace Cascade.Answer
open Cascade Cascade.Language

/-- The reason of a refusal of the implication procedure, as text. -/
def implicationRefusalWhy : IntervalSpec.ImplicationRefusal → String
  | .notImplication k =>
    s!"constraint {k} is not an implication between ground atoms whose constants all denote"
  | .crossing .yes =>
    "in the yes condition a symbol occurring negatively is reached, by implications or directly, from one occurring positively"
  | .crossing .no =>
    "in the no condition a symbol occurring negatively is reached, by implications or directly, from one occurring positively"
  | .crossing .inapplicable =>
    "in the inapplicability condition a symbol occurring negatively is reached, by implications or directly, from one occurring positively"

/-- The class test. -/
def relationalImplicationCls (a : RelationalAsk) : Bool :=
  match a.family with
  | .listed _ => false
  | .interval V => V.implicationApplies a.q

/-- The procedure. -/
def relationalImplicationExec (a : RelationalAsk) : RouteOut Verdict :=
  match a.family with
  | .listed _ => .decline (.outsideClass "not interval supply")
  | .interval V =>
    match V.implicationVerdict a.q with
    | .ok v => .answer v
    | .error e => .decline (.outsideClass (implicationRefusalWhy e))

theorem relationalImplication_agree (a : RelationalAsk) (v : Verdict)
    (_ : relationalImplicationCls a = true) (h : relationalImplicationExec a = .answer v) :
    RelationalCorrect a v := by
  unfold relationalImplicationExec at h
  unfold RelationalCorrect RelationalFamily.denote
  split at h
  · cases h
  · rename_i V hV
    rw [hV]
    split at h
    · rename_i w hw; cases h; exact V.implicationVerdict_eq hw
    · cases h

/-- **In its class the route answers.** -/
theorem relationalImplication_answers (a : RelationalAsk) (h : relationalImplicationCls a = true) :
    ∃ v, relationalImplicationExec a = .answer v := by
  unfold relationalImplicationCls at h
  unfold relationalImplicationExec
  split
  · rename_i hf; rw [hf] at h; cases h
  · rename_i V hV
    rw [hV] at h
    obtain ⟨w, hw⟩ := (V.implicationVerdict_ok_iff a.q).2 h
    rw [hw]; exact ⟨_, rfl⟩

/-- **It declines exactly outside its class.** -/
theorem relationalImplication_declines_iff (a : RelationalAsk) :
    (∃ d, relationalImplicationExec a = .decline d) ↔ relationalImplicationCls a = false := by
  unfold relationalImplicationCls relationalImplicationExec
  split
  · simp
  · rename_i V _
    constructor
    · rintro ⟨d, hd⟩
      cases hc : V.implicationApplies a.q
      · rfl
      · obtain ⟨w, hw⟩ := (V.implicationVerdict_ok_iff a.q).2 hc
        rw [hw] at hd; cases hd
    · intro hc
      cases hv : V.implicationVerdict a.q with
      | error e => exact ⟨_, rfl⟩
      | ok w =>
        have := (V.implicationVerdict_ok_iff a.q).1 ⟨w, hv⟩
        rw [hc] at this; cases this

/-- **Guard failure is answered**, as *no admissible situation*. -/
theorem relationalImplication_noAdmissible {a : RelationalAsk} {V : IntervalSpec (codedSig a.arity)}
    {K : List (Implication (codedSig a.arity) ℕ)} (hV : a.family = .interval V)
    (hK : V.implications = some K) (hc : V.implicationApplies a.q = true) (hg : V.guardB K = false) :
    relationalImplicationExec a = .answer .noAdmissible := by
  unfold relationalImplicationExec
  split
  · rename_i hf; rw [hf] at hV; cases hV
  · rename_i V' hV'
    rw [hV'] at hV; cases hV
    rw [V.implicationVerdict_noAdmissible hK hc hg]

/-- **No admissible situation exactly when the guard fails**: in its class, the route answers *no
admissible situation* iff the guard fails. -/
theorem relationalImplication_noAdmissible_iff {a : RelationalAsk} {V : IntervalSpec (codedSig a.arity)}
    {K : List (Implication (codedSig a.arity) ℕ)} (hV : a.family = .interval V)
    (hK : V.implications = some K) (hc : V.implicationApplies a.q = true) :
    relationalImplicationExec a = .answer .noAdmissible ↔ V.guardB K = false := by
  constructor
  · intro h
    have hcls : relationalImplicationCls a = true := by
      unfold relationalImplicationCls; rw [hV]; exact hc
    have hcor := relationalImplication_agree a .noAdmissible hcls h
    unfold RelationalCorrect at hcor
    rw [hV] at hcor
    have hempty : V.family = ∅ := (Question.verdict_noAdmissible_iff _ _).1 hcor.symm
    rw [V.family_eq_implication hK] at hempty
    cases hg : V.guardB K
    · rfl
    · have hne := (Implication.guard_iff_nonempty (base := V.known.toInterp)).1 ((V.guardB_iff K).1 hg)
      rw [hempty] at hne
      exact absurd hne Set.not_nonempty_empty
  · exact relationalImplication_noAdmissible hV hK hc

/-- **The implication route.** -/
def relationalImplicationRoute : Route RelationalRoute RelationalAsk Verdict RelationalCorrect where
  id := .implication
  Pre := fun a => relationalImplicationCls a = true
  cls := relationalImplicationCls
  cls_sound := fun _ h => h
  exec := relationalImplicationExec
  agree := relationalImplication_agree

end Cascade.Answer
