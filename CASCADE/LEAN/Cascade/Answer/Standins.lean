import Cascade.Answer.Search
import Cascade.Standin.Presence
import Combined.Public

/-!
# Cascade.Answer.Standins — bounded route questions over a finite union of stand-ins

A route question `(S, T, ℓ)` over a finite union `ps` of route stand-ins asks whether, in the
members of the union's family, some walk of `1 … ℓ` edges whose gates hold leads from `S` to `T`.
It presupposes that its named endpoints exist (`Cascade.Standin.answerAt`): in a member where some named
endpoint is absent the answer is `inapplicable`.  A member is a completion of an alternative together
with a world of that alternative (`Cascade.Standin.unionFamily`): without a world input the worlds are
unconstrained and only ungated edges are meaningful; with a world input `worlds = some w`, the
worlds of alternative `k` are the admissible worlds of `w.I` satisfying `w.cond k`, so that a union
of alternatives expresses correlation between structure and gates.

The answer is `noAdmissible` (the family is empty), `determined a`, or `underdetermined` with a
**realized witness completion for each possible answer** and `none` for each impossible one
(`StandinCorrect`).  The witnesses are not unique, so the relation is not functional; its image in
`Verdict` is (`standinCorrect_verdict`, `standins_verdict_agree`): the witnesses refine the possible-answer
set, they never replace it.  A question whose edges are gated and that supplies no world input has
no correct answer: the gates' meaning is missing (`gatesSupplied`).

**Validation** (`validateStandins`) refuses a question that names an anonymous hidden slot — such a
slot has no identity across completions, so there is nothing to be uncertain about — and a world
input that is malformed or does not declare the vocabulary of its conditions and of the gates.

The route `standinUnionRoute k b` runs `Cascade.Standin.askUnion` with at most `k` alternatives and state
allowance `b` for each world search.  It declines only at an allowance or for unsupplied gate
meaning (`standinUnion_declines_supply`).  On the questions `Cascade.Standin.askUngated` answers —
endpoints known present, edges ungated (`standinSupported`) — no member answers `inapplicable` and
the answer is the gate-free route of `Cascade.Standin.askUngated` (`Cascade.Standin.answerAt_restrict`).

**The setting** is the family of values `Setting.standins n` (one per number `n` of slots): route
identifiers `StandinRoute`, resource policy `SearchPolicy` (the alternative and state allowances), one
route `standins/union`.  `StandinCorrect` is not functional (the witnesses are not unique); two answers
agree in their verdicts (`standins_verdict_agree`, `Setting.answers_agree_on`).  The account
(`Setting.Account.standins`) has three classes — validation refusals, questions in the class of
`Cascade.Standin.askUngated` (`standinSupported`), the others — and both validated classes are covered
by `standins/union`.
-/

namespace Cascade.Answer
open Cascade Cascade.Standin

/-- The routes of the stand-in setting over named endpoints. -/
inductive StandinRoute where
  /-- the union of the stand-ins with endpoint presence and gated edges over a world input -/
  | union
  deriving DecidableEq, Repr, Inhabited

structure StandinAsk (n : Nat) where
  ps : List (Standin n)
  S : List (Fin n)
  T : List (Fin n)
  ℓ : Nat
  /-- the world input of the gates, with one world condition per alternative; `none` when every
  edge is ungated -/
  worlds : Option Worlds := none

/-- What the stand-in setting answers: no admissible member, one determined answer, or the possible
answers each with a realized witness completion. -/
inductive StandinAns (n : Nat) where
  | noAdmissible
  | determined (a : Ans)
  /-- a witness completion for each possible answer, `none` for each impossible one -/
  | underdetermined (yes no inapplicable : Option (List (Fin n) × List Prep.GEdge))
  deriving Repr, DecidableEq

variable {n : Nat}

/-- The family of a stand-in question. -/
def StandinAsk.fam (a : StandinAsk n) : Set ((List (Fin n) × List Prep.GEdge) × World) :=
  unionFamily a.ps a.worlds

/-- `x` is a possible answer of the question. -/
def StandinAsk.Possible (a : StandinAsk n) (x : Ans) : Prop :=
  ∃ y ∈ a.fam, answerAt a.S a.T a.ℓ y.1 y.2 = x

def StandinCorrect (a : StandinAsk n) : StandinAns n → Prop
  | .noAdmissible => gatesSupplied a.ps a.worlds = true ∧ a.fam = ∅
  | .determined x => gatesSupplied a.ps a.worlds = true ∧ a.fam.Nonempty ∧
      ∀ y ∈ a.fam, answerAt a.S a.T a.ℓ y.1 y.2 = x
  | .underdetermined y z i => gatesSupplied a.ps a.worlds = true ∧
      WitnessSpec a.fam a.S a.T a.ℓ ⟨y, z, i⟩ ∧ 2 ≤ y.isSome.toNat + z.isSome.toNat + i.isSome.toNat

/-- The possible-answer set of an answer (forgetting the witnesses). -/
def StandinAns.verdict : StandinAns n → Verdict
  | .noAdmissible => .noAdmissible
  | .determined x => .determined x
  | .underdetermined y z i => .underdetermined ⟨y.isSome, z.isSome, i.isSome⟩

open Classical in
/-- **The semantic verdict of a stand-in question**: the classification of its possible answers. -/
noncomputable def standinVerdict (a : StandinAsk n) : Verdict :=
  Verdict.ofPoss ⟨decide (a.Possible .yes), decide (a.Possible .no), decide (a.Possible .inapplicable)⟩

theorem witnessSpec_possible {a : StandinAsk n} {t : Witnesses n} (h : WitnessSpec a.fam a.S a.T a.ℓ t) (x : Ans) :
    a.Possible x ↔ (t.get x).isSome = true := by
  constructor
  · intro hp
    cases hx : t.get x with
    | none => exact absurd hp ((h x).2 hx)
    | some c => rfl
  · intro hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨W, hW, hx⟩ := (h x).1 c hc
    exact ⟨(c, W), hW, hx⟩

/-- **A correct answer's possible-answer set is the semantic verdict** (the witnesses are a
refinement). -/
theorem standinCorrect_verdict {a : StandinAsk n} {v : StandinAns n} (h : StandinCorrect a v) :
    v.verdict = standinVerdict a := by
  classical
  unfold standinVerdict
  cases v with
  | noAdmissible =>
    obtain ⟨-, he⟩ := h
    have : ∀ x, ¬ a.Possible x := fun x ⟨y, hy, _⟩ => by rw [he] at hy; exact hy
    simp [StandinAns.verdict, this, Verdict.ofPoss]
  | determined x =>
    obtain ⟨-, ⟨y0, hy0⟩, hall⟩ := h
    have hp : ∀ z, a.Possible z ↔ z = x := by
      intro z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hall y hy
      · rintro rfl; exact ⟨y0, hy0, hall y0 hy0⟩
    cases x <;> simp [StandinAns.verdict, hp, Verdict.ofPoss]
  | underdetermined y z i =>
    obtain ⟨-, hs, hc⟩ := h
    have h1 := witnessSpec_possible hs .yes
    have h2 := witnessSpec_possible hs .no
    have h3 := witnessSpec_possible hs .inapplicable
    simp only [Witnesses.get] at h1 h2 h3
    simp only [StandinAns.verdict, h1, h2, h3, decide_eq_true_eq]
    revert hc
    cases y <;> cases z <;> cases i <;> simp [Verdict.ofPoss]

/-- **Any two correct answers have the same possible-answer set.** -/
theorem standins_verdict_agree {a : StandinAsk n} {v w : StandinAns n} (hv : StandinCorrect a v)
    (hw : StandinCorrect a w) : v.verdict = w.verdict := by
  rw [standinCorrect_verdict hv, standinCorrect_verdict hw]

/-! ## Validation and the route -/

/-- The support check of `Cascade.Standin.askUngated`: every endpoint nameable and known present, every
edge ungated. -/
def standinSupported (a : StandinAsk n) : Bool :=
  a.ps.all (fun p => p.nameable a.S a.T) && a.ps.all (fun p => p.endpointsPresent a.S a.T) &&
    a.ps.all (fun p => p.ungated)

/-- The world input is well formed (decided by the polynomial `Combined.Public.wfC`). -/
def worldsWF : Option Worlds → Bool
  | none => true
  | some w => (Combined.Public.wfC w.I (Ops.tabC w.I.org).val).val

/-- The world conditions and the gates use only the world input's vocabulary. -/
def worldsInScope (ps : List (Standin n)) : Option Worlds → Bool
  | none => true
  | some w => decide (w.conds.length ≤ ps.length) &&
      w.conds.all (w.I.fmlOK w.I.laws.length 0) &&
      ps.all (fun p => (p.known ++ p.possible).all (fun e => e.gate.descs.all (· < w.I.nDesc)))

/-- **Validation**: no anonymous slot is named; the world input is well formed and declares the
vocabulary of its conditions and of the gates. -/
def validateStandins (a : StandinAsk n) : Option Decline :=
  if !a.ps.all (fun p => p.nameable a.S a.T) then
    some (.outOfScope "the question names an anonymous hidden slot, which has no identity across completions")
  else if !worldsWF a.worlds then some (.malformed "world input not well formed (Cascade.Input.checkWF)")
  else if !worldsInScope a.ps a.worlds then
    some (.outOfScope "more world conditions than alternatives, or a world condition or a gate uses vocabulary the world input does not declare")
  else none

theorem worldsWF_acyclic {w : Option Worlds} (h : worldsWF w = true) :
    ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true := by
  rintro wd rfl
  simp only [worldsWF, Combined.Public.wfC_val] at h
  exact checkWF_acyclic h

/-- An answer from the procedure's triple: by the number of possible answers. -/
def ofWitnesses (t : Witnesses n) : StandinAns n :=
  match t.yes, t.no, t.inap with
  | none, none, none => .noAdmissible
  | some _, none, none => .determined .yes
  | none, some _, none => .determined .no
  | none, none, some _ => .determined .inapplicable
  | y, z, i => .underdetermined y z i

theorem ofWitnesses_correct {a : StandinAsk n} {t : Witnesses n} (hs : gatesSupplied a.ps a.worlds = true)
    (h : WitnessSpec a.fam a.S a.T a.ℓ t) : StandinCorrect a (ofWitnesses t) := by
  have hp := witnessSpec_possible h
  have hall : ∀ x, (t.get x).isSome = false → ∀ y ∈ a.fam, answerAt a.S a.T a.ℓ y.1 y.2 ≠ x :=
    fun x hx y hy he => by rw [(hp x).mp ⟨y, hy, he⟩] at hx; cases hx
  have only : ∀ x, (∀ z, z ≠ x → (t.get z).isSome = false) → (t.get x).isSome = true →
      a.fam.Nonempty ∧ ∀ y ∈ a.fam, answerAt a.S a.T a.ℓ y.1 y.2 = x := by
    intro x hz hx
    obtain ⟨y, hy, -⟩ := (hp x).mpr hx
    refine ⟨⟨y, hy⟩, fun y' hy' => ?_⟩
    by_contra hne
    exact hall _ (hz _ hne) y' hy' rfl
  rcases t with ⟨y, z, i⟩
  simp only [Witnesses.get] at hp hall only
  cases y <;> cases z <;> cases i <;> simp only [ofWitnesses, StandinCorrect]
  · refine ⟨hs, Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
    rcases answerAt_cases a.S a.T a.ℓ y.1 y.2 with h' | h' | h'
    · exact hall .yes rfl y hy h'
    · exact hall .no rfl y hy h'
    · exact hall .inapplicable rfl y hy h'
  · exact ⟨hs, only .inapplicable (fun x hx => by cases x <;> simp_all) rfl⟩
  · exact ⟨hs, only .no (fun x hx => by cases x <;> simp_all) rfl⟩
  · exact ⟨hs, h, by simp⟩
  · exact ⟨hs, only .yes (fun x hx => by cases x <;> simp_all) rfl⟩
  · exact ⟨hs, h, by simp⟩
  · exact ⟨hs, h, by simp⟩
  · exact ⟨hs, h, by simp⟩

def standinExec (k b : Nat) (a : StandinAsk n) : RouteOut (StandinAns n) :=
  match askUnion a.ps a.worlds k a.S a.T a.ℓ b with
  | .answered t => .answer (ofWitnesses t)
  | .refused j => .decline (.resource "stand-in alternatives" j)
  | .stopped st i bb => .decline (.resource s!"{st}, alternative {i}" bb)
  | .unsupplied why => .decline (.missingMeaning why)

theorem standinUnion_agree (k b : Nat) (a : StandinAsk n) (v : StandinAns n)
    (hp : ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true)
    (h : standinExec k b a = .answer v) : StandinCorrect a v := by
  unfold standinExec at h
  split at h
  · rename_i t ht
    simp only [RouteOut.answer.injEq] at h; subst h
    exact ofWitnesses_correct (askUnion_answered_supplied ht) (askUnion_answered hp ht)
  all_goals cases h

/-- The route declines only at an allowance or for an unsupplied gate meaning. -/
theorem standinUnion_declines_supply (k b : Nat) (a : StandinAsk n) {d : Decline}
    (h : standinExec k b a = .decline d) : d.isSupplyOrResource = true := by
  unfold standinExec at h
  split at h
  · cases h
  all_goals (simp only [RouteOut.decline.injEq] at h; subst h; rfl)

/-- **The stand-in union route** (at most `k` alternatives; state allowance `b` per world search). -/
def standinUnionRoute (n : Nat) (k b : Nat) : Route StandinRoute (StandinAsk n) (StandinAns n) StandinCorrect where
  id := .union
  Pre := fun a => ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true
  cls := fun a => worldsWF a.worlds
  cls_sound := fun _ h => worldsWF_acyclic h
  exec := standinExec k b
  agree := standinUnion_agree k b

/-! ## The setting -/

/-- What is documented of the stand-in route. -/
def StandinRoute.info : StandinRoute → RouteInfo
  | .union =>
    { label := "standins/union"
      question := "bounded route question over a finite union of route stand-ins, every named endpoint a definite referent; endpoints of unsettled existence (inapplicable is an answer) and gated edges over a world input, correlated with structure through the alternatives"
      routeDecl := ``Cascade.Answer.standinUnionRoute
      agreement := ``Cascade.Answer.standinUnion_agree
      classTest := "the world input, if any, is well formed"
      procedure := "Cascade.Standin.askUnion: per alternative the top, middle and bottom completions, and the world searches by the relevance closure; alternative allowance and state allowance"
      declines := "the alternative allowance, a world search's state allowance, or gated edges without a world input (standinUnion_declines_supply)" }

/-- The label of a route, as printed in replies and tables. -/
def StandinRoute.label (r : StandinRoute) : String := (StandinRoute.info r).label

/-- **The stand-in setting over named endpoints**, for stand-ins with `n` slots. -/
@[reducible] def Setting.standins (n : Nat) : Setting where
  name := "stand-ins, named endpoints"
  Q := StandinAsk n
  A := StandinAns n
  Correct := StandinCorrect
  Id := StandinRoute
  routes := [.union]
  routes_complete := fun r => by cases r; decide
  info := StandinRoute.info
  Policy := SearchPolicy
  default := SearchPolicy.default
  validate := validateStandins
  registry := fun p => [standinUnionRoute n p.alternatives p.states]
  distinct := fun _ => ids_nodup_of_eq (l := [.union]) rfl (by decide)

/-- Two answers of the stand-in setting have the same verdict. -/
theorem standins_verdict_reading (n : Nat) :
    ∀ q a b, (Setting.standins n).Correct q a → (Setting.standins n).Correct q b →
      StandinAns.verdict a = StandinAns.verdict b :=
  fun _ _ _ ha hb => standins_verdict_agree ha hb

theorem validateStandins_none {a : StandinAsk n} (h : validateStandins a = none) :
    worldsWF a.worlds = true := by
  by_contra hne
  simp only [Bool.not_eq_true] at hne
  unfold validateStandins at h
  split at h
  · cases h
  · rw [hne] at h; simp at h

/-- **The account of the stand-in setting over named endpoints.** -/
def Setting.Account.standins (n : Nat) : (Setting.standins n).Account where
  Class := Option Bool
  classes := [none, some true, some false]
  complete := fun c => by rcases c with _ | _ | _ <;> decide
  classify := (Setting.standins n).classifyValid standinSupported
  label
    | none => "stand-ins, named endpoints: refused by validation (anonymous slot named, world input malformed or out of scope)"
    | some s => s!"stand-ins, named endpoints: {if s then "endpoints known present, ungated" else "endpoint of unsettled existence, or gated edges"}"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some _ => .covers .union (fun p a h => by
      have hv := (Setting.classifyValid_some h).1
      exact ⟨hv, standinUnionRoute n p.alternatives p.states, List.mem_singleton_self _, rfl,
        validateStandins_none hv, fun d hd => standinUnion_declines_supply _ _ a hd⟩) none

end Cascade.Answer
