import Cascade.Answer.Standins
import Cascade.Standin.Candidates

/-!
# Cascade.Answer.StandinCandidates — the stand-in route question over candidate endpoints

The question `Cascade.Ask.standinCandidates` carries the same data as `Cascade.Ask.standins` — a
union of stand-ins, endpoint lists `S` and `T`, a bound `ℓ`, an optional world input — over the
same family (`Cascade.Answer.StandinAsk.fam`: completions of the declared alternatives with the
admissible worlds of each), and reads the endpoint lists as **candidate sets**
(`Cascade.Standin.answerAtCandidates`).  Its answer is `noAdmissible`, `determined a`, or
`underdetermined` with a realized witness completion for each possible answer
(`StandinCandidatesCorrect`); its image in `Verdict` is the semantic verdict
(`standinCandidatesCorrect_verdict`).  Gated edges without a world input are a missing meaning.

The route `standinCandidatesRoute k b` runs `Cascade.Standin.askUnionCandidates` with at most `k`
alternatives and state allowance `b` for each world search; its agreement theorem
`standinCandidates_agree` rests on `Cascade.Standin.askUnionCandidates_answered` and reaches no
other route's agreement theorem.  It declines only at an allowance or for unsupplied gate meaning
(`standinCandidates_declines_supply`).

**The setting** is the family of values `Setting.standinCandidates n`: route identifiers
`StandinCandidatesRoute`, resource policy `SearchPolicy`, one route `standins/candidates`; its answers
agree in their verdicts (`standinCandidatesCorrect_verdict`).  The account
(`Setting.Account.standinCandidates`) has two classes: validation refusals, and every other question,
covered by the route.
-/


namespace Cascade.Answer
open Cascade Cascade.Standin

/-- The routes of the stand-in setting over candidate endpoints. -/
inductive StandinCandidatesRoute where
  /-- the union of the stand-ins, the endpoint lists read as candidate sets -/
  | candidates
  deriving DecidableEq, Repr, Inhabited

variable {n : Nat}

/-- `x` is a possible answer of the candidate-set question. -/
def StandinAsk.PossibleCandidates (a : StandinAsk n) (x : Ans) : Prop :=
  ∃ y ∈ a.fam, answerAtCandidates a.S a.T a.ℓ y.1 y.2 = x

/-- **Correctness for the candidate-set question**: as `StandinCorrect`, with the candidate reading
of every member. -/
def StandinCandidatesCorrect (a : StandinAsk n) : StandinAns n → Prop
  | .noAdmissible => gatesSupplied a.ps a.worlds = true ∧ a.fam = ∅
  | .determined x => gatesSupplied a.ps a.worlds = true ∧ a.fam.Nonempty ∧
      ∀ y ∈ a.fam, answerAtCandidates a.S a.T a.ℓ y.1 y.2 = x
  | .underdetermined y z i => gatesSupplied a.ps a.worlds = true ∧
      WitnessSpecBy (answerAtCandidates a.S a.T a.ℓ) a.fam ⟨y, z, i⟩ ∧
      2 ≤ y.isSome.toNat + z.isSome.toNat + i.isSome.toNat

open Classical in
/-- The semantic verdict of the candidate-set question. -/
noncomputable def standinCandidatesVerdict (a : StandinAsk n) : Verdict :=
  Verdict.ofPoss ⟨decide (a.PossibleCandidates .yes), decide (a.PossibleCandidates .no),
    decide (a.PossibleCandidates .inapplicable)⟩

theorem witnessSpecBy_possible {a : StandinAsk n} {t : Witnesses n}
    (h : WitnessSpecBy (answerAtCandidates a.S a.T a.ℓ) a.fam t) (x : Ans) :
    a.PossibleCandidates x ↔ (t.get x).isSome = true := by
  constructor
  · intro hp
    cases hx : t.get x with
    | none => exact absurd hp ((h x).2 hx)
    | some c => rfl
  · intro hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨W, hW, hx⟩ := (h x).1 c hc
    exact ⟨(c, W), hW, hx⟩

theorem ofWitnesses_candidates {a : StandinAsk n} {t : Witnesses n}
    (hs : gatesSupplied a.ps a.worlds = true) (h : WitnessSpecBy (answerAtCandidates a.S a.T a.ℓ) a.fam t) :
    StandinCandidatesCorrect a (ofWitnesses t) := by
  have hp := witnessSpecBy_possible h
  have hall : ∀ x, (t.get x).isSome = false → ∀ y ∈ a.fam, answerAtCandidates a.S a.T a.ℓ y.1 y.2 ≠ x :=
    fun x hx y hy he => by rw [(hp x).mp ⟨y, hy, he⟩] at hx; cases hx
  have only : ∀ x, (∀ z, z ≠ x → (t.get z).isSome = false) → (t.get x).isSome = true →
      a.fam.Nonempty ∧ ∀ y ∈ a.fam, answerAtCandidates a.S a.T a.ℓ y.1 y.2 = x := by
    intro x hz hx
    obtain ⟨y, hy, -⟩ := (hp x).mpr hx
    refine ⟨⟨y, hy⟩, fun y' hy' => ?_⟩
    by_contra hne
    exact hall _ (hz _ hne) y' hy' rfl
  rcases t with ⟨y, z, i⟩
  simp only [Witnesses.get] at hp hall only
  cases y <;> cases z <;> cases i <;> simp only [ofWitnesses, StandinCandidatesCorrect]
  · refine ⟨hs, Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
    rcases answerAtCandidates_cases a.S a.T a.ℓ y.1 y.2 with h' | h' | h'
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

/-- **A correct answer's possible-answer set is the semantic verdict.** -/
theorem standinCandidatesCorrect_verdict {a : StandinAsk n} {v : StandinAns n}
    (h : StandinCandidatesCorrect a v) : v.verdict = standinCandidatesVerdict a := by
  classical
  unfold standinCandidatesVerdict
  cases v with
  | noAdmissible =>
    obtain ⟨-, he⟩ := h
    have : ∀ x, ¬ a.PossibleCandidates x := fun x ⟨y, hy, _⟩ => by rw [he] at hy; exact hy
    simp [StandinAns.verdict, this, Verdict.ofPoss]
  | determined x =>
    obtain ⟨-, ⟨y0, hy0⟩, hall⟩ := h
    have hp : ∀ z, a.PossibleCandidates z ↔ z = x := by
      intro z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hall y hy
      · rintro rfl; exact ⟨y0, hy0, hall y0 hy0⟩
    cases x <;> simp [StandinAns.verdict, hp, Verdict.ofPoss]
  | underdetermined y z i =>
    obtain ⟨-, hs, hc⟩ := h
    have h1 := witnessSpecBy_possible hs .yes
    have h2 := witnessSpecBy_possible hs .no
    have h3 := witnessSpecBy_possible hs .inapplicable
    simp only [Witnesses.get] at h1 h2 h3
    simp only [StandinAns.verdict, h1, h2, h3, decide_eq_true_eq]
    revert hc
    cases y <;> cases z <;> cases i <;> simp [Verdict.ofPoss]

def standinCandidatesExec (k b : Nat) (a : StandinAsk n) : RouteOut (StandinAns n) :=
  match askUnionCandidates a.ps a.worlds k a.S a.T a.ℓ b with
  | .answered t => .answer (ofWitnesses t)
  | .refused j => .decline (.resource "stand-in alternatives" j)
  | .stopped st i bb => .decline (.resource s!"{st}, alternative {i}" bb)
  | .unsupplied why => .decline (.missingMeaning why)

theorem standinCandidates_agree (k b : Nat) (a : StandinAsk n) (v : StandinAns n)
    (hp : ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true)
    (h : standinCandidatesExec k b a = .answer v) : StandinCandidatesCorrect a v := by
  unfold standinCandidatesExec at h
  split at h
  · rename_i t ht
    simp only [RouteOut.answer.injEq] at h; subst h
    exact ofWitnesses_candidates (askUnionCandidates_answered_supplied ht) (askUnionCandidates_answered hp ht)
  all_goals cases h

theorem standinCandidates_declines_supply (k b : Nat) (a : StandinAsk n) {d : Decline}
    (h : standinCandidatesExec k b a = .decline d) : d.isSupplyOrResource = true := by
  unfold standinCandidatesExec at h
  split at h
  · cases h
  all_goals (simp only [RouteOut.decline.injEq] at h; subst h; rfl)

/-- **The candidate-set stand-in route.** -/
def standinCandidatesRoute (n : Nat) (k b : Nat) :
    Route StandinCandidatesRoute (StandinAsk n) (StandinAns n) StandinCandidatesCorrect where
  id := .candidates
  Pre := fun a => ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true
  cls := fun a => worldsWF a.worlds
  cls_sound := fun _ h => worldsWF_acyclic h
  exec := standinCandidatesExec k b
  agree := standinCandidates_agree k b

/-! ## The setting -/

/-- What is documented of the candidate-endpoint route. -/
def StandinCandidatesRoute.info : StandinCandidatesRoute → RouteInfo
  | .candidates =>
    { label := "standins/candidates"
      question := "the same bounded route question with the endpoint lists read as candidate sets: does some present source candidate reach some present target candidate? (inapplicable where no source or no target candidate is present)"
      routeDecl := ``Cascade.Answer.standinCandidatesRoute
      agreement := ``Cascade.Answer.standinCandidates_agree
      classTest := "the world input, if any, is well formed"
      procedure := "Cascade.Standin.askUnionCandidates: per alternative the top, middle and bottom completions with the candidate presupposition, and the same world searches; alternative allowance and state allowance"
      declines := "the alternative allowance, a world search's state allowance, or gated edges without a world input (standinCandidates_declines_supply)" }

/-- The label of a route, as printed in replies and tables. -/
def StandinCandidatesRoute.label (r : StandinCandidatesRoute) : String := (StandinCandidatesRoute.info r).label

/-- **The stand-in setting over candidate endpoints**, for stand-ins with `n` slots. -/
@[reducible] def Setting.standinCandidates (n : Nat) : Setting where
  name := "stand-ins, candidate endpoints"
  Q := StandinAsk n
  A := StandinAns n
  Correct := StandinCandidatesCorrect
  Id := StandinCandidatesRoute
  routes := [.candidates]
  routes_complete := fun r => by cases r; decide
  info := StandinCandidatesRoute.info
  Policy := SearchPolicy
  default := SearchPolicy.default
  validate := validateStandins
  registry := fun p => [standinCandidatesRoute n p.alternatives p.states]
  distinct := fun _ => ids_nodup_of_eq (l := [.candidates]) rfl (by decide)

/-- Two answers of the candidate-endpoint setting have the same verdict. -/
theorem standinCandidates_verdict_reading (n : Nat) :
    ∀ q a b, (Setting.standinCandidates n).Correct q a → (Setting.standinCandidates n).Correct q b →
      StandinAns.verdict a = StandinAns.verdict b :=
  fun _ _ _ ha hb => by rw [standinCandidatesCorrect_verdict ha, standinCandidatesCorrect_verdict hb]

/-- **The account of the stand-in setting over candidate endpoints.** -/
def Setting.Account.standinCandidates (n : Nat) : (Setting.standinCandidates n).Account where
  Class := Option Unit
  classes := [none, some ()]
  complete
    | none => by decide
    | some () => by decide
  classify := (Setting.standinCandidates n).classifyValid fun _ => ()
  label
    | none => "stand-ins, candidate endpoints: refused by validation (anonymous slot named, world input malformed or out of scope)"
    | some () => "stand-ins, candidate endpoints"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some () => .covers .candidates (fun p a h => by
      have hv := (Setting.classifyValid_some h).1
      exact ⟨hv, standinCandidatesRoute n p.alternatives p.states, List.mem_singleton_self _, rfl,
        validateStandins_none hv, fun d hd => standinCandidates_declines_supply _ _ a hd⟩) none

end Cascade.Answer
