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
-/


namespace Cascade.Answer
open Cascade Cascade.Standin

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
    Route RouteId (StandinAsk n) (StandinAns n) StandinCandidatesCorrect where
  id := .standinCandidates
  Pre := fun a => ∀ wd, a.worlds = some wd → wd.I.org.H.acyclicCheck = true
  cls := fun a => worldsWF a.worlds
  cls_sound := fun _ h => worldsWF_acyclic h
  exec := standinCandidatesExec k b
  agree := standinCandidates_agree k b

end Cascade.Answer
