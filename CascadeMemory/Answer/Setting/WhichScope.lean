import CascadeMemory.Answer.Setting.LargeAllowances
import CascadeMemory.Inquiry.Revision.AppendedLaws

/-!
# What the answers to a `which` question need of the input

The closure route answers a `which` question by appending one law, the qualification and the body, and asking about each
description.  Its answers are correct as soon as the containment of the organization is acyclic and the constraints call
only laws that the input has (`whichExec_correct`); the scope check `Inquiry.whichOK` of the question is not used.

* The premise on the constraints is needed: a constraint that calls the first missing law is false of it in the input
  and calls the appended law in the encoding (`undeclared_call_in_constraint`).
* A call of an undeclared law is false, so a question that makes one still has a
  correct answer in the sense of `WhichCorrect`, here that no description is an answer (`undeclared_call_in_question`).
-/

set_option autoImplicit false

namespace Cascade.Answer.WhichScope

open Cascade _root_.Inquiry

variable {I : Input}

theorem possible_whichQ_iff (hc : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true) (κ p : Fml) {x : ℕ}
    (hx : x < I.nDesc) (a : Ans) : PossibleAns (withWhich I κ p) (whichQ I x) a ↔
      (a = .yes ∧ ∃ W, Admissible I W ∧ WhichHolds I κ p W x) ∨
        (a = .no ∧ ∃ W, Admissible I W ∧ ¬ WhichHolds I κ p W x) := by
  have adm (W : World) : Admissible (withWhich I κ p) W ↔ Admissible I W :=
    Cascade.Inquiry.Revision.admissible_appendLaws_of_lawsBelow I [whichLaw κ p] hc W
  simp only [PossibleAns, answerOf_whichQ I κ p _ hx, adm]
  constructor
  · rintro ⟨W, hW, rfl⟩
    by_cases h : WhichHolds I κ p W x
    · exact .inl ⟨if_pos h, W, hW, h⟩
    · exact .inr ⟨if_neg h, W, hW, h⟩
  · rintro (⟨rfl, W, hW, h⟩ | ⟨rfl, W, hW, h⟩)
    exacts [⟨W, hW, if_pos h⟩, ⟨W, hW, if_neg h⟩]

theorem semanticAnswer_whichQ (hc : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true) (κ p : Fml) {x : ℕ}
    (hx : x < I.nDesc) : semanticAnswer (withWhich I κ p) (whichQ I x) = statusSem I κ p x := by
  simp only [semanticAnswer, possSem, statusSem]
  congr 2 <;> simp [possible_whichQ_iff hc κ p hx]

theorem whichExec_correct {n : ℕ} {a : WhichAsk} {st : WhichStatus} (hac : a.I.org.H.acyclicCheck = true)
    (hc : ∀ c ∈ a.I.constraints, lawsBelow a.I.laws.length c = true) (h : whichExec n a = .answer st) :
    WhichCorrect a st :=
  statusExec_correct a (closureStatus a.I a.qual a.body (some n)) (fun x _ hx hv =>
    (closureRun_sound (withWhich a.I a.qual a.body) (whichQ a.I x) _ hac hv).trans (semanticAnswer_whichQ hc _ _ hx)) h

theorem whichExec_enough (a : WhichAsk) (hac : a.I.org.H.acyclicCheck = true) : ∃ N, ∀ n, N ≤ n →
    whichExec n a = .answer ((List.range a.I.nDesc).map fun x =>
      (x, semanticAnswer (withWhich a.I a.qual a.body) (whichQ a.I x))) := by
  choose B hB using fun x => closureRunW_enough (withWhich a.I a.qual a.body) (whichQ a.I x) hac
  refine ⟨(Finset.range a.I.nDesc).sup B, fun n hn => ?_⟩
  have e : statusList a.I a.qual a.body (some n) = (List.range a.I.nDesc).map fun x =>
      (x, .verdict (semanticAnswer (withWhich a.I a.qual a.body) (whichQ a.I x))) :=
    List.map_congr_left fun x hx => by
      have := (Finset.le_sup (f := B) (Finset.mem_range.2 (List.mem_range.1 hx))).trans hn
      rw [closureStatus, closureRunW_verdict (hB x n n this this)]
  have hf : firstStop (statusList a.I a.qual a.body (some n)) = none := by
    simp [e, firstStop, isVerdict]
  rw [whichExec, statusExec, hf, e]
  simp only [List.map_map]
  rfl

/-- One description, of bearer 0. -/
def one (cs : List Fml) : Input := ⟨1, [[some 0]], ⟨0, ⟨(·.elim0), (·.elim0), []⟩, (·.elim0)⟩, [], [], cs, []⟩

theorem undeclared_call_in_constraint :
    let a : WhichAsk := ⟨one [.not (.law 0 [.d 0])], .tt, .tt⟩
    a.I.org.H.acyclicCheck = true ∧ whichOK a.I a.qual a.body = true ∧
      ∃ n, whichExec n a = .answer [(0, .noAdmissible)] ∧ ¬ WhichCorrect a [(0, .noAdmissible)] := by
  intro a
  obtain ⟨n, h⟩ := whichExec_enough a (by decide)
  have h0 : semanticAnswer (withWhich a.I a.qual a.body) (whichQ a.I 0) = .noAdmissible :=
    (semanticAnswer_noAdmissible_iff _ _).2 fun ⟨W, hW⟩ => by
      have := hW.cons (.not (whichAtom a.I 0)) (List.mem_singleton_self _)
      rw [fsem, fsem_whichAtom a.I _ _ W (Nat.lt_succ_self 0)] at this
      exact this ⟨Nat.lt_succ_self 0, by simp [a, fsem], by simp [a, fsem]⟩
  refine ⟨by decide, by decide, n, (h n le_rfl).trans (by simp [a, one, ← h0]), fun hw => ?_⟩
  have hs : Verdict.noAdmissible = statusSem a.I .tt .tt 0 := by simpa [WhichCorrect, a, one] using hw
  have hW : Admissible a.I ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩ :=
    ⟨fun d => by by_cases h : d = 0 <;> simp [a, one, Input.candOf, h], by simp, by simp [a, one, fsem],
      by simp [a, one]⟩
  have hp := congrArg (·.poss.yes) hs
  simp only [statusSem, poss_ofPoss] at hp
  simp only [Verdict.poss, Bool.false_eq, decide_eq_false_iff_not] at hp
  exact hp ⟨_, hW, by simp [WhichHolds, a, one, fsem]⟩

theorem undeclared_call_in_question :
    let a : WhichAsk := ⟨one [], .tt, .law 0 [.v 0]⟩
    whichOK a.I a.qual a.body = false ∧
      ∃ n st, whichExec n a = .answer st ∧ WhichCorrect a st ∧ ∀ W, ¬ WhichHolds a.I a.qual a.body W 0 := by
  intro a
  obtain ⟨n, h⟩ := whichExec_enough a (by decide)
  exact ⟨by decide, n, _, h n le_rfl, whichExec_correct (by decide) (by simp [a, one]) (h n le_rfl),
    fun W hW => by simpa [a, one, fsem] using hW.2.2⟩

end Cascade.Answer.WhichScope
