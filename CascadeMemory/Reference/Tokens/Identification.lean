import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied
import CascadeMemory.Reference.BearerRenaming.Input

/-!
# Bearer tokens are identified across interpretations by the input and the supplier

A bearer token's role is fixed for the whole family by the input (candidate lists, `refIs` literals) and by the supplier
(structural atoms are keyed by token and do not vary with the interpretation).

* Renaming the candidates and not the supplier, or the reverse, can change an answer; in the same example renaming both
  does not (`partial_renaming_changes_answer`).  Renaming everything by one permutation never does
  (`BearerRenaming.semanticAnswerA_ren`).
* The admissible family need not be closed under renaming the bearers of one interpretation
  (`relabel_not_admissible`): the input says which token is which in every interpretation.
-/

namespace Cascade.Reference.Tokens
open Cascade Cascade.Reference

/-- One description, sole candidate bearer `b`. -/
def Iat (b : Nat) : InputA := ⟨1, [[some b]], [], [], [], []⟩

/-- A supplier in which exactly bearer `c` is a constituent of whole 0. -/
def Aat (c : Nat) : Atoms := ⟨fun X b => X = 0 ∧ b = c, fun _ _ => False, fun _ _ _ => False,
  fun _ _ _ => False⟩

/-- "Is the description a constituent of whole 0?" -/
def qC : Question := ⟨.tt, .constituent 0 (.d 0)⟩

/-- The world in which description 0 denotes `b` and nothing else denotes. -/
def Wat (b : Nat) : World := ⟨fun d => if d = 0 then some b else none, fun _ => true, fun _ _ => false⟩

theorem adm_Wat (A : Atoms) (b : Nat) : AdmissibleA A (Iat b) (Wat b) := by
  refine ⟨fun d => ?_, fun d b' _ _ => rfl, by simp [Iat], by simp [Iat]⟩
  rcases d with _ | d <;> simp [Iat, InputA.candOf, Wat]

theorem ref_of_adm {A : Atoms} {b : Nat} {W : World} (h : AdmissibleA A (Iat b) W) :
    W.ref 0 = some b := by
  have hd := h.dom 0; simpa [Iat, InputA.candOf] using hd

theorem answer_qC {b c : Nat} {W : World} (h : AdmissibleA (Aat c) (Iat b) W) :
    answerOfA (Aat c) (Iat b) qC W = if b = c then .yes else .no := by
  have hr := ref_of_adm h
  by_cases e : b = c
  · simp [answerOfA, qC, fsemA, Tm.eval, hr, Aat, e]
  · simp [answerOfA, qC, fsemA, Tm.eval, hr, Aat, e]

theorem poss_qC (b c : Nat) (a : Ans) :
    PossibleAnsA (Aat c) (Iat b) qC a ↔ a = if b = c then .yes else .no := by
  constructor
  · rintro ⟨W, hW, rfl⟩; exact answer_qC hW
  · rintro rfl; exact ⟨Wat b, adm_Wat _ b, answer_qC (adm_Wat _ b)⟩

theorem verdict_qC_eq {b c : Nat} (e : b = c) : semanticAnswerA (Aat c) (Iat b) qC = .determined .yes := by
  have hr : (if b = c then Ans.yes else Ans.no) = .yes := if_pos e
  rw [Examples.Supplied.verdict_of ⟨true, false, false⟩ (fun a => by
    rw [poss_qC, hr]; cases a <;> decide)]
  rfl

theorem verdict_qC_ne {b c : Nat} (e : b ≠ c) : semanticAnswerA (Aat c) (Iat b) qC = .determined .no := by
  have hr : (if b = c then Ans.yes else Ans.no) = .no := if_neg e
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    rw [poss_qC, hr]; cases a <;> decide)]
  rfl

theorem partial_renaming_changes_answer :
    semanticAnswerA (Aat 0) (Iat 0) qC = .determined .yes ∧
    semanticAnswerA (Aat 0) (Iat 1) qC = .determined .no ∧
    semanticAnswerA (Aat 1) (Iat 0) qC = .determined .no ∧
    semanticAnswerA (Aat 1) (Iat 1) qC = .determined .yes :=
  ⟨verdict_qC_eq rfl, verdict_qC_ne (by decide), verdict_qC_ne (by decide), verdict_qC_eq rfl⟩

theorem relabel_not_admissible (A : Atoms) :
    AdmissibleA A (Iat 0) (Wat 0) ∧ ¬ AdmissibleA A (Iat 0) (BearerRenaming.World.ren (Equiv.swap 0 1) (Wat 0)) := by
  refine ⟨adm_Wat A 0, fun h => ?_⟩
  have := ref_of_adm h
  simp [BearerRenaming.World.ren, Wat] at this

end Cascade.Reference.Tokens
