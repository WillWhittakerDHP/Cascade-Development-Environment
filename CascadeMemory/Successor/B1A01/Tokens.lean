import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied

/-!
# B1-A01 · Bearer tokens are identified across interpretations, by the input and the supplier

Book I §3.1: "Nothing identifies bearers *across* interpretations: two interpretations may use one
token for different things."  In the Lean, a bearer token's role is fixed for the whole family by
the input (candidate lists, `refIs` literals) and by the supplier (structural atoms are keyed by
token and do not vary with the interpretation).

1. **Renaming candidates but not the supplier changes an answer** (and the reverse), while renaming
   both does not.  This is part (ii) of the open opportunity `2026-12-01-token-renaming`, at 1.0.1.
2. **The admissible family is not closed under relabelling one interpretation**: the input itself
   says which token is which in every interpretation.
-/

namespace B1A01.Tokens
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

theorem verdict_qC_eq {b c : Nat} (e : b = c) :
    Verdict.ofPossible (PossibleAnsA (Aat c) (Iat b) qC) = .determined .yes := by
  have hr : (if b = c then Ans.yes else Ans.no) = .yes := if_pos e
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨true, false, false⟩)]; · rfl
  intro a
  rw [poss_qC, hr]; cases a <;> decide

theorem verdict_qC_ne {b c : Nat} (e : b ≠ c) :
    Verdict.ofPossible (PossibleAnsA (Aat c) (Iat b) qC) = .determined .no := by
  have hr : (if b = c then Ans.yes else Ans.no) = .no := if_neg e
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, true, false⟩)]; · rfl
  intro a
  rw [poss_qC, hr]; cases a <;> decide

/-- **Renaming 0 ↔ 1 in the candidates only, or in the supplier only, changes the verdict;
renaming both keeps it.** -/
theorem partial_renaming_changes_answer :
    Verdict.ofPossible (PossibleAnsA (Aat 0) (Iat 0) qC) = .determined .yes ∧
    Verdict.ofPossible (PossibleAnsA (Aat 0) (Iat 1) qC) = .determined .no ∧
    Verdict.ofPossible (PossibleAnsA (Aat 1) (Iat 0) qC) = .determined .no ∧
    Verdict.ofPossible (PossibleAnsA (Aat 1) (Iat 1) qC) = .determined .yes :=
  ⟨verdict_qC_eq rfl, verdict_qC_ne (by decide), verdict_qC_ne (by decide), verdict_qC_eq rfl⟩

/-- Swap tokens 0 and 1 in one interpretation. -/
def swap01 (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 0 else n

def relabel (W : World) : World :=
  ⟨fun d => (W.ref d).map swap01, fun b => W.ex (swap01 b), fun a b => W.val a (swap01 b)⟩

/-- **The family is not closed under relabelling one interpretation**: the input fixes which token
is the candidate, in every interpretation. -/
theorem relabel_not_admissible (A : Atoms) :
    AdmissibleA A (Iat 0) (Wat 0) ∧ ¬ AdmissibleA A (Iat 0) (relabel (Wat 0)) := by
  refine ⟨adm_Wat A 0, fun h => ?_⟩
  have := ref_of_adm h
  simp [relabel, Wat, swap01] at this

end B1A01.Tokens
