import Cascade.Reference.Evaluator

/-!
# B1-A01 · Relabelling one interpretation changes a `refIs` answer inside the family

Probe suggested by lexicographer-1 (B1-A01).  Book I §3.1 reads two ways: R1, bearer tokens are
rigid across the family; R2, tokens are per-interpretation labels.  The step from
`(W 0).ref 0 ≠ (W 1).ref 0` to "the bearer is open" (`CorefOpen.coref_certain_bearer_open`) is valid
only under R1.  Here, with one description whose candidates are bearers 0 and 1, swapping the
tokens 0 ↔ 1 in one admissible interpretation gives another *admissible* interpretation, yet the
answer to "does the description denote bearer 0?" changes from no to yes.  So per-interpretation
relabelling is not a symmetry of the answers.  If it were (R2), this question's field would not be
well defined.
-/

namespace B1A01.TokensRelabel
open Cascade Cascade.Reference

/-- One description, candidates bearer 0 and bearer 1. -/
def Iopen : InputA := ⟨1, [[some 0, some 1]], [], [], [], []⟩

/-- "Does the description denote bearer 0?" -/
def qRef : Question := ⟨.tt, .refIs (.d 0) 0⟩

def Wat (b : Nat) : World := ⟨fun d => if d = 0 then some b else none, fun _ => true, fun _ _ => false⟩

def swap01 (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 0 else n

def relabel (W : World) : World :=
  ⟨fun d => (W.ref d).map swap01, fun b => W.ex (swap01 b), fun a b => W.val a (swap01 b)⟩

theorem relabel_changes_refIs_answer (A : Atoms) :
    AdmissibleA A Iopen (Wat 1) ∧ AdmissibleA A Iopen (relabel (Wat 1)) ∧
      answerOfA A Iopen qRef (Wat 1) = .no ∧ answerOfA A Iopen qRef (relabel (Wat 1)) = .yes := by
  refine ⟨⟨fun d => ?_, fun d b _ _ => rfl, by simp [Iopen], by simp [Iopen]⟩,
    ⟨fun d => ?_, fun d b _ _ => by simp [relabel, Wat], by simp [Iopen], by simp [Iopen]⟩, ?_, ?_⟩
  · rcases d with _ | d <;> simp [Iopen, InputA.candOf, Wat]
  · rcases d with _ | d <;> simp [Iopen, InputA.candOf, Wat, relabel, swap01]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat, relabel, swap01]

end B1A01.TokensRelabel
