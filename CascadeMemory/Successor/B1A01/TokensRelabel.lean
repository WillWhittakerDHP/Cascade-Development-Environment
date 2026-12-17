import Cascade.Reference.Evaluator
import B1A01.Tokens

open B1A01.Tokens (Wat relabel swap01)
open Cascade.Examples.Supplied (Iroom)


/-!
# B1-A01 · Relabelling one interpretation changes a `refIs` answer inside the family

Probe suggested by lexicographer-1 (B1-A01).  Book I §3.1 reads two ways: R1, bearer tokens are
rigid across the family; R2, tokens are per-interpretation labels.  The step from
`(W 0).ref 0 ≠ (W 1).ref 0` to "the bearer is open" (`CorefOpen.coref_certain_bearer_open`) is valid
only under R1.  Here, with one description whose candidates are bearers 0 and 1 (the adopted input
`Iroom`), swapping the tokens 0 ↔ 1 in one admissible interpretation gives another *admissible*
interpretation, yet the
answer to "does the description denote bearer 0?" changes from no to yes.  So per-interpretation
relabelling is not a symmetry of the answers.  If it were (R2), this question's field would not be
well defined.
-/

namespace B1A01.TokensRelabel
open Cascade Cascade.Reference

/-- "Does the description denote bearer 0?" -/
def qRef : Question := ⟨.tt, .refIs (.d 0) 0⟩


theorem relabel_changes_refIs_answer (A : Atoms) :
    AdmissibleA A Iroom (Wat 1) ∧ AdmissibleA A Iroom (relabel (Wat 1)) ∧
      answerOfA A Iroom qRef (Wat 1) = .no ∧ answerOfA A Iroom qRef (relabel (Wat 1)) = .yes := by
  refine ⟨⟨fun d => ?_, fun d b _ _ => rfl, by simp [Iroom], by simp [Iroom]⟩,
    ⟨fun d => ?_, fun d b _ _ => by simp [relabel, Wat], by simp [Iroom], by simp [Iroom]⟩, ?_, ?_⟩
  · rcases d with _ | d <;> simp [Iroom, InputA.candOf, Wat]
  · rcases d with _ | d <;> simp [Iroom, InputA.candOf, Wat, relabel, swap01]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat, relabel, swap01]

end B1A01.TokensRelabel
