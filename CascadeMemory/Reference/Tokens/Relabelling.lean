import Cascade.Reference.Evaluator
import CascadeMemory.Reference.Tokens.Identification

open Cascade.Reference.Tokens (Wat)
open Cascade.Reference.BearerRenaming (World.ren)
open Cascade.Examples.Supplied (Iroom)

/-!
# Renaming the bearers of one interpretation can change a `refIs` answer inside the family

One description has bearers 0 and 1 as candidates (`Iroom`).  Swapping the tokens 0 and 1 in one admissible
interpretation gives another admissible interpretation, and the answer to "does the description denote bearer 0?"
changes from no to yes (`relabel_changes_refIs_answer`).
-/

namespace Cascade.Reference.Tokens.Relabelling
open Cascade Cascade.Reference

/-- "Does the description denote bearer 0?" -/
def qRef : Question := ⟨.tt, .refIs (.d 0) 0⟩

theorem relabel_changes_refIs_answer (A : Atoms) :
    AdmissibleA A Iroom (Wat 1) ∧ AdmissibleA A Iroom (World.ren (Equiv.swap 0 1) (Wat 1)) ∧
      answerOfA A Iroom qRef (Wat 1) = .no ∧ answerOfA A Iroom qRef (World.ren (Equiv.swap 0 1) (Wat 1)) = .yes := by
  refine ⟨⟨fun d => ?_, fun d b _ _ => rfl, by simp [Iroom], by simp [Iroom]⟩,
    ⟨fun d => ?_, fun d b _ _ => by simp [World.ren, Wat], by simp [Iroom], by simp [Iroom]⟩, ?_, ?_⟩
  · rcases d with _ | d <;> simp [Iroom, InputA.candOf, Wat]
  · rcases d with _ | d <;> simp [Iroom, InputA.candOf, Wat, World.ren]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat]
  · simp [answerOfA, qRef, fsemA, Tm.eval, Wat, World.ren]

end Cascade.Reference.Tokens.Relabelling
