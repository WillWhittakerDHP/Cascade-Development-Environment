import Cascade.Invariance
import CascadeMemory.Reference.Placement.ConservativeClause

/-!
# Conditions that have no bearer

`exists_ b` reads one Boolean of the interpretation, and for a token `b` that is no candidate and that nothing else
tests, that Boolean is free.  Any conditions can be recorded there without changing admissibility or the answer of a
question that does not test the tokens, whether or not anything denotes (`conditions_free`).  A shadow description of a
token that carries the condition (`Cascade.reify`) is seen by the quantifiers over descriptions (`shadow_seen`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.BearerFreeConditions
open Cascade Cascade.Reference

/-- `W` with condition `i` recorded as the existence flag of the token `off + i`.  The token stands for the condition,
not for something that has it. -/
def withConditions (off : ℕ) (c : ℕ → Bool) (W : World) : World :=
  { W with ex := fun b => if off ≤ b then c (b - off) else W.ex b }

theorem conditions_free {A : Atoms} {I : InputA} {q : Question} {W : World} {off : ℕ} (c : ℕ → Bool)
    (hcand : ∀ d b, some b ∈ I.candOf d → b < off) (hq : ∀ b ∈ Placement.tested I q, b < off) (h : AdmissibleA A I W) :
    AdmissibleA A I (withConditions off c W) ∧ answerOfA A I q (withConditions off c W) = answerOfA A I q W ∧
      ∀ i, fsemA A I.nDesc (withConditions off c W) I.laws [] (.exists_ (off + i)) ↔ c i = true := by
  have := Placement.admissibleA_setEx (q := q) (ex := (withConditions off c W).ex)
    (fun d b hb => by
      simp [withConditions, (hcand d b (hb ▸ h.dom d)).not_ge, Placement.EffectivePlacement.ref_ex h.dom h.exist hb])
    (fun b hb => by simp [withConditions, (hq b hb).not_ge]) h
  exact ⟨this.1, this.2, fun i => by simp [fsemA, withConditions]⟩

theorem shadow_seen (A : Atoms) :
    let W : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
    let φ : Fml := .someQ .tt (.denotes (.v 0))
    ¬ fsemA A 1 W [] [] φ ∧ fsemA A 2 (reify 1 0 1 (fun _ => true) W) [] [] φ := by
  refine ⟨by simp [fsemA], ?_⟩
  simp only [fsemA, Tm.eval, true_and]
  exact ⟨1, by decide, by simp [reify]⟩

end Cascade.Reference.Kinds.BearerFreeConditions
