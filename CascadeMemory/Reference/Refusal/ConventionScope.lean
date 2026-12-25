import Cascade.Answer.Polar
import CascadeMemory.Reference.Refusal.Guards

/-!
# Conventions for out-of-scope inputs

The semantics reads an undeclared description as one that can only denote nothing.  Declaring such a description
changes no admitted interpretation and no verdict when the input has one candidate list for each description, and
question, constraints and laws have no quantifier (`declareNothing_answer`); with a quantifier it can
(`Evaluator.DescriptionWitnesses`).  A call of an unsupplied law is read as false, so what follows for a
question or constraint depends on where the call stands: under a negation the question is determined
*yes* and the constraint excludes nothing (`negated_absent_law`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Refusal
open Cascade.Reference.Tokens (Wat adm_Wat)
open Cascade.Examples.Supplied (Ione)
open Cascade.Answer (hasQ)

theorem fsemA_nDesc {A : Atoms} {n m : ℕ} {W : World} :
    ∀ (L : List Law) (_ : ∀ lw ∈ L, hasQ lw.body = false) (env : List ℕ) (φ : Fml), hasQ φ = false →
      (fsemA A n W L env φ ↔ fsemA A m W L env φ)
  | L, hL, env, .not p, h => by rw [fsemA, fsemA, fsemA_nDesc L hL env p (by simpa [hasQ] using h)]
  | L, hL, env, .and p q, h => by
    have h := Bool.or_eq_false_iff.1 h
    rw [fsemA, fsemA, fsemA_nDesc L hL env p h.1, fsemA_nDesc L hL env q h.2]
  | L, hL, env, .or p q, h => by
    have h := Bool.or_eq_false_iff.1 h
    rw [fsemA, fsemA, fsemA_nDesc L hL env p h.1, fsemA_nDesc L hL env q h.2]
  | L, hL, env, .law i args, _ => by
    rw [fsemA, fsemA]
    split
    · rename_i lw h
      have := (List.getElem?_eq_some_iff.mp h).1
      exact fsemA_nDesc _ (fun l hl => hL l (List.mem_of_mem_take hl)) _ _ (hL lw (List.mem_of_getElem? h))
    · rfl
  | _, _, _, .tt, _ | _, _, _, .ff, _ | _, _, _, .denotes _, _ | _, _, _, .exists_ _, _ | _, _, _, .refIs _ _, _
  | _, _, _, .coref _ _, _ | _, _, _, .attrIs _ _ _, _ | _, _, _, .constituent _ _, _ | _, _, _, .member _ _, _
  | _, _, _, .inComponent _ _ _, _ | _, _, _, .reaches _ _ _, _ => by rw [fsemA, fsemA]
termination_by L _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- One more description, whose only candidate is nothing. -/
def declareNothing (I : InputA) : InputA := { I with nDesc := I.nDesc + 1, cands := I.cands ++ [[none]] }

theorem declareNothing_answer {A : Atoms} {I : InputA} {q : Question} (hn : I.cands.length = I.nDesc)
    (hc : ∀ c ∈ I.constraints, hasQ c = false) (hl : ∀ lw ∈ I.laws, hasQ lw.body = false)
    (hp : hasQ q.presup = false) (hb : hasQ q.body = false) :
    (∀ W, AdmissibleA A (declareNothing I) W ↔ AdmissibleA A I W) ∧
      semanticAnswerA A (declareNothing I) q = semanticAnswerA A I q := by
  have hcand : ∀ d, (declareNothing I).candOf d = I.candOf d := fun d => by
    rcases lt_trichotomy d I.nDesc with h | rfl | h
    · simp [InputA.candOf, declareNothing, h, h.trans (Nat.lt_succ_self _), List.getD, hn]
    · simp [InputA.candOf, declareNothing, List.getD, ← hn]
    · simp [InputA.candOf, declareNothing, h.not_gt, show ¬ d < I.nDesc + 1 by omega]
  have hs : ∀ W φ, hasQ φ = false → (fsemA A (declareNothing I).nDesc W I.laws [] φ ↔ fsemA A I.nDesc W I.laws [] φ) :=
    fun W φ => fsemA_nDesc _ hl _ φ
  have hW : ∀ W, AdmissibleA A (declareNothing I) W ↔ AdmissibleA A I W := fun W => by
    refine ⟨fun h => ⟨fun d => hcand d ▸ h.dom d, fun d b hd => h.exist d b (hd.trans (Nat.lt_succ_self _)),
      fun c hc' => (hs W c (hc c hc')).1 (h.cons c hc'), h.rep⟩,
      fun h => ⟨fun d => hcand d ▸ h.dom d, fun d b _ hb' => ?_,
      fun c hc' => (hs W c (hc c hc')).2 (h.cons c hc'), h.rep⟩⟩
    by_cases hd : d < I.nDesc
    · exact h.exist d b hd hb'
    · simpa [InputA.candOf, hd, hb'] using h.dom d
  refine ⟨hW, ?_⟩
  have ha : ∀ W, answerOfA A (declareNothing I) q W = answerOfA A I q W := fun W => by
    have h1 : _ = _ := propext (hs W _ hp)
    have h2 : _ = _ := propext (hs W _ hb)
    unfold answerOfA
    rw [show (declareNothing I).laws = I.laws from rfl, h1, h2]
  have hq : PossibleAnsA A (declareNothing I) q = PossibleAnsA A I q :=
    funext fun a => propext (exists_congr fun W => by rw [hW, ha])
  unfold semanticAnswerA possSemA
  rw [hq]

theorem negated_absent_law (A : Atoms) :
    semanticAnswerA A Ione ⟨.tt, .not (.law 0 [])⟩ = .determined .yes ∧
      ∀ W, AdmissibleA A { Ione with constraints := [.not (.law 0 [])] } W ↔ AdmissibleA A Ione W := by
  constructor
  · rw [Examples.Supplied.verdict_of ⟨true, false, false⟩]; · rfl
    have h : ∀ W, answerOfA A Ione ⟨.tt, .not (.law 0 [])⟩ W = .yes := fun W => by simp [answerOfA, fsemA, Ione]
    rintro (_ | _ | _) <;> simp [Poss.has, PossibleAnsA, h]
    exact ⟨_, adm_Wat A 0⟩
  · exact fun W => ⟨fun h => ⟨h.dom, h.exist, by simp [Ione], h.rep⟩,
      fun h => ⟨h.dom, h.exist, by simp [fsemA, Ione], h.rep⟩⟩

end Cascade.Reference.Refusal
