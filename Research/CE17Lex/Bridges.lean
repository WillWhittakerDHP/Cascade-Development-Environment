import Cascade.Language.Sandwich
import Cascade.Language.LeafClaims
import Cascade.Language.Horn
import Cascade.Language.ImplicationExamples
import Combined.Public
import Combined.Op
import Ops

/-! CE-17 lexicographer-1: bridges between restated declarations (release 1.0.1). -/

namespace CE17Lex.Bridges
open Cascade.Language Cascade.Language.Completions Form Form.Pres

/-! ## Sandwich / Routes against Form.Pres -/

/-- `ans_of_ans_bot` and `Form.Pres.bot_ans` have one statement. -/
example : type_of% @ans_of_ans_bot = type_of% @Form.Pres.bot_ans := rfl

/-- `ans_of_ans_bot` follows from `ans_of_ans_bot_struct` by dropping `hr`. -/
example {P : Pres} {G : Comp} (hs : P.struct = true) (hr : P.resolved = true) (hG : P.Completes G)
    {S T : List ℕ} {ℓ : ℕ} (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ :=
  ans_of_ans_bot_struct hs hG h

/-- `possNo_iff_of_hom` is `Form.Pres.possNo_iff` with its right side rewritten by `ans_iff_sat`. -/
example {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) ↔
      ¬ Cascade.Language.sat (compInterp P P.bot) Assign.empty (routeFml S T ℓ) := by
  rw [← ans_iff_sat (P.bot_completes hr)]
  exact P.possNo_iff hs hr S T ℓ

/-- `ans_top_of_hom` is `Form.Pres.ans_top` with an extra, unused hypothesis. -/
example {P : Pres} {G : Comp} (hG : P.Completes G) (_htop : P.Completes P.top) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ :=
  P.ans_top hG h

/-- `possYes_iff_of_hom` follows from `Form.Pres.possYes_iff` and `ans_iff_sat`. -/
example (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔
      Cascade.Language.sat (compInterp P P.top) Assign.empty (routeFml S T ℓ) := by
  rw [← ans_iff_sat (P.top_completes h1 h2), P.possYes_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩

/-! ## Implication closure is Rule closure on one-premise rules -/

variable {σ : Signature} {E : Type}

def toRule (i : Implication σ E) : Rule σ E := ⟨[i.prem], i.concl⟩

theorem closed_iff (K : Set (Implication σ E)) (X : σ.rel → List E → Prop) :
    Implication.Closed K X ↔ Rule.Closed (toRule '' K) X := by
  constructor
  · rintro h _ ⟨i, hi, rfl⟩ hp
    exact h i hi (hp i.prem (by simp [toRule]))
  · intro h i hi hp
    exact h (toRule i) ⟨i, hi, rfl⟩ (by intro p hpm; simp [toRule] at hpm; subst hpm; exact hp)

theorem closure_eq (K : Set (Implication σ E)) (lo : σ.rel → List E → Prop) :
    Implication.closure K lo = Rule.closure (toRule '' K) lo := by
  funext r es
  simp only [Implication.closure, Rule.closure, closed_iff]

theorem family_eq (base : Interp σ E) (lo up : σ.rel → List E → Prop) (K : Set (Implication σ E)) :
    Implication.family base lo up K = Rule.family base lo up (toRule '' K) := by
  ext J
  simp only [Implication.family, Rule.family, Set.mem_setOf_eq, closed_iff]

/-! ## Example-local identities -/

example : Cascade.Language.Examples.Implication.OneSided.V =
    Cascade.Language.Examples.Implication.Crossing.V := rfl
example : Cascade.Language.Boundary.sig = Cascade.Language.Examples.Implication.sig := rfl
example : Ops.gG = Combined.gG' := rfl
example : Ops.sizeSel = fun O V => Reduce.choosePlan O V := rfl

end CE17Lex.Bridges
