import Cascade.Extension
import Prep.Request

/-!
# An extension vocabulary is an interpretation of the slots of a request

Formulas with extension atoms are request formulas whose slot names are positions in the vocabulary table (`toRequest`,
`toRequest_bijective`).  The table interprets the slots (`interp`) and compiles them (`compile`), and every compilation
is exact (`fsem_compile_iff`).  So every request formula elaborates exactly (`fsem_elabR_compile_iff`), and the
meaning, the elaboration and the answers of extended questions are those of requests (`rsem_toRequest_iff`,
`elabR_toRequest`, `rSemanticAnswer_toRequest`).  Hence `Cascade.elab_correct` is a case of `Prep.elabR_correct`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Supply.ExtensionVocabulary
open Cascade Prep

/-- An extension atom becomes the slot named by its position. -/
def toRequest : XFml → RFml
  | .base φ => .base φ
  | .ext i args => .slot i args
  | .not p => .not (toRequest p)
  | .and p q => .and (toRequest p) (toRequest q)
  | .or p q => .or (toRequest p) (toRequest q)
  | .allQ κ p => .allQ (toRequest κ) (toRequest p)
  | .someQ κ p => .someQ (toRequest κ) (toRequest p)

theorem toRequest_bijective : Function.Bijective toRequest := by
  constructor
  · intro x
    induction x <;> intro y h <;> cases y <;> simp_all [toRequest] <;> grind
  · intro r
    induction r with
    | base φ => exact ⟨.base φ, rfl⟩
    | slot i args => exact ⟨.ext i args, rfl⟩
    | not p hp => obtain ⟨x, rfl⟩ := hp; exact ⟨.not x, rfl⟩
    | and p q hp hq => obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq; exact ⟨.and x y, rfl⟩
    | or p q hp hq => obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq; exact ⟨.or x y, rfl⟩
    | allQ p q hp hq => obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq; exact ⟨.allQ x y, rfl⟩
    | someQ p q hp hq => obtain ⟨x, rfl⟩ := hp; obtain ⟨y, rfl⟩ := hq; exact ⟨.someQ x y, rfl⟩

variable (V : List Vocab)

/-- A slot means what the item at its position means, and is false where the table has no item. -/
def interp : SlotInterp := fun i I W args => match V[i]? with
  | some v => v.Sem I W args
  | none => False

/-- A slot compiles to the translation of the item at its position. -/
def compile (I : Input) (i : ℕ) (args : List Tm) : Fml := match V[i]? with
  | some v => v.translate I args
  | none => .ff

theorem fsem_compile_iff (I : Input) (W : World) (L : List Law) (env : List ℕ) (i : ℕ) (args : List Tm) :
    fsem I W L env (compile V I i args) ↔ interp V i I W (args.map (Tm.eval env)) := by
  unfold compile interp
  split
  · next v _ => exact v.correct I W L env args
  · rw [fsem]

theorem fsem_elabR_compile_iff (I : Input) (W : World) (L : List Law) (r : RFml) (env : List ℕ) :
    fsem I W L env (elabR (compile V I) r) ↔ rsem (interp V) I W L env r :=
  elabR_correct _ _ I W L r (fun _ _ _ => fsem_compile_iff V I W L _ _ _) env

theorem elabR_toRequest (I : Input) (x : XFml) : elabR (compile V I) (toRequest x) = elabX V I x := by
  induction x <;> simp_all [toRequest, elabR, elabX, compile]; rfl

theorem rsem_toRequest_iff (I : Input) (W : World) (L : List Law) (x : XFml) (env : List ℕ) :
    rsem (interp V) I W L env (toRequest x) ↔ xsem V I W L env x := by
  induction x generalizing env <;> simp_all [toRequest, rsem, xsem, interp]; rfl

theorem rAnswerOf_toRequest (I : Input) (q : XQuestion) (W : World) :
    rAnswerOf (interp V) I ⟨toRequest q.presup, toRequest q.body⟩ W = xAnswerOf V I q W := by
  have h₁ := rsem_toRequest_iff V I W I.laws q.presup []
  have h₂ := rsem_toRequest_iff V I W I.laws q.body []
  unfold rAnswerOf xAnswerOf
  split_ifs <;> simp_all

theorem rSemanticAnswer_toRequest (I : Input) (q : XQuestion) :
    rSemanticAnswer (interp V) I ⟨toRequest q.presup, toRequest q.body⟩ = xSemanticAnswer V I q := by
  have h (a : Ans) : RPossible (interp V) I ⟨toRequest q.presup, toRequest q.body⟩ a ↔
      ∃ W, Admissible I W ∧ xAnswerOf V I q W = a := by
    simp only [RPossible, ← rAnswerOf_toRequest]
  unfold rSemanticAnswer xSemanticAnswer
  congr 2 <;> exact decide_eq_decide.2 (h _)

end Cascade.Inquiry.Supply.ExtensionVocabulary
