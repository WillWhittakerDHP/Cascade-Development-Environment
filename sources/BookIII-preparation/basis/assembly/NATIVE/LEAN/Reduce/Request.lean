import Reduce.Prepare

/-!
# Reduce.Request — a request-level reduction: constant folding before needs are collected

`Prep.prepare` (and `prepareR`) report a need for **every** slot occurring in a request.  That is
a requirement of *this procedure*, not a proof that the answer depends on the slot: in
`tt ∨ slot n [t, u]` the answer is *yes* under every meaning of the slot.

`simpR` folds syntactic constants (`base tt`, `base ff`) through `not`, `and`, `or`. It gives no
slot a meaning and inspects no answer. `rsem_simpR`: for **every** slot interpretation σ the folded
request means what the given request means; hence (`rSemanticAnswer_simpR`) the two have the same
semantic answer under every σ, and a slot removed by folding is genuinely not needed for this
request. `prepareS` prepares the folded request; `prepareS_fidelity` states the result for the
*given* (unfolded) request. Folding is incomplete by design: it does not detect semantic invariance
(`slot ∨ ¬slot`), only syntactic constants.
-/

namespace Reduce
open Cascade Prep

def isTTR : RFml → Bool
  | .base .tt => true
  | _ => false

def isFFR : RFml → Bool
  | .base .ff => true
  | _ => false

/-- Constant folding of a request formula. -/
def simpR : RFml → RFml
  | .base φ => .base φ
  | .slot n args => .slot n args
  | .not p =>
    let p' := simpR p
    if isTTR p' then .base .ff else if isFFR p' then .base .tt else .not p'
  | .and p q =>
    let p' := simpR p
    let q' := simpR q
    if isFFR p' || isFFR q' then .base .ff else if isTTR p' then q' else if isTTR q' then p'
    else .and p' q'
  | .or p q =>
    let p' := simpR p
    let q' := simpR q
    if isTTR p' || isTTR q' then .base .tt else if isFFR p' then q' else if isFFR q' then p'
    else .or p' q'
  | .allQ κ p => .allQ (simpR κ) (simpR p)
  | .someQ κ p => .someQ (simpR κ) (simpR p)

theorem rsem_of_isTT (σ : SlotInterp) (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ r : RFml, isTTR r = true → (rsem σ I W L env r ↔ True)
  | .base .tt, _ => by simp only [rsem]; rw [fsem]
  | .base .ff, h => by simp [isTTR] at h
  | .base (.not _), h => by simp [isTTR] at h
  | .base (.and _ _), h => by simp [isTTR] at h
  | .base (.or _ _), h => by simp [isTTR] at h
  | .base (.denotes _), h => by simp [isTTR] at h
  | .base (.exists_ _), h => by simp [isTTR] at h
  | .base (.refIs _ _), h => by simp [isTTR] at h
  | .base (.coref _ _), h => by simp [isTTR] at h
  | .base (.attrIs _ _ _), h => by simp [isTTR] at h
  | .base (.constituent _ _), h => by simp [isTTR] at h
  | .base (.member _ _), h => by simp [isTTR] at h
  | .base (.inComponent _ _ _), h => by simp [isTTR] at h
  | .base (.reaches _ _ _), h => by simp [isTTR] at h
  | .base (.law _ _), h => by simp [isTTR] at h
  | .base (.allQ _ _), h => by simp [isTTR] at h
  | .base (.someQ _ _), h => by simp [isTTR] at h
  | .slot _ _, h => by simp [isTTR] at h
  | .not _, h => by simp [isTTR] at h
  | .and _ _, h => by simp [isTTR] at h
  | .or _ _, h => by simp [isTTR] at h
  | .allQ _ _, h => by simp [isTTR] at h
  | .someQ _ _, h => by simp [isTTR] at h

theorem rsem_of_isFF (σ : SlotInterp) (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ r : RFml, isFFR r = true → (rsem σ I W L env r ↔ False)
  | .base .ff, _ => by simp only [rsem]; rw [fsem]
  | .base .tt, h => by simp [isFFR] at h
  | .base (.not _), h => by simp [isFFR] at h
  | .base (.and _ _), h => by simp [isFFR] at h
  | .base (.or _ _), h => by simp [isFFR] at h
  | .base (.denotes _), h => by simp [isFFR] at h
  | .base (.exists_ _), h => by simp [isFFR] at h
  | .base (.refIs _ _), h => by simp [isFFR] at h
  | .base (.coref _ _), h => by simp [isFFR] at h
  | .base (.attrIs _ _ _), h => by simp [isFFR] at h
  | .base (.constituent _ _), h => by simp [isFFR] at h
  | .base (.member _ _), h => by simp [isFFR] at h
  | .base (.inComponent _ _ _), h => by simp [isFFR] at h
  | .base (.reaches _ _ _), h => by simp [isFFR] at h
  | .base (.law _ _), h => by simp [isFFR] at h
  | .base (.allQ _ _), h => by simp [isFFR] at h
  | .base (.someQ _ _), h => by simp [isFFR] at h
  | .slot _ _, h => by simp [isFFR] at h
  | .not _, h => by simp [isFFR] at h
  | .and _ _, h => by simp [isFFR] at h
  | .or _ _, h => by simp [isFFR] at h
  | .allQ _ _, h => by simp [isFFR] at h
  | .someQ _ _, h => by simp [isFFR] at h

/-- **Folding preserves meaning under every slot interpretation.** -/
theorem rsem_simpR (σ : SlotInterp) (I : Input) (W : World) (L : List Law) :
    ∀ (r : RFml) (env : List Nat), rsem σ I W L env (simpR r) ↔ rsem σ I W L env r
  | .base φ, env => Iff.rfl
  | .slot n args, env => Iff.rfl
  | .not p, env => by
    have ih := rsem_simpR σ I W L p env
    simp only [simpR]
    by_cases h1 : isTTR (simpR p) = true
    · rw [if_pos h1]
      have := rsem_of_isTT σ I W L env _ h1
      simp only [rsem]; rw [fsem]; rw [← ih, this]; simp
    · rw [if_neg h1]
      by_cases h2 : isFFR (simpR p) = true
      · rw [if_pos h2]
        have := rsem_of_isFF σ I W L env _ h2
        simp only [rsem]; rw [fsem]; rw [← ih, this]; simp
      · rw [if_neg h2]; simp only [rsem]; rw [ih]
  | .and p q, env => by
    have ihp := rsem_simpR σ I W L p env
    have ihq := rsem_simpR σ I W L q env
    simp only [simpR]
    by_cases h1 : (isFFR (simpR p) || isFFR (simpR q)) = true
    · rw [if_pos h1]
      simp only [rsem]; rw [fsem]
      have h1' : isFFR (simpR p) = true ∨ isFFR (simpR q) = true := by simpa using h1
      rcases h1' with h | h
      · have := rsem_of_isFF σ I W L env _ h; rw [← ihp, this]; simp
      · have := rsem_of_isFF σ I W L env _ h; rw [← ihq, this]; simp
    · rw [if_neg h1]
      by_cases h2 : isTTR (simpR p) = true
      · rw [if_pos h2]
        have := rsem_of_isTT σ I W L env _ h2
        simp only [rsem]; rw [← ihp, ← ihq, this]; simp
      · rw [if_neg h2]
        by_cases h3 : isTTR (simpR q) = true
        · rw [if_pos h3]
          have := rsem_of_isTT σ I W L env _ h3
          simp only [rsem]; rw [← ihp, ← ihq, this]; simp
        · rw [if_neg h3]; simp only [rsem]; rw [ihp, ihq]
  | .or p q, env => by
    have ihp := rsem_simpR σ I W L p env
    have ihq := rsem_simpR σ I W L q env
    simp only [simpR]
    by_cases h1 : (isTTR (simpR p) || isTTR (simpR q)) = true
    · rw [if_pos h1]
      simp only [rsem]; rw [fsem]
      have h1' : isTTR (simpR p) = true ∨ isTTR (simpR q) = true := by simpa using h1
      rcases h1' with h | h
      · have := rsem_of_isTT σ I W L env _ h; rw [← ihp, this]; simp
      · have := rsem_of_isTT σ I W L env _ h; rw [← ihq, this]; simp
    · rw [if_neg h1]
      by_cases h2 : isFFR (simpR p) = true
      · rw [if_pos h2]
        have := rsem_of_isFF σ I W L env _ h2
        simp only [rsem]; rw [← ihp, ← ihq, this]; simp
      · rw [if_neg h2]
        by_cases h3 : isFFR (simpR q) = true
        · rw [if_pos h3]
          have := rsem_of_isFF σ I W L env _ h3
          simp only [rsem]; rw [← ihp, ← ihq, this]; simp
        · rw [if_neg h3]; simp only [rsem]; rw [ihp, ihq]
  | .allQ κ p, env => by
    simp only [simpR, rsem]
    exact forall_congr' (fun x => imp_congr_right (fun _ =>
      imp_congr (rsem_simpR σ I W L κ _) (rsem_simpR σ I W L p _)))
  | .someQ κ p, env => by
    simp only [simpR, rsem]
    exact exists_congr (fun x => and_congr_right (fun _ =>
      and_congr (rsem_simpR σ I W L κ _) (rsem_simpR σ I W L p _)))

def simpRequest (r : Request) : Request := ⟨simpR r.presup, simpR r.body⟩

theorem rAnswerOf_simp (σ : SlotInterp) (I : Input) (r : Request) (W : World) :
    rAnswerOf σ I (simpRequest r) W = rAnswerOf σ I r W := by
  unfold rAnswerOf simpRequest
  have e1 := rsem_simpR σ I W I.laws r.presup []
  have e2 := rsem_simpR σ I W I.laws r.body []
  by_cases a : rsem σ I W I.laws [] r.presup <;> by_cases b : rsem σ I W I.laws [] r.body <;>
    simp [a, b, e1, e2]

open Classical in
/-- Same semantic answer under **every** slot interpretation. -/
theorem rSemanticAnswer_simpR (σ : SlotInterp) (I : Input) (r : Request) :
    rSemanticAnswer σ I (simpRequest r) = rSemanticAnswer σ I r := by
  have key : ∀ a, RPossible σ I (simpRequest r) a ↔ RPossible σ I r a := fun a => by
    unfold RPossible; simp only [rAnswerOf_simp]
  unfold rSemanticAnswer
  rw [decide_eq_decide.mpr (key .yes), decide_eq_decide.mpr (key .no),
    decide_eq_decide.mpr (key .inapplicable)]

/-- Reduced preparation of the folded request. -/
def prepareS (S : Catalogue) (I : Input) (r : Request) (B : Nat) : RResult :=
  prepareR S I (simpRequest r) B

/-- **Fidelity for the given request**, although its folded form is what is prepared. -/
theorem prepareS_fidelity {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question}
    {C : Nat} (h : prepareS S I r B = .ready q C) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    semanticAnswer I q = rSemanticAnswer σ I r := by
  rw [prepareR_fidelity h σ hσ, rSemanticAnswer_simpR]

theorem prepareS_then_run {S : Catalogue} {I : Input} {r : Request} {B : Nat} {q : Question}
    {C : Nat} (h : prepareS S I r B = .ready q C) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Reference.run I (.polar q) none = .verdict (rSemanticAnswer σ I r) := by
  rw [prepareR_then_run h σ hσ, rSemanticAnswer_simpR]

end Reduce
