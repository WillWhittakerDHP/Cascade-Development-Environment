import Mathlib

/-!
# Three answers, the pair code, Kleene compositionality, complement tokens (B015, Part A)

`Ans` = yes | no | inap with gap-fixing negation `neg`. The pair code
`code a = (a = yes, a = no)` records the two tests "yes now" and "yes after negation".
`collapse a = (a = yes)` keeps only the first.

* A1: `code` is injective with image `Bool × Bool \ {(true,true)}`, and turns `neg` into `Prod.swap`;
  `collapse` does not commute with `neg`.
* A2: strong and weak Kleene `∧`, `∨` are computed on codes by Boolean formulas; hence the code of
  any formula's value is computed from the codes of its atoms (`code_eval`), while the collapse is not
  (`collapse_not_compositional`). Boundary: on negation-free formulas, strong Kleene IS collapse-
  compositional (`collapse_eval_strong_negFree`); weak Kleene is not even there.
* A3: gated classical formulas; weak Kleene is exactly "one gate for the whole formula"
  (`eval_weak_eq_gate`).
* A4: complement tokens; the Horn nogood `¬(R̄ ∧ S̄)` says "strong Kleene disjunction is not false",
  and coincides with `R ∨ S` exactly on bivalent pairs. An edit preserves that coincidence for all
  bivalent inputs iff it maps bivalent pairs to bivalent pairs (`edit_preserves_convention_iff`).
-/

namespace CascadeResearch.B015.GapCode

inductive Ans
  | yes
  | no
  | inap
  deriving DecidableEq, Repr

open Ans

/-- Gap-fixing (choice) negation. -/
def neg : Ans → Ans
  | yes => no
  | no => yes
  | inap => inap

/-- The pair code: ("yes now", "yes after negation"). -/
def code (a : Ans) : Bool × Bool := (decide (a = yes), decide (a = no))

/-- The one-test collapse. -/
def collapse (a : Ans) : Bool := decide (a = yes)

/-! ## A1 -/

theorem code_injective : Function.Injective code := by
  intro a b h; cases a <;> cases b <;> simp_all [code]

theorem code_ne_tt (a : Ans) : code a ≠ (true, true) := by cases a <;> simp [code]

theorem range_code : Set.range code = {p : Bool × Bool | p ≠ (true, true)} := by
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩; exact code_ne_tt a
  · intro h
    obtain ⟨x, y⟩ := p
    cases x <;> cases y
    · exact ⟨inap, rfl⟩
    · exact ⟨no, rfl⟩
    · exact ⟨yes, rfl⟩
    · exact absurd rfl h

theorem code_neg (a : Ans) : code (neg a) = (code a).swap := by cases a <;> rfl

theorem neg_neg (a : Ans) : neg (neg a) = a := by cases a <;> rfl

/-- `collapse` does not commute with `neg`: no Boolean operation on collapses computes the
collapse of the negation (`no` and `inap` collapse alike, their negations do not). -/
theorem collapse_not_commute_neg :
    ¬ ∃ g : Bool → Bool, ∀ a, collapse (neg a) = g (collapse a) := by
  rintro ⟨g, hg⟩
  have h1 := hg no
  have h2 := hg inap
  simp [collapse, neg] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ## A2: Kleene connectives -/

def sAnd : Ans → Ans → Ans
  | no, _ => no
  | _, no => no
  | yes, yes => yes
  | _, _ => inap

def sOr : Ans → Ans → Ans
  | yes, _ => yes
  | _, yes => yes
  | no, no => no
  | _, _ => inap

def wAnd : Ans → Ans → Ans
  | inap, _ => inap
  | _, inap => inap
  | yes, yes => yes
  | _, _ => no

def wOr : Ans → Ans → Ans
  | inap, _ => inap
  | _, inap => inap
  | no, no => no
  | _, _ => yes

/-- "defined" bit of a code: at least one token. -/
def dfd (p : Bool × Bool) : Bool := p.1 || p.2

theorem code_sAnd (a b : Ans) :
    code (sAnd a b) = ((code a).1 && (code b).1, (code a).2 || (code b).2) := by
  cases a <;> cases b <;> rfl

theorem code_sOr (a b : Ans) :
    code (sOr a b) = ((code a).1 || (code b).1, (code a).2 && (code b).2) := by
  cases a <;> cases b <;> rfl

/-- Weak Kleene: the strong formula, gated by both codes being defined. -/
theorem code_wAnd (a b : Ans) :
    code (wAnd a b) = ((code a).1 && (code b).1,
      ((code a).2 || (code b).2) && dfd (code a) && dfd (code b)) := by
  cases a <;> cases b <;> rfl

theorem code_wOr (a b : Ans) :
    code (wOr a b) = (((code a).1 || (code b).1) && dfd (code a) && dfd (code b),
      (code a).2 && (code b).2) := by
  cases a <;> cases b <;> rfl

/-- Formulas over atoms `ι` with negation, conjunction, disjunction. -/
inductive Fml (ι : Type*)
  | atom : ι → Fml ι
  | neg : Fml ι → Fml ι
  | and : Fml ι → Fml ι → Fml ι
  | or : Fml ι → Fml ι → Fml ι

inductive Scheme
  | strong
  | weak
  deriving DecidableEq

def Scheme.and : Scheme → Ans → Ans → Ans
  | .strong => sAnd
  | .weak => wAnd

def Scheme.or : Scheme → Ans → Ans → Ans
  | .strong => sOr
  | .weak => wOr

variable {ι : Type*}

def eval (k : Scheme) (v : ι → Ans) : Fml ι → Ans
  | .atom i => v i
  | .neg φ => neg (eval k v φ)
  | .and φ ψ => k.and (eval k v φ) (eval k v ψ)
  | .or φ ψ => k.or (eval k v φ) (eval k v ψ)

/-- Boolean pair formulas on codes. -/
def codeAnd : Scheme → Bool × Bool → Bool × Bool → Bool × Bool
  | .strong, p, q => (p.1 && q.1, p.2 || q.2)
  | .weak, p, q => (p.1 && q.1, (p.2 || q.2) && dfd p && dfd q)

def codeOr : Scheme → Bool × Bool → Bool × Bool → Bool × Bool
  | .strong, p, q => (p.1 || q.1, p.2 && q.2)
  | .weak, p, q => ((p.1 || q.1) && dfd p && dfd q, p.2 && q.2)

/-- Evaluation directly on codes, by Boolean operations only. -/
def codeEval (k : Scheme) (c : ι → Bool × Bool) : Fml ι → Bool × Bool
  | .atom i => c i
  | .neg φ => (codeEval k c φ).swap
  | .and φ ψ => codeAnd k (codeEval k c φ) (codeEval k c ψ)
  | .or φ ψ => codeOr k (codeEval k c φ) (codeEval k c ψ)

/-- Compositionality of the code: the code of a formula's value is the Boolean code-evaluation
on the codes of its atoms. -/
theorem code_eval (k : Scheme) (v : ι → Ans) (φ : Fml ι) :
    code (eval k v φ) = codeEval k (code ∘ v) φ := by
  induction φ with
  | atom i => rfl
  | neg φ ih => simp [eval, codeEval, code_neg, ih]
  | and φ ψ ih1 ih2 =>
    cases k
    · simp [eval, codeEval, Scheme.and, codeAnd, code_sAnd, ih1, ih2]
    · simp [eval, codeEval, Scheme.and, codeAnd, code_wAnd, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    cases k
    · simp [eval, codeEval, Scheme.or, codeOr, code_sOr, ih1, ih2]
    · simp [eval, codeEval, Scheme.or, codeOr, code_wOr, ih1, ih2]

/-- Hence equal atom codes give equal formula codes. -/
theorem code_eval_congr (k : Scheme) (v v' : ι → Ans) (h : code ∘ v = code ∘ v') (φ : Fml ι) :
    code (eval k v φ) = code (eval k v' φ) := by
  rw [code_eval, code_eval, h]

/-- The collapse is not compositional, under either scheme: two valuations with the same atom
collapses (`no` vs `inap`) give `¬p` different collapses. -/
theorem collapse_not_compositional (k : Scheme) :
    ∃ (φ : Fml Unit) (v v' : Unit → Ans), collapse ∘ v = collapse ∘ v' ∧
      collapse (eval k v φ) ≠ collapse (eval k v' φ) :=
  ⟨.neg (.atom ()), fun _ => no, fun _ => inap, by funext; rfl, by cases k <;> decide⟩

/-! Boundary: negation-free formulas. -/

def NegFree : Fml ι → Prop
  | .atom _ => True
  | .neg _ => False
  | .and φ ψ => NegFree φ ∧ NegFree ψ
  | .or φ ψ => NegFree φ ∧ NegFree ψ

/-- Classical Boolean evaluation. -/
def bEval (c : ι → Bool) : Fml ι → Bool
  | .atom i => c i
  | .neg φ => !(bEval c φ)
  | .and φ ψ => bEval c φ && bEval c ψ
  | .or φ ψ => bEval c φ || bEval c ψ

/-- On negation-free formulas, strong Kleene IS collapse-compositional: the collapse of the value
is the classical evaluation of the atom collapses. So the failure for strong Kleene is caused by
negation exactly. -/
theorem collapse_eval_strong_negFree (v : ι → Ans) (φ : Fml ι) (hφ : NegFree φ) :
    collapse (eval .strong v φ) = bEval (collapse ∘ v) φ := by
  induction φ with
  | atom i => rfl
  | neg φ _ => exact hφ.elim
  | and φ ψ ih1 ih2 =>
    rw [eval, bEval, ← ih1 hφ.1, ← ih2 hφ.2]
    generalize eval .strong v φ = a; generalize eval .strong v ψ = b
    cases a <;> cases b <;> rfl
  | or φ ψ ih1 ih2 =>
    rw [eval, bEval, ← ih1 hφ.1, ← ih2 hφ.2]
    generalize eval .strong v φ = a; generalize eval .strong v ψ = b
    cases a <;> cases b <;> rfl

/-- Weak Kleene fails collapse-compositionality even without negation: `yes ∨ no` vs `yes ∨ inap`. -/
theorem collapse_not_compositional_weak_negFree :
    ∃ (φ : Fml Bool) (v v' : Bool → Ans), NegFree φ ∧ collapse ∘ v = collapse ∘ v' ∧
      collapse (eval .weak v φ) ≠ collapse (eval .weak v' φ) := by
  refine ⟨.or (.atom true) (.atom false), fun b => if b then yes else no,
    fun b => if b then yes else inap, ⟨trivial, trivial⟩, ?_, by decide⟩
  funext b; cases b <;> rfl

/-! ## A3: gated native formulas -/

/-- A classical verdict `φ` under a separately supplied presupposition `π`. -/
def gate (π φ : Bool) : Ans := if π then (if φ then yes else no) else inap

theorem code_gate (π φ : Bool) : code (gate π φ) = (π && φ, π && !φ) := by
  cases π <;> cases φ <;> rfl

theorem gate_not (π φ : Bool) : gate π (!φ) = neg (gate π φ) := by
  cases π <;> cases φ <;> rfl

theorem gate_and (π₁ φ₁ π₂ φ₂ : Bool) :
    gate (π₁ && π₂) (φ₁ && φ₂) = wAnd (gate π₁ φ₁) (gate π₂ φ₂) := by
  cases π₁ <;> cases φ₁ <;> cases π₂ <;> cases φ₂ <;> rfl

theorem gate_or (π₁ φ₁ π₂ φ₂ : Bool) :
    gate (π₁ && π₂) (φ₁ || φ₂) = wOr (gate π₁ φ₁) (gate π₂ φ₂) := by
  cases π₁ <;> cases φ₁ <;> cases π₂ <;> cases φ₂ <;> rfl

/-- Pointwise version over worlds. -/
theorem gate_and_worlds {W : Type*} (π₁ φ₁ π₂ φ₂ : W → Bool) (w : W) :
    gate (π₁ w && π₂ w) (φ₁ w && φ₂ w) = wAnd (gate (π₁ w) (φ₁ w)) (gate (π₂ w) (φ₂ w)) :=
  gate_and _ _ _ _

/-- Every answer is a gated verdict. -/
theorem gate_surjective (a : Ans) : ∃ π φ, gate π φ = a := by
  cases a
  · exact ⟨true, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨false, false, rfl⟩

/-- All atoms of the formula are defined under `v`. -/
def allDefined (v : ι → Ans) : Fml ι → Bool
  | .atom i => decide (v i ≠ inap)
  | .neg φ => allDefined v φ
  | .and φ ψ => allDefined v φ && allDefined v ψ
  | .or φ ψ => allDefined v φ && allDefined v ψ

/-- Weak Kleene is exactly one gate for the whole formula: its value is the classical evaluation
of the atoms' yes-tests, gated by "every atom is defined". -/
theorem eval_weak_eq_gate (v : ι → Ans) (φ : Fml ι) :
    eval .weak v φ = gate (allDefined v φ) (bEval (collapse ∘ v) φ) := by
  induction φ with
  | atom i => cases h : v i <;> simp [eval, allDefined, bEval, collapse, gate, h]
  | neg φ ih => rw [eval, ih, allDefined, bEval, gate_not]
  | and φ ψ ih1 ih2 => rw [eval, ih1, ih2, allDefined, bEval, gate_and]; rfl
  | or φ ψ ih1 ih2 => rw [eval, ih1, ih2, allDefined, bEval, gate_or]; rfl

/-- Strong Kleene is not one gate: `yes ∨ inap = yes`, while the whole-formula gate is closed. -/
theorem strong_not_one_gate :
    eval .strong (fun b : Bool => if b then yes else inap) (.or (.atom true) (.atom false)) ≠
      gate (allDefined (fun b : Bool => if b then yes else inap) (.or (.atom true) (.atom false)))
        (bEval (collapse ∘ fun b : Bool => if b then yes else inap)
          (.or (.atom true) (.atom false))) := by
  decide

/-! ## A4: complement tokens -/

/-- A token pair `(R, R̄)` is bivalent when exactly one token is on. -/
def Bivalent (p : Bool × Bool) : Prop := p.1 = !p.2

instance (p : Bool × Bool) : Decidable (Bivalent p) := by unfold Bivalent; infer_instance

theorem bivalent_code_iff (a : Ans) : Bivalent (code a) ↔ a ≠ inap := by
  cases a <;> simp [Bivalent, code]

/-- (i) On bivalent pairs, `R ∨ S ↔ ¬(R̄ ∧ S̄)`. -/
theorem or_iff_nogood_of_bivalent (p q : Bool × Bool) (hp : Bivalent p) (hq : Bivalent q) :
    (p.1 || q.1) = !(p.2 && q.2) := by
  obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := q
  simp only [Bivalent] at hp hq; subst hp hq
  cases y <;> cases y' <;> rfl

/-- (ii) On codes (pairs without `(true,true)`), the Horn nogood `¬(R̄ ∧ S̄)` says exactly that the
strong Kleene disjunction is not false. -/
theorem nogood_iff_sOr_ne_no (a b : Ans) :
    (!((code a).2 && (code b).2)) = true ↔ sOr a b ≠ no := by
  cases a <;> cases b <;> decide

/-- (ii') same, stated on raw token pairs in the image of `code`. -/
theorem nogood_iff_sOr_ne_no' (p q : Bool × Bool) (hp : p ≠ (true, true)) (hq : q ≠ (true, true)) :
    ∃ a b, code a = p ∧ code b = q ∧ ((!(p.2 && q.2)) = true ↔ sOr a b ≠ no) := by
  have hp' : p ∈ Set.range code := by rw [range_code]; exact hp
  have hq' : q ∈ Set.range code := by rw [range_code]; exact hq
  obtain ⟨a, rfl⟩ := hp'; obtain ⟨b, rfl⟩ := hq'
  exact ⟨a, b, rfl, rfl, nogood_iff_sOr_ne_no a b⟩

/-- Withdrawing the source of the `R` token sets it false; likewise for `R̄`. -/
def withdrawR (p : Bool × Bool) : Bool × Bool := (false, p.2)
def withdrawRbar (p : Bool × Bool) : Bool × Bool := (p.1, false)

theorem withdrawR_code_yes : withdrawR (code yes) = code inap := rfl

/-- Withdrawal keeps codes inside the image of `code` (never creates `(true,true)`). -/
theorem withdrawR_code (a : Ans) : withdrawR (code a) = code (if a = yes then inap else a) := by
  cases a <;> rfl

theorem withdrawRbar_code (a : Ans) : withdrawRbar (code a) = code (if a = no then inap else a) := by
  cases a <;> rfl

/-- (iii) Witness: after withdrawing `R`'s source from a `yes`, paired with `no`, the nogood holds
but `R ∨ S` fails. -/
theorem withdraw_breaks_convention :
    let p := withdrawR (code yes); let q := code no
    (!(p.2 && q.2)) = true ∧ (p.1 || q.1) = false := by
  decide

theorem withdrawR_not_preserves_bivalent : Bivalent (code yes) ∧ ¬ Bivalent (withdrawR (code yes)) := by
  decide

/-- An edit maps bivalent pairs to bivalent pairs. -/
def PreservesBivalent (e : Bool × Bool → Bool × Bool) : Prop := ∀ p, Bivalent p → Bivalent (e p)

/-- An edit preserves the convention `R ∨ S ↔ ¬(R̄ ∧ S̄)` on all bivalent inputs iff it maps
bivalent pairs to bivalent pairs. -/
theorem edit_preserves_convention_iff (e : Bool × Bool → Bool × Bool) :
    (∀ p q, Bivalent p → Bivalent q → ((e p).1 || (e q).1) = !((e p).2 && (e q).2)) ↔
      PreservesBivalent e := by
  constructor
  · intro h p hp
    have := h p p hp hp
    simpa [Bivalent] using this
  · intro h p q hp hq
    exact or_iff_nogood_of_bivalent _ _ (h p hp) (h q hq)

/-- Withdrawing `R`'s source does not preserve the convention. -/
theorem withdrawR_not_preservesConvention :
    ¬ ∀ p q, Bivalent p → Bivalent q →
      ((withdrawR p).1 || (withdrawR q).1) = !((withdrawR p).2 && (withdrawR q).2) := by
  rw [edit_preserves_convention_iff]
  intro h; exact withdrawR_not_preserves_bivalent.2 (h _ withdrawR_not_preserves_bivalent.1)

/-- Withdraw both tokens of an atom together. -/
def withdrawBoth (_ : Bool × Bool) : Bool × Bool := (false, false)

/-- Re-fill an empty pair from a supplied default verdict `d`. -/
def refill (d : Bool) (p : Bool × Bool) : Bool × Bool :=
  if p = (false, false) then (d, !d) else p

theorem refill_code (d : Bool) (a : Ans) :
    refill d (code a) = code (if a = inap then (if d then yes else no) else a) := by
  cases a <;> cases d <;> rfl

theorem withdrawBoth_not_preservesBivalent : ¬ PreservesBivalent withdrawBoth := by
  intro h; exact absurd (h (true, false) rfl) (by decide)

theorem refill_withdrawBoth_preserves (d : Bool) : PreservesBivalent (refill d ∘ withdrawBoth) := by
  intro p _; cases d <;> simp [Bivalent, refill, withdrawBoth]

theorem refill_withdrawR_preserves (d : Bool) : PreservesBivalent (refill d ∘ withdrawR) := by
  rintro ⟨x, y⟩ hp
  simp only [Bivalent] at hp; subst hp
  cases y <;> cases d <;> decide

theorem refill_withdrawRbar_preserves (d : Bool) : PreservesBivalent (refill d ∘ withdrawRbar) := by
  rintro ⟨x, y⟩ hp
  simp only [Bivalent] at hp; subst hp
  cases y <;> cases d <;> decide

/-- Withdrawal acting on the pair as a unit: replace the answer by a supplied bivalent one. -/
theorem unit_replace_preserves (a : Ans) (ha : a ≠ inap) :
    PreservesBivalent (fun _ => code a) := fun _ _ => (bivalent_code_iff a).2 ha

/-- Any answer-level edit that sends defined answers to defined answers preserves bivalence. -/
theorem answer_edit_preserves (f : Ans → Ans) (hf : ∀ a, a ≠ inap → f a ≠ inap) :
    ∀ a, Bivalent (code a) → Bivalent (code (f a)) := by
  intro a ha
  rw [bivalent_code_iff] at ha ⊢
  exact hf a ha

#print axioms code_injective
#print axioms range_code
#print axioms code_neg
#print axioms collapse_not_commute_neg
#print axioms code_eval
#print axioms collapse_not_compositional
#print axioms collapse_eval_strong_negFree
#print axioms collapse_not_compositional_weak_negFree
#print axioms code_gate
#print axioms gate_and
#print axioms eval_weak_eq_gate
#print axioms strong_not_one_gate
#print axioms or_iff_nogood_of_bivalent
#print axioms nogood_iff_sOr_ne_no
#print axioms withdraw_breaks_convention
#print axioms edit_preserves_convention_iff
#print axioms refill_withdrawR_preserves

end CascadeResearch.B015.GapCode
