import Cascade.Core

/-!
# Inquiry.Basic — conditioning an input on a supplied formula

`cond I φ` adds `φ` to the input's **world-restricting constraints**.  It is the *only* way the
`Inquiry` modules let a supplied outcome restrict interpretations, and it is used in two different
roles which must not be confused:

* **hypothetical conditioning** (`Inquiry.Schema`): "if outcome `o` of a proposed observation were
  supplied and accepted as accurate, which answers would remain?"  Nothing is supplied; the input
  is unchanged; the result is a *prediction about the field*;
* **actual update** (`Inquiry.Revision`): an outcome *has* been supplied and an explicit
  accuracy policy says to accept it.  Only then is the input replaced by `cond I φ`.

The theorems here: the admissible family of `cond I φ` is exactly the admissible interpretations
of `I` satisfying `φ` (`admissible_cond_iff`); answers per interpretation are unchanged
(`answerOf_cond`); validation of `cond I φ` is validation of `I` plus a syntactic scope check of
`φ` (`checkWF_cond`), so a whole catalogue of conditionings needs only **one** organization
validation; and on validated inputs `Reference.run` is `Reference.runPolar` (`run_eq_runPolar`).
-/

namespace Inquiry
open Cascade

/-- Add a world-restricting formula. -/
def cond (I : Input) (φ : Fml) : Input := { I with constraints := I.constraints ++ [φ] }

/-- Add several world-restricting formulas. -/
def condAll (I : Input) (φs : List Fml) : Input := { I with constraints := I.constraints ++ φs }

theorem admissible_condAll_iff (I : Input) (φs : List Fml) (W : World) :
    Admissible (condAll I φs) W ↔ Admissible I W ∧ ∀ φ ∈ φs, fsem I W I.laws [] φ := by
  constructor
  · intro h
    refine ⟨⟨h.dom, h.exist, fun c hc => ?_, h.rep⟩, fun φ hφ => ?_⟩
    · exact (fsem_withConstraints I _ W _ _ c).mp (h.cons c (List.mem_append_left _ hc))
    · exact (fsem_withConstraints I _ W _ _ φ).mp (h.cons φ (List.mem_append_right _ hφ))
  · rintro ⟨h, hφ⟩
    refine ⟨h.dom, h.exist, fun c hc => ?_, h.rep⟩
    refine (fsem_withConstraints I (I.constraints ++ φs) W I.laws [] c).mpr ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact h.cons c hc
    · exact hφ c hc

/-- **The admissible family of a conditioned input.** -/
theorem admissible_cond_iff (I : Input) (φ : Fml) (W : World) :
    Admissible (cond I φ) W ↔ Admissible I W ∧ fsem I W I.laws [] φ := by
  have := admissible_condAll_iff I [φ] W
  simp only [List.mem_singleton, forall_eq] at this
  exact this

theorem answerOf_cond (I : Input) (φ : Fml) (q : Question) (W : World) :
    answerOf (cond I φ) q W = answerOf I q W :=
  answerOf_withConstraints I _ q W

theorem answerOf_condAll (I : Input) (φs : List Fml) (q : Question) (W : World) :
    answerOf (condAll I φs) q W = answerOf I q W :=
  answerOf_withConstraints I _ q W

theorem possibleAns_cond_iff (I : Input) (φ : Fml) (q : Question) (a : Ans) :
    PossibleAns (cond I φ) q a ↔
      ∃ W, Admissible I W ∧ fsem I W I.laws [] φ ∧ answerOf I q W = a := by
  unfold PossibleAns
  constructor
  · rintro ⟨W, hW, ha⟩
    obtain ⟨h1, h2⟩ := (admissible_cond_iff I φ W).mp hW
    exact ⟨W, h1, h2, by rw [← answerOf_cond I φ]; exact ha⟩
  · rintro ⟨W, h1, h2, ha⟩
    exact ⟨W, (admissible_cond_iff I φ W).mpr ⟨h1, h2⟩, by rw [answerOf_cond]; exact ha⟩

/-! ## Validation is shared -/

theorem tmOK_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (dep : Nat) (t : Tm) :
    I'.tmOK dep t = I.tmOK dep t := by
  cases t <;> simp [Input.tmOK, hn]

/-- The scope check depends on the input only through `nDesc`, the number of blobs and the law
list. -/
theorem fmlOK_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org.n = I.org.n)
    (hl : I'.laws = I.laws) (nL : Nat) : ∀ (dep : Nat) (φ : Fml), I'.fmlOK nL dep φ = I.fmlOK nL dep φ
  | _, .tt => rfl
  | _, .ff => rfl
  | dep, .not p => by simp only [Input.fmlOK]; exact fmlOK_congr I I' hn ho hl nL dep p
  | dep, .and p q => by
    simp only [Input.fmlOK, fmlOK_congr I I' hn ho hl nL dep p, fmlOK_congr I I' hn ho hl nL dep q]
  | dep, .or p q => by
    simp only [Input.fmlOK, fmlOK_congr I I' hn ho hl nL dep p, fmlOK_congr I I' hn ho hl nL dep q]
  | dep, .denotes t => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | _, .exists_ _ => rfl
  | dep, .refIs t _ => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .coref t u => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .attrIs _ t _ => by simp only [Input.fmlOK, tmOK_congr I I' hn]
  | dep, .constituent X t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .member X t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .inComponent X _ t => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .reaches t Y _ => by simp only [Input.fmlOK, tmOK_congr I I' hn, ho]
  | dep, .law i args => by
    have ht : I'.tmOK dep = I.tmOK dep := funext (tmOK_congr I I' hn dep)
    simp only [Input.fmlOK, ht, hl]
  | dep, .allQ κ p => by
    simp only [Input.fmlOK, fmlOK_congr I I' hn ho hl nL (dep + 1) κ,
      fmlOK_congr I I' hn ho hl nL (dep + 1) p]
  | dep, .someQ κ p => by
    simp only [Input.fmlOK, fmlOK_congr I I' hn ho hl nL (dep + 1) κ,
      fmlOK_congr I I' hn ho hl nL (dep + 1) p]

theorem fmlOK_condAll (I : Input) (φs : List Fml) (nL dep : Nat) (φ : Fml) :
    (condAll I φs).fmlOK nL dep φ = I.fmlOK nL dep φ :=
  fmlOK_congr I (condAll I φs) rfl rfl rfl nL dep φ

/-- The formulas a conditioning adds must pass the ordinary constraint scope check. -/
def scopeOK (I : Input) (φs : List Fml) : Bool := φs.all (I.fmlOK I.laws.length 0)

/-- **One validation suffices**: a conditioned input is well formed iff `I` is and the
added formulas pass the (linear, syntactic) scope check. -/
theorem checkWF_condAll (I : Input) (φs : List Fml) :
    (condAll I φs).checkWF = (I.checkWF && scopeOK I φs) := by
  have hf : (condAll I φs).fmlOK = I.fmlOK :=
    funext fun nL => funext fun dep => funext fun φ => fmlOK_condAll I φs nL dep φ
  rw [Input.checkWF, Input.checkWF, hf]
  simp only [condAll, scopeOK, List.all_append]
  generalize I.org.wellFormed = a
  generalize (I.cands.length == I.nDesc) = b
  generalize (I.constraints.all (I.fmlOK I.laws.length 0)) = d
  generalize (φs.all (I.fmlOK I.laws.length 0)) = e
  generalize ((List.range I.laws.length).all fun i => match I.laws[i]? with
      | some lw => I.fmlOK i lw.arity lw.body
      | none => true) = f
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> simp <;> rfl

theorem checkWF_cond (I : Input) (φ : Fml) :
    (cond I φ).checkWF = (I.checkWF && I.fmlOK I.laws.length 0 φ) := by
  have := checkWF_condAll I [φ]
  simp only [scopeOK, List.all_cons, List.all_nil, Bool.and_true] at this
  exact this

theorem checkQ_condAll (I : Input) (φs : List Fml) (q : Question) :
    (condAll I φs).checkQ q = I.checkQ q := by
  simp only [Input.checkQ, fmlOK_condAll]; rfl

/-- On validated input with a supported question, `Reference.run` is `Reference.runPolar` (so callers that
validated once may call `Reference.runPolar` directly). -/
theorem run_eq_runPolar (I : Input) (q : Question) (b : Option Nat) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : Reference.run I (.polar q) b = (Reference.runPolar I q b).1 := by
  simp [Reference.run, Reference.runStats, hwf, hq]

/-! ## Possible-answer sets of verdicts -/

/-- The possible-answer set a verdict reports. -/
def _root_.Cascade.Verdict.poss : Verdict → Poss
  | .noAdmissible => ⟨false, false, false⟩
  | .determined .yes => ⟨true, false, false⟩
  | .determined .no => ⟨false, true, false⟩
  | .determined .inapplicable => ⟨false, false, true⟩
  | .underdetermined p => p

theorem poss_ofPoss (p : Poss) : (Verdict.ofPoss p).poss = p := by
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem semanticAnswer_poss_has (I : Input) (q : Question) (a : Ans) :
    (semanticAnswer I q).poss.has a = true ↔ PossibleAns I q a := by
  rw [semanticAnswer, poss_ofPoss, possSem_has]

/-- Number of possible answers. -/
def _root_.Cascade.Poss.card (p : Poss) : Nat := p.yes.toNat + p.no.toNat + p.inap.toNat

/-- `p ⊆ p'` as answer sets. -/
def _root_.Cascade.Poss.le (p p' : Poss) : Bool :=
  (!p.yes || p'.yes) && (!p.no || p'.no) && (!p.inap || p'.inap)

theorem Poss.le_iff (p p' : Poss) : p.le p' = true ↔ ∀ a, p.has a = true → p'.has a = true := by
  rw [Ans.forall_iff]
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> rcases p' with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [Poss.le, Poss.has]

theorem Poss.card_le_one_iff (p : Poss) :
    p.card ≤ 1 ↔ ∀ a b, p.has a = true → p.has b = true → a = b := by
  constructor
  · intro h a b ha hb
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> cases a <;> cases b <;>
      simp_all [Poss.card, Poss.has, Bool.toNat]
  · intro h
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Poss.card, Bool.toNat] <;>
      first
      | exact absurd (h .yes .no rfl rfl) (by decide)
      | exact absurd (h .yes .inapplicable rfl rfl) (by decide)
      | exact absurd (h .no .inapplicable rfl rfl) (by decide)

end Inquiry
