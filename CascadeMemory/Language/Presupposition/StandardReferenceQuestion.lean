import Cascade.Answer.View

/-!
# Presupposing that every description named in a reference question denotes

An atom of the reference language at a description without a referent is false, so under a trivial presupposition its
negation answers yes there.  The standard question of a formula presupposes that each description it names has a
referent (`fsem_std_presup`).  Inapplicable is then a possible answer exactly when some named description lacks a
referent in some admissible interpretation (`possibleAns_std_inapplicable_iff`).

The descriptions named are the literal ones, in the formula and in the bodies of the laws it applies.  A quantifier also
ranges over descriptions that it does not name; `std` does not presuppose that those denote.
-/

set_option autoImplicit false

namespace Cascade.Answer.Presupposition

open Cascade

/-- The literal description of a term, if it is one. -/
def tmNamed : Tm → List Nat
  | .d i => [i]
  | .v _ => []

/-- The literal descriptions in a formula, under quantifiers and in the bodies of applied laws included. -/
def named : List Law → Fml → List Nat
  | _, .tt | _, .ff | _, .exists_ _ => []
  | L, .not p => named L p
  | L, .and p q | L, .or p q | L, .allQ p q | L, .someQ p q => named L p ++ named L q
  | _, .denotes t | _, .refIs t _ | _, .attrIs _ t _ | _, .constituent _ t | _, .member _ t
  | _, .inComponent _ _ t | _, .reaches t _ _ => tmNamed t
  | _, .coref t u => tmNamed t ++ tmNamed u
  | L, .law i args => args.flatMap tmNamed ++
      match _hL : L[i]? with
      | some lw => named (L.take i) lw.body
      | none => []
termination_by L φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem named_eq_men (L : List Law) (φ : Fml) (h : qf φ = true) : named L φ = men φ := by
  have lit : ∀ t, tmLit t = true → tmNamed t = [tmDesc t] := by rintro (_ | _) h <;> simp_all [tmLit, tmNamed, tmDesc]
  induction φ <;> simp_all [qf, named, men]

/-- The question whether `φ`, presupposing that every description named in `φ` denotes. -/
def std (L : List Law) (φ : Fml) : Question :=
  ⟨(named L φ).foldr (fun d ψ => .and (.denotes (.d d)) ψ) .tt, φ⟩

theorem fsem_std_presup (I : Input) (W : World) (φ : Fml) :
    fsem I W I.laws [] (std I.laws φ).presup ↔ ∀ d ∈ named I.laws φ, W.ref d ≠ none := by
  simp only [std]
  induction named I.laws φ with
  | nil => simp [fsem]
  | cons d l ih => simp [fsem, ih, Tm.eval]

theorem possibleAns_std_inapplicable_iff (I : Input) (φ : Fml) :
    PossibleAns I (std I.laws φ) .inapplicable ↔
      ∃ d ∈ named I.laws φ, ∃ W, Admissible I W ∧ W.ref d = none := by
  have key (W : World) : answerOf I (std I.laws φ) W = .inapplicable ↔ ∃ d ∈ named I.laws φ, W.ref d = none := by
    have hs := fsem_std_presup I W φ
    by_cases h : fsem I W I.laws [] (std I.laws φ).presup
    · have hn := hs.1 h
      rw [answerOf, if_pos h]
      constructor
      · split <;> simp
      · rintro ⟨d, hd, h0⟩
        exact absurd h0 (hn d hd)
    · rw [answerOf, if_neg h]
      simpa using mt hs.2 h
  simp only [PossibleAns, key]
  tauto

end Cascade.Answer.Presupposition
