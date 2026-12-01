import Form.Joint
import Form.LeafClaim

/-!
# Form.LeafClaimJoint — leaf claims in joint questions

A **joint leaf claim** is a leaf claim (`Form.LeafClaim.PF`) whose base atoms are joint formulas
(`Form.Joint.JF`) and whose holder names are **descriptions**: in a joint situation `s` the name `d`
resolves to the referent `s.ref d`, and its leaves are the leaves of the situation's completion that
belong to that referent through declared containment.  So "some leaf of the leaking pipe reaches
the drain and the furnace" quantifies over the leaves of whichever pipe the description denotes in
that situation.  A leaf is a leaf of one completion; it is never identified with a bearer or with a
leaf of another situation.

* **Conservativity** (`pholds_ofJF`, `jpVerdict_ofJF`, `jointAsk_eq_jp`).  Every joint question is a
  joint leaf question (`ofJF`: route atoms natively, everything else as a base atom), with the same
  answer in every joint situation and the same verdict over the same joint family: the leaf form
  is a conservative enrichment of the joint language, not a further constraint, and the exact joint
  procedure `Form.Joint.JInput.jointAsk` answers the embedded question.
* **Presupposition is denotation** (`pholds_has_iff_denotes`, `std_inapplicable_iff_not_denotes`).  In
  an admissible joint situation a description's referent exists in the completion whenever it
  denotes, so the presupposition of a leaf claim about the leaves of a description holds exactly
  when the description denotes: the standard question is inapplicable exactly where some quantified
  description denotes nothing — the inapplicable answer of the reference language.

*Limit.*  No executable procedure is given here for joint leaf questions: the joint family restricts
completions by constraints and reports, so the top and bottom of the presentation need not be members
of it.  The exact presentation-level procedure is `Form.LeafClaim.Claim.ask`.
-/

namespace Form
namespace LeafClaim
open Form.Joint

/-- A joint formula as a joint leaf claim: route atoms natively (descriptions as holder names),
every other atom as a base atom. -/
def ofJF : JF → PF JF
  | .tt => .tt
  | .ff => .ff
  | .denotes d => .base (.denotes d)
  | .refIs d x => .base (.refIs d x)
  | .coref d e => .base (.coref d e)
  | .attrIs a d val => .base (.attrIs a d val)
  | .route Ds Es ℓ => .reach (.names Ds) (.names Es) ℓ
  | .exists_ x => .base (.exists_ x)
  | .member d t => .base (.member d t)
  | .slot name Ds => .base (.slot name Ds)
  | .role d t φ => .base (.role d t φ)
  | .disputes t r V => .base (.disputes t r V)
  | .not p => .not (ofJF p)
  | .and p q => .and (ofJF p) (ofJF q)
  | .or p q => .or (ofJF p) (ofJF q)

namespace JLeafClaim
variable (J : JInput)

/-- **The meaning of a joint leaf claim** in one joint situation. -/
def pholds (s : JSit) (ρ : Env) (φ : PF JF) : Prop := PF.holds J.pres s.G s.ref (J.jholds s) ρ φ

/-- **The embedding preserves meaning** in every joint situation. -/
theorem pholds_ofJF (s : JSit) (ρ : Env) : ∀ φ : JF, pholds J s ρ (ofJF φ) ↔ J.jholds s φ
  | .tt => Iff.rfl
  | .ff => Iff.rfl
  | .denotes _ => Iff.rfl
  | .refIs _ _ => Iff.rfl
  | .coref _ _ => Iff.rfl
  | .attrIs _ _ _ => Iff.rfl
  | .route Ds Es ℓ => by
    simp only [pholds, ofJF, PF.holds, JInput.jholds, JInput.jholdsS, Pres.Ans]
    exact Iff.rfl
  | .exists_ _ => Iff.rfl
  | .member _ _ => Iff.rfl
  | .slot _ _ => Iff.rfl
  | .role _ _ _ => Iff.rfl
  | .disputes _ _ _ => Iff.rfl
  | .not p => by
    simp only [pholds, ofJF, PF.holds] at *
    exact not_congr (pholds_ofJF s ρ p)
  | .and p q => by
    simp only [pholds, ofJF, PF.holds] at *
    exact and_congr (pholds_ofJF s ρ p) (pholds_ofJF s ρ q)
  | .or p q => by
    simp only [pholds, ofJF, PF.holds] at *
    exact or_congr (pholds_ofJF s ρ p) (pholds_ofJF s ρ q)

/-- The answer of a joint leaf question in one joint situation. -/
noncomputable def jpAns (s : JSit) (q : PQ JF) : Cascade.Ans := q.answer J.pres s.G s.ref (J.jholds s)

/-- `a` is a possible answer over the joint family. -/
def JPPossible (q : PQ JF) (a : Cascade.Ans) : Prop := ∃ s, J.JAdm s ∧ jpAns J s q = a

open Classical in
/-- **The semantic verdict of a joint leaf question** over the joint family. -/
noncomputable def jpVerdict (q : PQ JF) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (JPPossible J q .yes), decide (JPPossible J q .no),
    decide (JPPossible J q .inapplicable)⟩

/-- **Conservativity over joint questions.** A joint question asked as a joint leaf question has
the same verdict over the same joint family. -/
theorem jpVerdict_ofJF (q : JQ) : jpVerdict J ⟨ofJF q.pre, ofJF q.body⟩ = J.jVerdict q := by
  have hans : ∀ s, jpAns J s ⟨ofJF q.pre, ofJF q.body⟩ = J.jAns s q := by
    intro s
    unfold jpAns PQ.answer JInput.jAns
    have e1 := pholds_ofJF J s Env.empty q.pre
    have e2 := pholds_ofJF J s Env.empty q.body
    simp only [pholds] at e1 e2
    split_ifs <;> simp_all
  have e : ∀ a, JPPossible J ⟨ofJF q.pre, ofJF q.body⟩ a = J.JPossible q a := by
    intro a; apply propext; simp only [JPPossible, JInput.JPossible, hans]
  unfold jpVerdict JInput.jVerdict
  rw [e .yes, e .no, e .inapplicable]

/-- The exact joint procedure answers the embedded question. -/
theorem jointAsk_eq_jp {q : JQ} {v : Cascade.Verdict} (h : J.jointAsk q = .verdict v) :
    v = jpVerdict J ⟨ofJF q.pre, ofJF q.body⟩ := by
  rw [jpVerdict_ofJF]; exact J.jointAsk_eq h

/-- **Presupposition is denotation.** In an admissible joint situation, a description has a leaf
iff it denotes. -/
theorem pholds_has_iff_denotes {s : JSit} (hs : J.JAdm s) (ρ : Env) (d : Nat) :
    pholds J s ρ (PF.has d) ↔ s.ref d ≠ none := by
  simp only [pholds, holds_has, leafOf]
  constructor
  · rintro ⟨a, -, y, hy, -⟩; rw [hy]; simp
  · intro h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨a, ha, hd⟩ := hs.exist d y hy
    exact ⟨a, ha, y, hy, hd⟩

/-- The standard question of a joint leaf claim is inapplicable in an admissible joint situation
exactly where some quantified description denotes nothing. -/
theorem std_inapplicable_iff_not_denotes {s : JSit} (hs : J.JAdm s) (φ : PF JF) :
    jpAns J s (PQ.std φ) = .inapplicable ↔ ∃ d ∈ φ.holderNames, s.ref d = none := by
  unfold jpAns PQ.std
  rw [presupposing_inapplicable_iff]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  have := pholds_has_iff_denotes J hs Env.empty d
  simp only [pholds, holds_has] at this
  rw [this]; simp

end JLeafClaim
end LeafClaim
end Form
