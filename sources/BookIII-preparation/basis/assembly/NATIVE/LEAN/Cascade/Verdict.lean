/-!
# Cascade.Verdict — answers, possible-answer sets, semantic verdicts, procedure outcomes

* `Ans` — the answer to a *polar question with a presupposition*: `yes`, `no`, or
  `inapplicable` (the presupposition fails in that interpretation).  `inapplicable` is an
  answer value of one interpretation; it is **not** "false" and not "no admissible world".
* `Poss` — which answers occur over the admissible family (three Booleans).
* `Verdict` — the *semantic* classification of a `Poss`: `noAdmissible` (empty family, a
  guard, never an answer), `determined a`, or `underdetermined p` (≥ 2 answers occur).
* `Outcome` — what a *procedure* returned: a verdict, or `unsupported` / `exhausted`, which
  carry no semantic claim (distinct constructors from `verdict`).
-/

namespace Cascade

inductive Ans where
  | yes
  | no
  | inapplicable
  deriving DecidableEq, Repr, Inhabited

/-- Numeric code of an answer (the ground output variable ranges over `[0,1,2]`). -/
def Ans.code : Ans → Nat
  | .yes => 0
  | .no => 1
  | .inapplicable => 2

theorem Ans.code_injective {a b : Ans} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [Ans.code]

/-- Which answers are possible. -/
structure Poss where
  yes : Bool
  no : Bool
  inap : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Joining possible-answer sets. -/
def Poss.join (p q : Poss) : Poss := ⟨p.yes || q.yes, p.no || q.no, p.inap || q.inap⟩

def Poss.has (p : Poss) : Ans → Bool
  | .yes => p.yes
  | .no => p.no
  | .inapplicable => p.inap

/-- Semantic guarded verdict. -/
inductive Verdict where
  | noAdmissible
  | determined (a : Ans)
  | underdetermined (p : Poss)
  deriving DecidableEq, Repr, Inhabited

/-- Classification of a possible-answer set. -/
def Verdict.ofPoss (p : Poss) : Verdict :=
  match p.yes, p.no, p.inap with
  | false, false, false => .noAdmissible
  | true, false, false => .determined .yes
  | false, true, false => .determined .no
  | false, false, true => .determined .inapplicable
  | _, _, _ => .underdetermined p

theorem Verdict.ofPoss_noAdmissible_iff (p : Poss) :
    Verdict.ofPoss p = .noAdmissible ↔ (p.yes = false ∧ p.no = false ∧ p.inap = false) := by
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Verdict.ofPoss]

theorem Ans.forall_iff {P : Ans → Prop} : (∀ b, P b) ↔ P .yes ∧ P .no ∧ P .inapplicable :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ b => by cases b <;> assumption⟩

theorem Verdict.ofPoss_determined_iff (p : Poss) (a : Ans) :
    Verdict.ofPoss p = .determined a ↔ (∀ b, p.has b = true ↔ b = a) := by
  rw [Ans.forall_iff]
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> cases a <;> simp [Verdict.ofPoss, Poss.has]

/-- Why the procedure declined to answer. -/
inductive Reason where
  /-- the input is not well formed (`checkWF` fails) -/
  | malformed (what : String)
  /-- the input is well formed but the question uses vocabulary outside it: an unbound variable, an
  undeclared description, a structural name out of range, or a call of an unsupplied law -/
  | outOfScope (what : String)
  /-- the question is of a kind this procedure does not decide -/
  | unsupportedQuestion (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- What a procedure returns: a verdict, or a refusal with its reason. -/
inductive Outcome where
  | verdict (v : Verdict)
  | unsupported (r : Reason)
  | exhausted (stateBudget : Nat) (atStep : Nat)
  deriving DecidableEq, Repr, Inhabited

end Cascade
