import Cascade.Syntax.Core
import Cascade.Verdict

/-!
# Cascade.Reference — the meaning of reference and attribution questions

An *interpretation* (`World`) fixes a referent or none for every description, existence for every
candidate bearer, and a value for every attribute of every bearer.  Reports constrain
interpretations according to their source's policy (`reportHolds`).  A polar question is answered
over the family of admissible interpretations; nothing here enumerates interpretations.

The formula language mentions the structure of situations only through four structural atom
families.  Their meaning is a parameter: an **atom supplier** `Atoms` gives four relations between
names of wholes and bearers, with no law relating them.  Everything below — the meaning of
formulas `fsemA`, admissibility `AdmissibleA`, the answer in one interpretation `answerOfA` and the
semantic verdict `semanticAnswerA` — is defined for an arbitrary supplier, classically, from the
declarations alone and not from any procedure.  Admissibility does not mention the question: a
question cannot change the family it is asked over.
-/

namespace Cascade

/-- One interpretation. -/
structure World where
  ref : Nat → Option Nat
  ex : Nat → Bool
  val : Nat → Nat → Bool

/-- What a report, under a policy, requires of an interpretation. -/
def reportHolds (W : World) (r : Report) : Policy → Prop
  | .record => True
  | .ifDenotes => ∀ b, W.ref r.desc = some b → W.val r.attr b = r.claim
  | .strict => ∃ b, W.ref r.desc = some b ∧ W.val r.attr b = r.claim

namespace Reference

/-- **An atom supplier**: what the four structural atom families mean.  `constituent X b`:
bearer `b` is a constituent of the whole `X`; `member X b`: `b` is a member of `X` (which need not
coincide with constituency); `inComponent X c b`: `b` is a constituent of component `c` of `X`;
`reaches b Y ℓ`: `b` reaches `Y` within `ℓ` steps.  No law relates them: a supplier may make any
of them empty, overlapping or unrelated. -/
structure Atoms where
  constituent : Nat → Nat → Prop
  member : Nat → Nat → Prop
  inComponent : Nat → Nat → Nat → Prop
  reaches : Nat → Nat → Nat → Prop

/-- **Declarative meaning of formulas under an atom supplier**: the four structural atom families
are read from `A`; `nDesc` bounds quantification over descriptions. -/
def fsemA (A : Atoms) (nDesc : Nat) (W : World) : List Law → List Nat → Fml → Prop
  | _, _, .tt => True
  | _, _, .ff => False
  | L, env, .not p => ¬ fsemA A nDesc W L env p
  | L, env, .and p q => fsemA A nDesc W L env p ∧ fsemA A nDesc W L env q
  | L, env, .or p q => fsemA A nDesc W L env p ∨ fsemA A nDesc W L env q
  | _, env, .denotes t => W.ref (t.eval env) ≠ none
  | _, _, .exists_ b => W.ex b = true
  | _, env, .refIs t b => W.ref (t.eval env) = some b
  | _, env, .coref t u => ∃ b, W.ref (t.eval env) = some b ∧ W.ref (u.eval env) = some b
  | _, env, .attrIs a t v => ∃ b, W.ref (t.eval env) = some b ∧ W.val a b = v
  | _, env, .constituent X t => ∃ b, W.ref (t.eval env) = some b ∧ A.constituent X b
  | _, env, .member X t => ∃ b, W.ref (t.eval env) = some b ∧ A.member X b
  | _, env, .inComponent X c t => ∃ b, W.ref (t.eval env) = some b ∧ A.inComponent X c b
  | _, env, .reaches t Y ℓ => ∃ b, W.ref (t.eval env) = some b ∧ A.reaches b Y ℓ
  | L, env, .law i args =>
      match hL : L[i]? with
      | some lw => fsemA A nDesc W (L.take i) (args.map (Tm.eval env)) lw.body
      | none => False
  | L, env, .allQ κ p => ∀ x < nDesc, fsemA A nDesc W L (x :: env) κ → fsemA A nDesc W L (x :: env) p
  | L, env, .someQ κ p => ∃ x < nDesc, fsemA A nDesc W L (x :: env) κ ∧ fsemA A nDesc W L (x :: env) p
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- A reference input: descriptions with their candidate referents, reports, report policies,
constraints and definitional laws. -/
structure InputA where
  nDesc : Nat
  cands : List (List (Option Nat))
  reports : List Report
  policy : List (Nat × Policy)
  constraints : List Fml
  laws : List Law

/-- The candidate referents of `d`; an undeclared description is read as referring to nothing. -/
def InputA.candOf (I : InputA) (d : Nat) : List (Option Nat) :=
  if d < I.nDesc then I.cands.getD d [] else [none]

/-- The policy for reports of `src`; an unlisted source is only recorded. -/
def InputA.policyOf (I : InputA) (src : Nat) : Policy :=
  ((I.policy.find? (fun p => p.1 == src)).map Prod.snd).getD .record

/-- **Joint admissibility under an atom supplier**: every description takes one of its candidate
referents, referents exist, the constraints hold, and every report holds under its policy. -/
structure AdmissibleA (A : Atoms) (I : InputA) (W : World) : Prop where
  dom : ∀ d, W.ref d ∈ I.candOf d
  exist : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true
  cons : ∀ c ∈ I.constraints, fsemA A I.nDesc W I.laws [] c
  rep : ∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)

open Classical in
/-- The answer of a polar question in one interpretation. -/
noncomputable def answerOfA (A : Atoms) (I : InputA) (q : Question) (W : World) : Ans :=
  if fsemA A I.nDesc W I.laws [] q.presup then
    (if fsemA A I.nDesc W I.laws [] q.body then .yes else .no)
  else .inapplicable

/-- `a` is a possible answer under the supplier. -/
def PossibleAnsA (A : Atoms) (I : InputA) (q : Question) (a : Ans) : Prop :=
  ∃ W, AdmissibleA A I W ∧ answerOfA A I q W = a

open Classical in
noncomputable def possSemA (A : Atoms) (I : InputA) (q : Question) : Poss :=
  ⟨decide (PossibleAnsA A I q .yes), decide (PossibleAnsA A I q .no),
   decide (PossibleAnsA A I q .inapplicable)⟩

/-- **The declarative semantic verdict under an atom supplier.** -/
noncomputable def semanticAnswerA (A : Atoms) (I : InputA) (q : Question) : Verdict :=
  Verdict.ofPoss (possSemA A I q)

end Reference
end Cascade
