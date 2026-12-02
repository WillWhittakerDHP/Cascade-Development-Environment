import Cascade.Syntax
import Cascade.Reference
import Cascade.Verdict
import Cascade.FinHigraph.Meaning

/-!
# Cascade.Semantics — the declarative meaning (independent of any procedure)

An **interpretation** (`World`) fixes, for *every* description, a referent or none; for every
candidate bearer whether it exists; and a Boolean value for every attribute of every bearer.
Worlds are arbitrary functions — nothing here enumerates them.

`fsem I W L env φ : Prop` is the meaning of a formula.  Organizational atoms are read through
the **declarative** relations of `Cascade.FinHigraph` — `ConstituentOf` (σ*-constituency via
`Relation.ReflTransGen`), `OrdMeans` (the label-ordered meaning, π-sensitive) and `Walk`
(blob-edge walks) — never through the executable interpreters.

`Admissible I W` is the joint admissibility condition (reference options, existence of
referents, constraints, reports under their explicit policies).  It does not mention any
question: a question cannot change the family.

`semanticAnswer I q` is defined from `∃ W, Admissible I W ∧ answerOf I q W = a` with classical
logic.  It is *not* defined from the procedure.
-/

namespace Cascade
open FinHigraph

/-! Interpretations `World` and report constraints `reportHolds` are those of `Cascade.Reference`. -/

/-- Declarative meaning of formulas. -/
def fsem (I : Input) (W : World) : List Law → List Nat → Fml → Prop
  | _, _, .tt => True
  | _, _, .ff => False
  | L, env, .not p => ¬ fsem I W L env p
  | L, env, .and p q => fsem I W L env p ∧ fsem I W L env q
  | L, env, .or p q => fsem I W L env p ∨ fsem I W L env q
  | _, env, .denotes t => W.ref (t.eval env) ≠ none
  | _, _, .exists_ b => W.ex b = true
  | _, env, .refIs t b => W.ref (t.eval env) = some b
  | _, env, .coref t u => ∃ b, W.ref (t.eval env) = some b ∧ W.ref (u.eval env) = some b
  | _, env, .attrIs a t v => ∃ b, W.ref (t.eval env) = some b ∧ W.val a b = v
  | _, env, .constituent X t =>
      ∃ b, W.ref (t.eval env) = some b ∧
        ∃ h : X < I.org.n, ConstituentOf I.org.H I.org.μ ⟨X, h⟩ b
  | _, env, .member X t =>
      ∃ b, W.ref (t.eval env) = some b ∧
        ∃ h : X < I.org.n, OrdMeans I.org.H I.org.μ ⟨X, h⟩ (.atom b)
  | _, env, .inComponent X c t =>
      ∃ b, W.ref (t.eval env) = some b ∧
        ∃ h : X < I.org.n, I.org.H.partitioned ⟨X, h⟩ = true ∧
          ∃ y ∈ I.org.H.component ⟨X, h⟩ c, ConstituentOf I.org.H I.org.μ y b
  | _, env, .reaches t Y ℓ =>
      ∃ b, W.ref (t.eval env) = some b ∧
        ∃ hY : Y < I.org.n, ∃ y a : Fin I.org.n, I.org.H.sub y = [] ∧ b ∈ I.org.μ y ∧
          SubStar I.org.H a y ∧ ∃ k ≤ ℓ, I.org.H.Walk k a ⟨Y, hY⟩
  | L, env, .law i args =>
      match hL : L[i]? with
      | some lw => fsem I W (L.take i) (args.map (Tm.eval env)) lw.body
      | none => False
  | L, env, .allQ κ p => ∀ x < I.nDesc, fsem I W L (x :: env) κ → fsem I W L (x :: env) p
  | L, env, .someQ κ p => ∃ x < I.nDesc, fsem I W L (x :: env) κ ∧ fsem I W L (x :: env) p
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- **Joint admissibility.** -/
structure Admissible (I : Input) (W : World) : Prop where
  dom : ∀ d, W.ref d ∈ I.candOf d
  exist : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true
  cons : ∀ c ∈ I.constraints, fsem I W I.laws [] c
  rep : ∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)

open Classical in
/-- The answer of a polar question in one interpretation. -/
noncomputable def answerOf (I : Input) (q : Question) (W : World) : Ans :=
  if fsem I W I.laws [] q.presup then
    (if fsem I W I.laws [] q.body then .yes else .no)
  else .inapplicable

/-- `a` is a possible answer: some admissible interpretation gives it. -/
def PossibleAns (I : Input) (q : Question) (a : Ans) : Prop :=
  ∃ W, Admissible I W ∧ answerOf I q W = a

open Classical in
noncomputable def possSem (I : Input) (q : Question) : Poss :=
  ⟨decide (PossibleAns I q .yes), decide (PossibleAns I q .no),
   decide (PossibleAns I q .inapplicable)⟩

/-- **The declarative semantic answer.** -/
noncomputable def semanticAnswer (I : Input) (q : Question) : Verdict :=
  Verdict.ofPoss (possSem I q)

theorem possSem_has (I : Input) (q : Question) (a : Ans) :
    (possSem I q).has a = true ↔ PossibleAns I q a := by
  cases a <;> simp [possSem, Poss.has]

/-- `noAdmissible` means exactly: no admissible interpretation at all. -/
theorem semanticAnswer_noAdmissible_iff (I : Input) (q : Question) :
    semanticAnswer I q = .noAdmissible ↔ ¬ ∃ W, Admissible I W := by
  rw [semanticAnswer, Verdict.ofPoss_noAdmissible_iff]
  have h := fun a => possSem_has I q a
  simp only [Poss.has] at h
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨W, hW⟩
    cases e : answerOf I q W
    · have := (h .yes).mpr ⟨W, hW, e⟩; simp_all
    · have := (h .no).mpr ⟨W, hW, e⟩; simp_all
    · have := (h .inapplicable).mpr ⟨W, hW, e⟩; simp_all
  · intro hn
    refine ⟨?_, ?_, ?_⟩
    · rw [Bool.eq_false_iff]; intro ht
      obtain ⟨W, hW, _⟩ := (h .yes).mp ht; exact hn ⟨W, hW⟩
    · rw [Bool.eq_false_iff]; intro ht
      obtain ⟨W, hW, _⟩ := (h .no).mp ht; exact hn ⟨W, hW⟩
    · rw [Bool.eq_false_iff]; intro ht
      obtain ⟨W, hW, _⟩ := (h .inapplicable).mp ht; exact hn ⟨W, hW⟩

/-- `determined a` means exactly: some admissible interpretation exists, and every admissible
interpretation answers `a`. -/
theorem semanticAnswer_determined_iff (I : Input) (q : Question) (a : Ans) :
    semanticAnswer I q = .determined a ↔
      (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → answerOf I q W = a := by
  rw [semanticAnswer, Verdict.ofPoss_determined_iff]
  simp only [possSem_has, PossibleAns]
  constructor
  · intro h
    refine ⟨?_, fun W hW => ?_⟩
    · obtain ⟨W, hW, _⟩ := (h a).mpr rfl; exact ⟨W, hW⟩
    · exact (h _).mp ⟨W, hW, rfl⟩
  · rintro ⟨⟨W0, hW0⟩, hall⟩ b
    constructor
    · rintro ⟨W, hW, rfl⟩; exact hall W hW
    · rintro rfl; exact ⟨W0, hW0, hall W0 hW0⟩

/-- The meaning of formulas depends on the input only through `nDesc` and the organisation
(not on candidates, reports, policies, constraints or the input's law list). -/
theorem fsem_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org = I.org) (W : World) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), fsem I' W L env φ ↔ fsem I W L env φ
  | L, env, .tt => by rw [fsem, fsem]
  | L, env, .ff => by rw [fsem, fsem]
  | L, env, .not p => by rw [fsem, fsem, fsem_congr I I' hn ho W L env p]
  | L, env, .and p q => by
    rw [fsem, fsem, fsem_congr I I' hn ho W L env p, fsem_congr I I' hn ho W L env q]
  | L, env, .or p q => by
    rw [fsem, fsem, fsem_congr I I' hn ho W L env p, fsem_congr I I' hn ho W L env q]
  | L, env, .denotes t => by rw [fsem, fsem]
  | L, env, .exists_ b => by rw [fsem, fsem]
  | L, env, .refIs t b => by rw [fsem, fsem]
  | L, env, .coref t u => by rw [fsem, fsem]
  | L, env, .attrIs a t v => by rw [fsem, fsem]
  | L, env, .constituent X t => by rw [fsem, fsem, ho]
  | L, env, .member X t => by rw [fsem, fsem, ho]
  | L, env, .inComponent X c t => by rw [fsem, fsem, ho]
  | L, env, .reaches t Y l => by rw [fsem, fsem, ho]
  | L, env, .law i args => by
    rw [fsem, fsem]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact fsem_congr I I' hn ho W (L.take i) _ lw.body
    · exact Iff.rfl
  | L, env, .allQ κ p => by
    rw [fsem, fsem, hn]
    exact forall_congr' (fun x => imp_congr_right (fun _ => imp_congr
      (fsem_congr I I' hn ho W L _ κ) (fsem_congr I I' hn ho W L _ p)))
  | L, env, .someQ κ p => by
    rw [fsem, fsem, hn]
    exact exists_congr (fun x => and_congr_right (fun _ => and_congr
      (fsem_congr I I' hn ho W L _ κ) (fsem_congr I I' hn ho W L _ p)))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

end Cascade
