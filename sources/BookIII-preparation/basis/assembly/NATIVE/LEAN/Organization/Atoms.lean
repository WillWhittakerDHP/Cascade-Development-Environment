import Cascade.Semantics
import Cascade.Reference

/-!
# Organization.Atoms — interpreted higraph organizations as atom signatures

An interpreted organization `Cascade.Org = (H, μ)` (a finite higraph presentation and a model)
gives the four structural atom families of the reference language their meaning: constituency
through reflexive descendants `σ*`, partition-sensitive membership (`OrdMeans`), constituency of an
orthogonal component, and blob-level walks.  `Cascade.Org.atoms` packages exactly the clauses of
`Cascade.fsem`, the declarative semantics of inputs carrying one interpreted organization.

**That semantics is the parametric one at this signature**: `fsem_iff_fsemA`,
`admissible_iff`, `answerOf_eq`, `semanticAnswer_eq`.  So the meaning of Book I's reference and
attribution questions depends on organization only through the signature; Harel's higraphs are
one supplier of it.  The executable routes are not covered by this bridge.
-/

namespace Cascade
open FinHigraph

/-- **The atom signature of an interpreted higraph organization.** -/
def Org.atoms (O : Org) : Reference.Atoms where
  constituent X b := ∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ b
  member X b := ∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)
  inComponent X c b := ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
    ∃ y ∈ O.H.component ⟨X, h⟩ c, ConstituentOf O.H O.μ y b
  reaches b Y ℓ := ∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
    SubStar O.H a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩

/-- The organization-free part of an input. -/
def Input.toA (I : Input) : Reference.InputA :=
  ⟨I.nDesc, I.cands, I.reports, I.policy, I.constraints, I.laws⟩

end Cascade

namespace Organization.Atoms
open Cascade Cascade.Reference

/-- **Canonical formula semantics is the atom-signature semantics at `Org.atoms`.** -/
theorem fsem_iff_fsemA (I : Input) (W : World) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), fsem I W L env φ ↔ fsemA I.org.atoms I.nDesc W L env φ
  | L, env, .tt => by rw [fsem, fsemA]
  | L, env, .ff => by rw [fsem, fsemA]
  | L, env, .not p => by rw [fsem, fsemA, fsem_iff_fsemA I W L env p]
  | L, env, .and p q => by
    rw [fsem, fsemA, fsem_iff_fsemA I W L env p, fsem_iff_fsemA I W L env q]
  | L, env, .or p q => by
    rw [fsem, fsemA, fsem_iff_fsemA I W L env p, fsem_iff_fsemA I W L env q]
  | L, env, .denotes t => by rw [fsem, fsemA]
  | L, env, .exists_ b => by rw [fsem, fsemA]
  | L, env, .refIs t b => by rw [fsem, fsemA]
  | L, env, .coref t u => by rw [fsem, fsemA]
  | L, env, .attrIs a t v => by rw [fsem, fsemA]
  | L, env, .constituent X t => by rw [fsem, fsemA]; rfl
  | L, env, .member X t => by rw [fsem, fsemA]; rfl
  | L, env, .inComponent X c t => by rw [fsem, fsemA]; rfl
  | L, env, .reaches t Y l => by rw [fsem, fsemA]; rfl
  | L, env, .law i args => by
    rw [fsem, fsemA]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      split
      · rename_i lw' hL'
        rw [hL] at hL'; cases hL'
        exact fsem_iff_fsemA I W (L.take i) _ lw.body
      · rename_i hL'; rw [hL] at hL'; cases hL'
    · rename_i hL
      split
      · rename_i lw' hL'; rw [hL] at hL'; cases hL'
      · exact Iff.rfl
  | L, env, .allQ κ p => by
    rw [fsem, fsemA]
    exact forall_congr' (fun x => imp_congr_right (fun _ => imp_congr
      (fsem_iff_fsemA I W L _ κ) (fsem_iff_fsemA I W L _ p)))
  | L, env, .someQ κ p => by
    rw [fsem, fsemA]
    exact exists_congr (fun x => and_congr_right (fun _ => and_congr
      (fsem_iff_fsemA I W L _ κ) (fsem_iff_fsemA I W L _ p)))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem candOf_toA (I : Input) (d : Nat) : I.toA.candOf d = I.candOf d := rfl
theorem policyOf_toA (I : Input) (s : Nat) : I.toA.policyOf s = I.policyOf s := rfl

/-- **Canonical admissibility is admissibility under the higraph signature.** -/
theorem admissible_iff (I : Input) (W : World) :
    Admissible I W ↔ AdmissibleA I.org.atoms I.toA W := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun c hc => (fsem_iff_fsemA I W _ _ c).1 (h3 c hc), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun c hc => (fsem_iff_fsemA I W _ _ c).2 (h3 c hc), h4⟩

open Classical in
theorem answerOf_eq (I : Input) (q : Question) (W : World) :
    answerOf I q W = answerOfA I.org.atoms I.toA q W := by
  have h1 := fsem_iff_fsemA I W I.laws [] q.presup
  have h2 := fsem_iff_fsemA I W I.laws [] q.body
  unfold answerOf answerOfA
  show (if fsem I W I.laws [] q.presup then (if fsem I W I.laws [] q.body then Ans.yes else Ans.no)
      else Ans.inapplicable) =
    (if fsemA I.org.atoms I.nDesc W I.laws [] q.presup then
      (if fsemA I.org.atoms I.nDesc W I.laws [] q.body then Ans.yes else Ans.no) else Ans.inapplicable)
  by_cases hp : fsem I W I.laws [] q.presup
  · rw [if_pos hp, if_pos (h1.1 hp)]
    by_cases hb : fsem I W I.laws [] q.body
    · rw [if_pos hb, if_pos (h2.1 hb)]
    · rw [if_neg hb, if_neg (fun h => hb (h2.2 h))]
  · rw [if_neg hp, if_neg (fun h => hp (h1.2 h))]

/-- **The semantic verdict of an input with an organization is the verdict under its higraph signature.** -/
theorem semanticAnswer_eq (I : Input) (q : Question) :
    semanticAnswer I q = semanticAnswerA I.org.atoms I.toA q := by
  have hp : ∀ a, PossibleAns I q a ↔ PossibleAnsA I.org.atoms I.toA q a := by
    intro a
    unfold PossibleAns PossibleAnsA
    exact exists_congr (fun W => and_congr (admissible_iff I W) (by rw [answerOf_eq]))
  unfold semanticAnswer semanticAnswerA
  congr 1
  unfold possSem possSemA
  congr 1 <;> exact decide_eq_decide.2 (hp _)

end Organization.Atoms
