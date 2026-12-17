import Cascade.Reference
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.List.Basic

/-!
# RegisterRecovery.Renaming — input-level bearer renaming (Foundation Register XW-4)

**Source.** Foundation Register v6 (Book I final stabilization, 2026-11-24), entry XW-4
"Input-level bearer renaming theorem": *a simultaneous bearer renaming of cands, μ, bearer literals
and interpretations should preserve `semanticAnswer`. This is a paper argument only.*  §9 of that
register records it as "not established; not claimed"; Version N keeps only the anonymous-fragment
statement (`Cascade.fsem_rename`, `Cascade.answerOf_neutral`), where `refIs` is not neutral
(`Cascade.refIs_not_neutral`).

**What is proved here, over Version N's supplier-generic reference semantics** (`Cascade.Reference`):
for a permutation `σ` of bearers, rename simultaneously
* the bearer literals of every formula (`exists_ b`, `refIs t b`), in constraints, laws and the question;
* the candidate referents of every description;
* the atom supplier (its four structural families are read through `σ⁻¹`);
* the interpretations (`ref` composed with `σ`; existence and attribute values read through `σ⁻¹`).

Then meaning (`fsemA_ren`), joint admissibility (`admissibleA_ren`), the answer in each
interpretation (`answerOfA_ren`), every possible answer (`possibleAnsA_ren`) and the semantic verdict
(`semanticAnswerA_ren`) are invariant.  The full language is covered, including `refIs` and `exists_`,
because their bearer literals are renamed with everything else; this is exactly what the anonymous
fragment cannot do.  Organizations are one supplier among others (`Organization.Supplier`); the
organization instance needs the supplier of a renamed organization to be the renamed supplier, which
is stated for the higraph evaluator in `Renaming.Org` when proved, and is not claimed here.

Nothing in Version N is changed: this module only imports it.
-/

set_option linter.unusedVariables false

namespace RegisterRecovery
open Cascade Cascade.Reference

variable (σ : Equiv.Perm Nat)

/-- Rename the bearer literals of a formula. -/
def Fml.ren : Fml → Fml
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (Fml.ren p)
  | .and p q => .and (Fml.ren p) (Fml.ren q)
  | .or p q => .or (Fml.ren p) (Fml.ren q)
  | .denotes t => .denotes t
  | .exists_ b => .exists_ (σ b)
  | .refIs t b => .refIs t (σ b)
  | .coref t u => .coref t u
  | .attrIs a t v => .attrIs a t v
  | .constituent X t => .constituent X t
  | .member X t => .member X t
  | .inComponent X c t => .inComponent X c t
  | .reaches t Y l => .reaches t Y l
  | .law i args => .law i args
  | .allQ κ p => .allQ (Fml.ren κ) (Fml.ren p)
  | .someQ κ p => .someQ (Fml.ren κ) (Fml.ren p)

/-- Rename a law's body. -/
def Law.ren (lw : Law) : Law := { lw with body := Fml.ren σ lw.body }

/-- Rename a question. -/
def Question.ren (q : Question) : Question := ⟨Fml.ren σ q.presup, Fml.ren σ q.body⟩

/-- Rename an interpretation: referents are carried by `σ`; existence and attribute values are
read at the original bearer. -/
def World.ren (W : World) : World where
  ref d := (W.ref d).map σ
  ex b := W.ex (σ.symm b)
  val a b := W.val a (σ.symm b)

/-- Rename an atom supplier: every structural family is read at the original bearer. -/
def Atoms.ren (A : Atoms) : Atoms where
  constituent X b := A.constituent X (σ.symm b)
  member X b := A.member X (σ.symm b)
  inComponent X c b := A.inComponent X c (σ.symm b)
  reaches b Y l := A.reaches (σ.symm b) Y l

/-- Rename a reference input: candidate referents, constraints and laws.  Reports name
descriptions, not bearers, and are unchanged; so are policies. -/
def InputA.ren (I : InputA) : InputA :=
  { I with cands := I.cands.map (List.map (Option.map σ)),
           constraints := I.constraints.map (Fml.ren σ),
           laws := I.laws.map (Law.ren σ) }

theorem candOf_ren (I : InputA) (d : Nat) :
    (InputA.ren σ I).candOf d = (I.candOf d).map (Option.map σ) := by
  unfold InputA.candOf InputA.ren
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases I.cands[d]? <;> simp
  · simp

theorem policyOf_ren (I : InputA) (s : Nat) : (InputA.ren σ I).policyOf s = I.policyOf s := rfl

/-- The basic transport: a referent read through `σ` and a property read through `σ⁻¹`. -/
theorem exists_map_iff (o : Option Nat) (P : Nat → Prop) :
    (∃ b, o.map σ = some b ∧ P (σ.symm b)) ↔ (∃ b, o = some b ∧ P b) := by
  constructor
  · rintro ⟨b, hb, hP⟩
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨c, hc, by simpa using hP⟩
  · rintro ⟨b, rfl, hP⟩
    exact ⟨σ b, rfl, by simpa using hP⟩

theorem map_some_ren_iff (o : Option Nat) (b : Nat) : o.map σ = some (σ b) ↔ o = some b := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
    rw [hc, σ.injective he]
  · intro h; rw [h]; rfl

/-- **Meaning is invariant under a simultaneous bearer renaming**, for the whole language. -/
theorem fsemA_ren (A : Atoms) (n : Nat) (W : World) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml),
      (fsemA (Atoms.ren σ A) n (World.ren σ W) (L.map (Law.ren σ)) env (Fml.ren σ φ) ↔
        fsemA A n W L env φ)
  | L, env, .tt => by simp only [Fml.ren, fsemA]
  | L, env, .ff => by simp only [Fml.ren, fsemA]
  | L, env, .not p => by
    simp only [Fml.ren, fsemA]; rw [fsemA_ren A n W L env p]
  | L, env, .and p q => by
    simp only [Fml.ren, fsemA]; rw [fsemA_ren A n W L env p, fsemA_ren A n W L env q]
  | L, env, .or p q => by
    simp only [Fml.ren, fsemA]; rw [fsemA_ren A n W L env p, fsemA_ren A n W L env q]
  | L, env, .denotes t => by
    simp only [Fml.ren, fsemA, World.ren]; cases W.ref (t.eval env) <;> simp
  | L, env, .exists_ b => by simp [Fml.ren, fsemA, World.ren]
  | L, env, .refIs t b => by
    simp only [Fml.ren, fsemA, World.ren]; exact map_some_ren_iff σ _ b
  | L, env, .coref t u => by
    simp only [Fml.ren, fsemA, World.ren]
    constructor
    · rintro ⟨b, h1, h2⟩
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨c, hc, (map_some_ren_iff σ _ c).mp h2⟩
    · rintro ⟨b, h1, h2⟩
      exact ⟨σ b, by rw [h1]; rfl, by rw [h2]; rfl⟩
  | L, env, .attrIs a t v => by
    simp only [Fml.ren, fsemA, World.ren]
    exact exists_map_iff σ _ (fun b => W.val a b = v)
  | L, env, .constituent X t => by
    simp only [Fml.ren, fsemA, World.ren, Atoms.ren]
    exact exists_map_iff σ _ (fun b => A.constituent X b)
  | L, env, .member X t => by
    simp only [Fml.ren, fsemA, World.ren, Atoms.ren]
    exact exists_map_iff σ _ (fun b => A.member X b)
  | L, env, .inComponent X c t => by
    simp only [Fml.ren, fsemA, World.ren, Atoms.ren]
    exact exists_map_iff σ _ (fun b => A.inComponent X c b)
  | L, env, .reaches t Y l => by
    simp only [Fml.ren, fsemA, World.ren, Atoms.ren]
    exact exists_map_iff σ _ (fun b => A.reaches b Y l)
  | L, env, .law i args => by
    simp only [Fml.ren]
    rw [fsemA, fsemA]
    have hget : (L.map (Law.ren σ))[i]? = (L[i]?).map (Law.ren σ) := List.getElem?_map
    split
    · rename_i lw' hL'
      split
      · rename_i lw hL
        have hlw : lw' = Law.ren σ lw := by
          rw [hget, hL] at hL'; exact (Option.some.inj hL').symm
        have := (List.getElem?_eq_some_iff.mp hL).1
        subst hlw
        rw [← List.map_take]
        exact fsemA_ren A n W (L.take i) _ lw.body
      · rename_i hL
        rw [hget, hL] at hL'; simp at hL'
    · rename_i hL'
      split
      · rename_i lw hL
        rw [hget, hL] at hL'; simp at hL'
      · exact Iff.rfl
  | L, env, .allQ κ p => by
    simp only [Fml.ren, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsemA_ren A n W L _ κ) (fsemA_ren A n W L _ p)
  | L, env, .someQ κ p => by
    simp only [Fml.ren, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsemA_ren A n W L _ κ) (fsemA_ren A n W L _ p)
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem reportHolds_ren (W : World) (r : Report) (p : Policy) :
    reportHolds (World.ren σ W) r p ↔ reportHolds W r p := by
  cases p with
  | record => exact Iff.rfl
  | ifDenotes =>
    simp only [reportHolds, World.ren]
    constructor
    · intro h b hb
      simpa using h (σ b) (by rw [hb]; rfl)
    · intro h b hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa using h c hc
  | strict =>
    simp only [reportHolds, World.ren]
    exact exists_map_iff σ _ (fun b => W.val r.attr b = r.claim)

/-- **Joint admissibility is invariant** under the simultaneous renaming. -/
theorem admissibleA_ren (A : Atoms) (I : InputA) (W : World) :
    AdmissibleA (Atoms.ren σ A) (InputA.ren σ I) (World.ren σ W) ↔ AdmissibleA A I W := by
  have hcons : ∀ c, fsemA (Atoms.ren σ A) I.nDesc (World.ren σ W) (I.laws.map (Law.ren σ)) []
      (Fml.ren σ c) ↔ fsemA A I.nDesc W I.laws [] c := fsemA_ren σ A I.nDesc W I.laws []
  constructor
  · intro h
    refine ⟨fun d => ?_, fun d b hd hb => ?_, fun c hc => ?_, fun r hr => ?_⟩
    · have := h.dom d
      simp only [candOf_ren, World.ren] at this
      exact (List.mem_map_of_injective (Option.map_injective σ.injective)).mp this
    · have := h.exist d (σ b) hd (by simp [World.ren, hb])
      simpa [World.ren] using this
    · exact (hcons c).mp (h.cons _ (List.mem_map_of_mem hc))
    · exact (reportHolds_ren σ W r _).mp (h.rep r hr)
  · intro h
    refine ⟨fun d => ?_, fun d b hd hb => ?_, fun c hc => ?_, fun r hr => ?_⟩
    · simp only [candOf_ren, World.ren]
      exact List.mem_map_of_mem (h.dom d)
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa [World.ren] using h.exist d c hd hc
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact (hcons c').mpr (h.cons c' hc')
    · exact (reportHolds_ren σ W r _).mpr (h.rep r hr)

theorem answerOfA_ren (A : Atoms) (I : InputA) (q : Question) (W : World) :
    answerOfA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) (World.ren σ W) =
      answerOfA A I q W := by
  have h1 : fsemA (Atoms.ren σ A) (InputA.ren σ I).nDesc (World.ren σ W) (InputA.ren σ I).laws []
      (Question.ren σ q).presup ↔ fsemA A I.nDesc W I.laws [] q.presup :=
    fsemA_ren σ A I.nDesc W I.laws [] q.presup
  have h2 : fsemA (Atoms.ren σ A) (InputA.ren σ I).nDesc (World.ren σ W) (InputA.ren σ I).laws []
      (Question.ren σ q).body ↔ fsemA A I.nDesc W I.laws [] q.body :=
    fsemA_ren σ A I.nDesc W I.laws [] q.body
  unfold answerOfA
  by_cases p : fsemA A I.nDesc W I.laws [] q.presup
  · by_cases b : fsemA A I.nDesc W I.laws [] q.body
    · rw [if_pos (h1.mpr p), if_pos (h2.mpr b), if_pos p, if_pos b]
    · rw [if_pos (h1.mpr p), if_neg (fun h => b (h2.mp h)), if_pos p, if_neg b]
  · rw [if_neg (fun h => p (h1.mp h)), if_neg p]

theorem World.ren_symm (W : World) : World.ren σ (World.ren σ.symm W) = W := by
  cases W with
  | mk r e v =>
    simp only [World.ren]
    congr
    · funext d; cases r d <;> simp
    · funext b; simp
    · funext a b; simp

/-- **Every possible answer is invariant.** -/
theorem possibleAnsA_ren (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) a ↔ PossibleAnsA A I q a := by
  constructor
  · rintro ⟨W', hW', ha⟩
    rw [← World.ren_symm σ W'] at hW' ha
    exact ⟨_, (admissibleA_ren σ A I _).mp hW', (answerOfA_ren σ A I q _).symm.trans ha⟩
  · rintro ⟨W, hW, ha⟩
    exact ⟨World.ren σ W, (admissibleA_ren σ A I W).mpr hW, (answerOfA_ren σ A I q W).trans ha⟩

/-- **The semantic verdict is invariant under a simultaneous bearer renaming** of the supplier, the
candidate referents, the bearer literals of constraints, laws and question, and the
interpretations (Foundation Register XW-4, at the supplier-generic scope). -/
theorem semanticAnswerA_ren (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) = semanticAnswerA A I q := by
  unfold semanticAnswerA possSemA
  have e : ∀ a, (@decide (PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) a)
      (Classical.propDecidable _)) = @decide (PossibleAnsA A I q a) (Classical.propDecidable _) :=
    fun a => decide_eq_decide.mpr (possibleAnsA_ren σ A I q a)
  rw [e .yes, e .no, e .inapplicable]

end RegisterRecovery
