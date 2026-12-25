import CascadeMemory.Reference.Locality.AtomMaps
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.List.Basic

/-!
# Renaming the bearers of an input

For a permutation `σ` of bearers, rename simultaneously
* the bearer literals of every formula (`exists_ b`, `refIs t b`), in constraints, laws and the question;
* the candidate referents of every description;
* the atom supplier (its four structural families are read through `σ⁻¹`);
* the interpretations (`ref` composed with `σ`; existence and attribute values read through `σ⁻¹`).

Then meaning (`fsemA_ren`), joint admissibility (`admissibleA_ren`), the answer in each
interpretation (`answerOfA_ren`), every possible answer (`possibleAnsA_ren`) and the semantic verdict
(`semanticAnswerA_ren`) are invariant.  The full language is covered, including `refIs` and `exists_`,
because their bearer literals are renamed with everything else.  When the interpretation alone is renamed,
invariance is proved for the anonymous fragment (`Cascade.fsem_rename`, `Cascade.answerOf_neutral`), and it fails for
`refIs` (`Cascade.refIs_not_neutral`).  The atom supplier here is arbitrary; for the supplier of an organization,
renaming the organization's model renames the supplier (`Org.atoms_ren` in `Organization.lean`).
-/

set_option linter.unusedVariables false

namespace Cascade.Reference.BearerRenaming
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

theorem fsemA_ren (A : Atoms) (n : Nat) (W : World) (L : List Law) (env : List Nat) (φ : Fml) :
    fsemA (Atoms.ren σ A) n (World.ren σ W) (L.map (Law.ren σ)) env (Fml.ren σ φ) ↔ fsemA A n W L env φ := by
  refine fsemA_atomMap (T := Fml.ren σ) (P := fun _ => True) (D := Eq) {} (fun _ => rfl)
    (fun a ha _ env env' he L L' => ?_) L env env φ (fun _ _ _ lw _ => atomwise_true lw.body) (fun _ => rfl)
    (atomwise_true φ)
  cases a <;> simp only [Atomic] at ha <;> simp only [Fml.ren, fsemA, he, World.ren, Atoms.ren]
  case denotes t => simp
  case exists_ b => simp
  case refIs t b => exact map_some_ren_iff σ _ b
  case coref t u => cases W.ref (t.eval env) <;> cases W.ref (u.eval env) <;> simp
  case attrIs a t v => exact exists_map_iff σ _ (fun b => W.val a b = v)
  case constituent X t => exact exists_map_iff σ _ (fun b => A.constituent X b)
  case member X t => exact exists_map_iff σ _ (fun b => A.member X b)
  case inComponent X c t => exact exists_map_iff σ _ (fun b => A.inComponent X c b)
  case reaches t Y l => exact exists_map_iff σ _ (fun b => A.reaches b Y l)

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

theorem possibleAnsA_ren (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) a ↔ PossibleAnsA A I q a := by
  constructor
  · rintro ⟨W', hW', ha⟩
    rw [← World.ren_symm σ W'] at hW' ha
    exact ⟨_, (admissibleA_ren σ A I _).mp hW', (answerOfA_ren σ A I q _).symm.trans ha⟩
  · rintro ⟨W, hW, ha⟩
    exact ⟨World.ren σ W, (admissibleA_ren σ A I W).mpr hW, (answerOfA_ren σ A I q W).trans ha⟩

theorem semanticAnswerA_ren (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) = semanticAnswerA A I q := by
  unfold semanticAnswerA possSemA
  have e : ∀ a, (@decide (PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) a)
      (Classical.propDecidable _)) = @decide (PossibleAnsA A I q a) (Classical.propDecidable _) :=
    fun a => decide_eq_decide.mpr (possibleAnsA_ren σ A I q a)
  rw [e .yes, e .no, e .inapplicable]

end Cascade.Reference.BearerRenaming
