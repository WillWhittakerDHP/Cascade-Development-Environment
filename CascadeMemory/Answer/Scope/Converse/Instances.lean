import CascadeMemory.Answer.Scope.Converse.PremiseFamilies
import Cascade.Answer.PolarScope
import Cascade.Answer.Readings
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope

/-!
# The polar, relational and supplied catalogues are premise-family catalogues

So `Cascade.Answer.Scope.Converse.label_iff` and the reading of single removals in `SingleRemoval` apply to them.  The
premises are the constraints and then the reports for polar questions, over the candidate lists and existence as
background; the constraint sentences for relational questions, over the constraint-free model; and the constraints and
then the reports for reference questions over declared suppliers, with those suppliers in the background.  Families need
not be listed.  For a relational question the answer field of the kept premises is the field of the question over the
family with the kept constraints (`relational_keptField`, `relational_fullField`), and two families give a question the
same verdict iff they give it the same field (`verdict_eq_iff_field_eq`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.Scope.Converse
open Cascade Cascade.Answer Cascade.Support Cascade.Reference

open Classical in
/-- The possible-answer set of a set of answers. -/
noncomputable def possOf (X : Set Ans) : Poss :=
  ⟨decide (.yes ∈ X), decide (.no ∈ X), decide (.inapplicable ∈ X)⟩

theorem possOf_has (X : Set Ans) (b : Ans) : (Converse.possOf X).has b = true ↔ b ∈ X := by
  cases b <;> simp [Converse.possOf, Poss.has]

theorem ofPoss_possOf_inj (X Y : Set Ans)
    (h : Verdict.ofPoss (Converse.possOf X) = Verdict.ofPoss (Converse.possOf Y)) :
    X = Y := by
  have h' := congrArg Verdict.toPoss h
  rw [Verdict.toPoss_ofPoss, Verdict.toPoss_ofPoss] at h'
  ext b
  rw [← Converse.possOf_has X b, ← Converse.possOf_has Y b, h']

theorem space_verdict_eq {X Sig : Type} (S : Readings.Space X Sig Ans) (M : X → Sig) :
    S.verdict M = Verdict.ofPoss (Converse.possOf (S.field M)) := rfl

theorem verdict_eq_iff_field_eq {σ : Language.Signature} {E : Type} (q : Language.Question σ)
    (Γ Γ' : Set (Language.Interp σ E)) : q.verdict Γ = q.verdict Γ' ↔ q.field Γ = q.field Γ' := by
  refine ⟨fun h => ?_, q.verdict_eq_of_field_eq⟩
  have hp : q.poss Γ = q.poss Γ' := by
    simpa only [Language.Question.verdict, Verdict.toPoss_ofPoss] using congrArg Verdict.toPoss h
  ext b
  rw [← Language.Question.poss_has_iff, ← Language.Question.poss_has_iff, hp]

/-! ## The polar catalogue -/

/-- The premises of a polar question at an interpretation: the constraints, then the reports, each under its
source's policy. -/
def polarPrem (I : Input) (i : ℕ) (W : World) : Prop :=
  (∀ h : i < I.constraints.length, fsem I W I.laws [] I.constraints[i]) ∧
  (∀ j (h : j < I.reports.length), i = I.constraints.length + j →
      reportHolds W I.reports[j] (I.policyOf I.reports[j].source))

theorem mem_fam_polar (a : PolarAsk) (K : ℕ → Bool) (W : World) :
    W ∈ fam {W | Admissible (a.keepPremises fun _ => false).I W} (polarPrem a.I)
        {i | i < polarCatalogue.size a ∧ K i = true} ↔ Admissible (a.keepPremises K).I W := by
  have hz : polarCatalogue.size a = a.I.constraints.length + a.I.reports.length := rfl
  simp only [fam, Set.mem_ofPred_eq]
  rw [admissible_keepPremises_iff, admissible_keepPremises_iff, hz]
  constructor
  · rintro ⟨⟨h1, h2, -, -⟩, h⟩
    exact ⟨h1, h2, fun i hi hK => (h i ⟨by omega, hK⟩).1 hi, fun j hj hK => (h _ ⟨by omega, hK⟩).2 j hj rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, by simp, by simp⟩, fun i hi => ⟨fun h => h3 i h hi.2, fun j h e => ?_⟩⟩
    subst e; exact h4 j h hi.2

/-- **The polar catalogue is a premise-family catalogue.** -/
noncomputable def polarFamCat : FamCat Setting.polar polarCatalogue where
  M _ := World
  B _ := Ans
  base a := {W | Admissible (a.keepPremises fun _ => false).I W}
  prem a := polarPrem a.I
  ask a W := answerOf a.I a.q W
  enc _ X := Verdict.ofPoss (Converse.possOf X)
  enc_inj _ X Y h := ofPoss_possOf_inj X Y h
  correct a K v := by
    change v = semanticAnswer (a.keepPremises K).I a.q ↔ _
    have ha : ∀ W, answerOf (a.keepPremises K).I a.q W = answerOf a.I a.q W := fun W => by
      unfold answerOf
      rw [propext (fsem_keepPremises a K W _ [] a.q.presup), propext (fsem_keepPremises a K W _ [] a.q.body)]
      rfl
    have : semanticAnswer (a.keepPremises K).I a.q =
        Verdict.ofPoss (Converse.possOf (Field (fam {W | Admissible (a.keepPremises fun _ => false).I W}
          (polarPrem a.I) {i | i < polarCatalogue.size a ∧ K i = true}) (answerOf a.I a.q))) := by
      unfold semanticAnswer
      apply ofPoss_eq_of_has
      intro b
      rw [possSem_has, Converse.possOf_has, Field.mem_iff]
      exact exists_congr fun W => and_congr (mem_fam_polar a K W).symm (by rw [ha W])
    rw [this]

/-! ## The relational catalogue -/

/-- **The relational catalogue is a premise-family catalogue.** -/
noncomputable def relationalFamCat : FamCat Setting.relational relationalCatalogue where
  M a := Language.Interp (codedSig a.arity) ℕ
  B _ := Ans
  base a := (a.family.keepConstraints (fun _ => false)).denote
  prem a i J := ∀ h : i < a.family.constraints.length,
    Language.sat J Language.Assign.empty a.family.constraints[i]
  ask a := a.q.answer
  enc _ X := Verdict.ofPoss (Converse.possOf X)
  enc_inj _ X Y h := ofPoss_possOf_inj X Y h
  correct a K v := by
    show RelationalCorrect (a.keepPremises K) v ↔ _
    rw [keepPremises_correct_iff]
    have hden : (a.family.keepConstraints K).denote =
        fam (a.family.keepConstraints (fun _ => false)).denote
          (fun i J => ∀ h : i < a.family.constraints.length,
            Language.sat J Language.Assign.empty a.family.constraints[i])
          {i | i < a.family.constraints.length ∧ K i = true} := by
      ext J
      rw [mem_keepConstraints_denote]
      simp only [fam, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hb, hk⟩
        exact ⟨hb, fun i hi h => hk i h hi.2⟩
      · rintro ⟨hb, hk⟩
        exact ⟨hb, fun i h hK => hk i ⟨h, hK⟩ h⟩
    rw [hden]
    rfl

theorem relational_fullField (a : RelationalAsk) :
    relationalFamCat.fullField a = a.q.field a.family.denote := by
  have h := (relationalFamCat.correct a (fun _ => true) (a.q.verdict a.family.denote)).1
    (by rw [relationalCatalogue.keep_all]; rfl)
  exact (ofPoss_possOf_inj _ _ h).symm

theorem relational_keptField (a : RelationalAsk) (K : ℕ → Bool) :
    relationalFamCat.keptField a K = a.q.field (a.family.keepConstraints K).denote :=
  (ofPoss_possOf_inj _ _ ((relationalFamCat.correct a K _).1 ((keepPremises_correct_iff a K _).2 rfl))).symm
/-! ## The supplied catalogue -/

/-- The premises of a supplied question at a pair (supplier, interpretation): premise `i` below the
number of constraints is that constraint; premise `c + j` is the `j`-th report under its policy. -/
def suppliedPrem (I : InputA) (i : ℕ) (x : Atoms × World) : Prop :=
  (∀ h : i < I.constraints.length, fsemA x.1 I.nDesc x.2 I.laws [] I.constraints[i]) ∧
  (∀ j (h : j < I.reports.length), i = I.constraints.length + j →
      reportHolds x.2 I.reports[j] (I.policyOf I.reports[j].source))

theorem mem_fam_supplied (𝒜 : Set Atoms) (I : InputA) (K : ℕ → Bool) (x : Atoms × World) :
    x ∈ fam {x : Atoms × World | x.1 ∈ 𝒜 ∧ AdmissibleA x.1 (keepInputPremises I (fun _ => false)) x.2}
        (suppliedPrem I) {i | i < I.constraints.length + I.reports.length ∧ K i = true} ↔
      x.1 ∈ 𝒜 ∧ AdmissibleA x.1 (keepInputPremises I K) x.2 := by
  simp only [fam, Set.mem_ofPred_eq]
  rw [admissibleA_keepPremises_iff, admissibleA_keepPremises_iff]
  constructor
  · rintro ⟨⟨hA, hdom, hex, -, -⟩, hk⟩
    refine ⟨hA, hdom, hex, fun i h hK => (hk i ⟨by omega, hK⟩).1 h, fun j h hK => ?_⟩
    exact (hk (I.constraints.length + j) ⟨by omega, hK⟩).2 j h rfl
  · rintro ⟨hA, hdom, hex, hc, hr⟩
    refine ⟨⟨hA, hdom, hex, fun i _ hK => by simp at hK, fun j _ hK => by simp at hK⟩, ?_⟩
    rintro i ⟨hi, hK⟩
    refine ⟨fun h => hc i h hK, fun j h hij => ?_⟩
    subst hij
    exact hr j h hK

/-- **The supplied catalogue is a premise-family catalogue**, over pairs (supplier, interpretation). -/
noncomputable def suppliedFamCat : FamCat Setting.supplied suppliedCatalogue where
  M _ := Atoms × World
  B _ := Ans
  base a := {x | x.1 ∈ a.family.denote ∧ AdmissibleA x.1 (keepInputPremises a.input (fun _ => false)) x.2}
  prem a := suppliedPrem a.input
  ask a x := answerOfA x.1 a.input a.q x.2
  enc _ X := Verdict.ofPoss (Converse.possOf X)
  enc_inj _ X Y h := ofPoss_possOf_inj X Y h
  correct a K v := by
    show SuppliedCorrect (a.keepPremises K) v ↔ _
    unfold SuppliedCorrect
    have : semanticAnswerOver (a.keepPremises K).family.denote (a.keepPremises K).input (a.keepPremises K).q =
        Verdict.ofPoss (Converse.possOf (Field (fam {x : Atoms × World | x.1 ∈ a.family.denote ∧
          AdmissibleA x.1 (keepInputPremises a.input (fun _ => false)) x.2} (suppliedPrem a.input)
          {i | i < suppliedCatalogue.size a ∧ K i = true}) (fun x => answerOfA x.1 a.input a.q x.2))) := by
      unfold semanticAnswerOver
      apply ofPoss_eq_of_has
      intro b
      rw [possSemOver_has, Converse.possOf_has, Field.mem_iff]
      show PossibleAnsOver a.family.denote (keepInputPremises a.input K) a.q b ↔ _
      constructor
      · rintro ⟨A, hA, W, hW, hb⟩
        exact ⟨(A, W), (mem_fam_supplied _ _ _ _).2 ⟨hA, hW⟩, hb⟩
      · rintro ⟨x, hx, hb⟩
        obtain ⟨hA, hW⟩ := (mem_fam_supplied _ _ _ _).1 hx
        exact ⟨x.1, hA, x.2, hW, hb⟩
    rw [this]

end Cascade.Answer.Scope.Converse
