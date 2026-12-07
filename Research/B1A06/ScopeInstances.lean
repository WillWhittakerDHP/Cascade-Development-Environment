import Research.B1A06.ScopeConverse
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope

/-!
# B1A06.ScopeInstances — the relational and the supplied catalogues are premise-family catalogues

So `B1A06.ScopeConverse.label_iff` applies to both Book I settings with a catalogue: for relational
questions (constraint sentences as premises, the constraint-free model as background) and for reference
questions over declared suppliers (constraints then reports as premises; background: the declared
suppliers, candidate lists and existence), the scope label of an answered, fully analysed report is
exactly the location of the supports of the reply's exclusion.  No "listed" hypothesis is used.
-/

set_option linter.unusedSectionVars false

namespace B1A06.ScopeConverse
open Cascade Cascade.Answer Cascade.Support Cascade.Reference

open Classical in
/-- The possible-answer set of a set of answers. -/
noncomputable def possOf (X : Set Ans) : Poss :=
  ⟨decide (.yes ∈ X), decide (.no ∈ X), decide (.inapplicable ∈ X)⟩

theorem possOf_has (X : Set Ans) (b : Ans) : (possOf X).has b = true ↔ b ∈ X := by
  cases b <;> simp [possOf, Poss.has]

/-- A verdict determines its set of possible answers. -/
theorem ofPoss_possOf_inj (X Y : Set Ans) (h : Verdict.ofPoss (possOf X) = Verdict.ofPoss (possOf Y)) :
    X = Y := by
  have h' := congrArg Verdict.toPoss h
  rw [Verdict.toPoss_ofPoss, Verdict.toPoss_ofPoss] at h'
  ext b
  rw [← possOf_has X b, ← possOf_has Y b, h']

/-! ## The relational catalogue -/

/-- **The relational catalogue is a premise-family catalogue.** -/
noncomputable def relationalFamCat : FamCat Setting.relational relationalCatalogue where
  M a := Language.Interp (codedSig a.arity) ℕ
  B _ := Ans
  base a := (a.family.keepConstraints (fun _ => false)).denote
  prem a i J := ∀ h : i < a.family.constraints.length,
    Language.sat J Language.Assign.empty a.family.constraints[i]
  ask a := a.q.answer
  enc _ X := Verdict.ofPoss (possOf X)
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
  enc _ X := Verdict.ofPoss (possOf X)
  enc_inj _ X Y h := ofPoss_possOf_inj X Y h
  correct a K v := by
    show SuppliedCorrect (a.keepPremises K) v ↔ _
    unfold SuppliedCorrect
    have : semanticAnswerOver (a.keepPremises K).family.denote (a.keepPremises K).input (a.keepPremises K).q =
        Verdict.ofPoss (possOf (Field (fam {x : Atoms × World | x.1 ∈ a.family.denote ∧
          AdmissibleA x.1 (keepInputPremises a.input (fun _ => false)) x.2} (suppliedPrem a.input)
          {i | i < suppliedCatalogue.size a ∧ K i = true}) (fun x => answerOfA x.1 a.input a.q x.2))) := by
      unfold semanticAnswerOver
      apply ofPoss_eq_of_has
      intro b
      rw [possSemOver_has, possOf_has, Field.mem_iff]
      show PossibleAnsOver a.family.denote (keepInputPremises a.input K) a.q b ↔ _
      constructor
      · rintro ⟨A, hA, W, hW, hb⟩
        exact ⟨(A, W), (mem_fam_supplied _ _ _ _).2 ⟨hA, hW⟩, hb⟩
      · rintro ⟨x, hx, hb⟩
        obtain ⟨hA, hW⟩ := (mem_fam_supplied _ _ _ _).1 hx
        exact ⟨x.1, hA, x.2, hW, hb⟩
    rw [this]

/-! ## The converse, stated for the two settings -/

/-- **Relational questions**: the scope label of an answered, fully analysed report is the location of
the supports (no "listed" hypothesis). -/
theorem relational_label_iff {a : RelationalAsk} {tags : List Status} {v : Verdict} {r : RelationalRoute}
    (h : Setting.relational.askWith Setting.relational.default a = .answered v r)
    (hna : ∀ w, (askRelationalScoped a tags).scope ≠ .notAnalysed w) :
    (((askRelationalScoped a tags).scope = .onlyWarranted ∨ (askRelationalScoped a tags).scope = .warranted) ↔
        relationalFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .restsOnAdded b) ↔
        ¬ relationalFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ relationalFamCat.SuppIn a (warrantedSet tags) ∧ relationalFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff relationalFamCat h hna

/-- **Reference questions over declared suppliers**: the same, with constraints and reports as premises. -/
theorem supplied_label_iff {a : SuppliedAsk} {tags : List Status} {v : Verdict} {r : SuppliedRoute}
    (h : Setting.supplied.askWith Setting.supplied.default a = .answered v r)
    (hna : ∀ w, (askSuppliedScoped a tags).scope ≠ .notAnalysed w) :
    (((askSuppliedScoped a tags).scope = .onlyWarranted ∨ (askSuppliedScoped a tags).scope = .warranted) ↔
        suppliedFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askSuppliedScoped a tags).scope = .restsOnAdded b) ↔
        ¬ suppliedFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askSuppliedScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ suppliedFamCat.SuppIn a (warrantedSet tags) ∧ suppliedFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff suppliedFamCat h hna

end B1A06.ScopeConverse
