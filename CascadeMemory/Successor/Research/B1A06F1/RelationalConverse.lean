import Research.B1A06.ScopeConverse
import Research.B1A06F1.RelationalKeep
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope

/-!
# B1-A06 (formalizer-1) — the relational scope converse, unconditionally

`B1A06.ScopeConverse.relational_label_iff` (Research/B1A06/ScopeInstances.lean, lab/b1a06 @ 00b8867f)
assumes the report is not `notAnalysed`.  `B1A06F1.relational_scope_ne_notAnalysed` discharges that
hypothesis for every relational question.

The lab's checker builds only one level of local imports, so `ScopeInstances` (which itself imports
`ScopeConverse`) cannot be imported here.  The relational half of `ScopeInstances` (`possOf`,
`possOf_has`, `ofPoss_possOf_inj`, `relationalFamCat`) is therefore copied verbatim below, in the
namespace `B1A06F1.Copy`, on top of the imported `B1A06.ScopeConverse` (`FamCat`, `label_iff`), with the
same foundation imports as `ScopeInstances`.  The intended one-line combination against the original is

  `B1A06.ScopeConverse.relational_label_iff h (fun w => relational_scope_ne_notAnalysed _ a tags w)`.
-/

set_option linter.unusedSectionVars false

namespace B1A06F1.Copy
open Cascade Cascade.Answer Cascade.Support B1A06.ScopeConverse

open Classical in
/-- The possible-answer set of a set of answers (copied from `B1A06.ScopeConverse.possOf`). -/
noncomputable def possOf (X : Set Ans) : Poss :=
  ⟨decide (.yes ∈ X), decide (.no ∈ X), decide (.inapplicable ∈ X)⟩

theorem possOf_has (X : Set Ans) (b : Ans) : (possOf X).has b = true ↔ b ∈ X := by
  cases b <;> simp [possOf, Poss.has]

theorem ofPoss_possOf_inj (X Y : Set Ans) (h : Verdict.ofPoss (possOf X) = Verdict.ofPoss (possOf Y)) :
    X = Y := by
  have h' := congrArg Verdict.toPoss h
  rw [Verdict.toPoss_ofPoss, Verdict.toPoss_ofPoss] at h'
  ext b
  rw [← possOf_has X b, ← possOf_has Y b, h']

/-- The relational catalogue is a premise-family catalogue (copied from
`B1A06.ScopeConverse.relationalFamCat`). -/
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

/-- **The relational scope label is the location of the supports, with no `notAnalysed` hypothesis**:
for every answered relational question (default policy), the scope is `onlyWarranted`/`warranted` iff
the warranted premises contain a support, `restsOnAdded` iff the unadded premises contain none, and
`dependsOnUnclassified` iff only the unadded ones do. -/
theorem relational_label_iff_unconditional {a : RelationalAsk} {tags : List Status} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith Setting.relational.default a = .answered v r) :
    (((askRelationalScoped a tags).scope = .onlyWarranted ∨ (askRelationalScoped a tags).scope = .warranted) ↔
        relationalFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .restsOnAdded b) ↔
        ¬ relationalFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ relationalFamCat.SuppIn a (warrantedSet tags) ∧ relationalFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff relationalFamCat h
    (fun w => B1A06F1.relational_scope_ne_notAnalysed Setting.relational.default a tags w)

end B1A06F1.Copy
