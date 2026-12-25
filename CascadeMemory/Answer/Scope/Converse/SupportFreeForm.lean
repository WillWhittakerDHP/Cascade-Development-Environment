import CascadeMemory.Answer.Scope.Converse.PremiseFamilies

/-!
# The scope label without supports

For a premise-family catalogue, `SuppIn q K` says that the kept question `keep q K` has the reply's answer
(`suppIn_iff_correct`).  So `label_iff` is a statement about the two comparison runs (`label_iff_runs`).  A
premise-family catalogue makes every kept question functional (`famCat_functional`).  Without premises every `K`
contains a support (`suppIn_of_size_zero`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.Scope.Converse.SupportFreeForm
open Cascade Cascade.Answer Cascade.Support Converse

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S}

theorem famCat_functional (F : FamCat S C) (q : S.Q) (K : ℕ → Bool) (a b : S.A)
    (ha : S.Correct (C.keep q K) a) (hb : S.Correct (C.keep q K) b) : a = b := by
  rw [(F.correct q K a).1 ha, (F.correct q K b).1 hb]

theorem suppIn_iff_correct (F : FamCat S C) {q : S.Q} {K : ℕ → Bool} {a : S.A} (ha : S.Correct q a) :
    F.SuppIn q K ↔ S.Correct (C.keep q K) a := by
  have hc : S.Correct (C.keep q K) (F.enc q (Field (fam (F.base q) (F.prem q)
      {i | i < C.size q ∧ K i = true}) (F.ask q))) := (F.correct q K _).2 rfl
  rw [← run_eq_iff F ha hc]
  constructor
  · intro h; rw [← h]; exact hc
  · intro h; exact famCat_functional F q K _ _ hc h

theorem label_iff_runs (F : FamCat S C) {p : S.Policy} {q : S.Q} {tags : List Status} {a : S.A}
    {r : S.Id} (h : S.askWith p q = .answered a r)
    (hna : ∀ w, (Setting.askScoped C p q tags).scope ≠ .notAnalysed w) :
    (((Setting.askScoped C p q tags).scope = .onlyWarranted ∨
        (Setting.askScoped C p q tags).scope = .warranted) ↔ S.Correct (C.keep q (warrantedSet tags)) a) ∧
    ((∃ b, (Setting.askScoped C p q tags).scope = .restsOnAdded b) ↔
        ¬ S.Correct (C.keep q (unaddedSet tags)) a) ∧
    ((∃ b, (Setting.askScoped C p q tags).scope = .dependsOnUnclassified b) ↔
        (¬ S.Correct (C.keep q (warrantedSet tags)) a ∧ S.Correct (C.keep q (unaddedSet tags)) a)) := by
  have ha := Setting.askWith_sound h
  rw [← suppIn_iff_correct F ha, ← suppIn_iff_correct F ha]
  exact label_iff F h hna

theorem suppIn_of_size_zero (F : FamCat S C) {q : S.Q} (hz : C.size q = 0) (K : ℕ → Bool) :
    F.SuppIn q K := by
  have : Excludes (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ {i | i < C.size q ∧ K i = true} := by
    rw [← field_eq_iff_excludes]
    unfold FamCat.fullField
    congr 2
    ext i; simp [hz]
  exact (excludes_iff_suppIn F q K).1 this

end Cascade.Answer.Scope.Converse.SupportFreeForm
