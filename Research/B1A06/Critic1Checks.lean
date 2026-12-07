import Research.B1A06.ScopeInstances
import Research.B1A06.FallbackCoverage

/-!
# B1A06Critic1 — critic-1's checks on two B1-A06 records

(Check with `lean_check` listing ScopeConverse, ScopeInstances, FallbackCoverage and this file together.)

1. `suppIn_iff_correct`: for a premise-family catalogue, `SuppIn q K` says exactly that the kept question
   `keep q K` has the reply's answer.  So `label_iff` is equivalent to a support-free statement about the
   two comparison runs (`label_iff_runs`); the support vocabulary is a faithful re-description.
2. `famCat_functional`: a premise-family catalogue makes every kept question functional, so "no
   functionality assumption is used" means "none beyond the one built into `FamCat.correct`".
3. `famCat_correct_exists`: every kept question has a correct answer.
4. `suppIn_of_size_zero`: boundary case, no premises.
5. `#eval`s: which account claims name a fallback route.
-/

set_option linter.unusedSectionVars false

namespace B1A06Critic1
open Cascade Cascade.Answer Cascade.Support B1A06.ScopeConverse

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S}

theorem famCat_functional (F : FamCat S C) (q : S.Q) (K : ℕ → Bool) (a b : S.A)
    (ha : S.Correct (C.keep q K) a) (hb : S.Correct (C.keep q K) b) : a = b := by
  rw [(F.correct q K a).1 ha, (F.correct q K b).1 hb]

theorem famCat_correct_exists (F : FamCat S C) (q : S.Q) (K : ℕ → Bool) :
    ∃ a, S.Correct (C.keep q K) a :=
  ⟨_, (F.correct q K _).2 rfl⟩

/-- **Support location in the kept premises is exactly "the kept question has the reply's answer".** -/
theorem suppIn_iff_correct (F : FamCat S C) {q : S.Q} {K : ℕ → Bool} {a : S.A} (ha : S.Correct q a) :
    F.SuppIn q K ↔ S.Correct (C.keep q K) a := by
  have hc : S.Correct (C.keep q K) (F.enc q (Field (fam (F.base q) (F.prem q)
      {i | i < C.size q ∧ K i = true}) (F.ask q))) := (F.correct q K _).2 rfl
  rw [← run_eq_iff F ha hc]
  constructor
  · intro h; rw [← h]; exact hc
  · intro h; exact famCat_functional F q K _ _ hc h

/-- **The support-free form of `label_iff`.** -/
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

/-- Boundary: with no premises, `SuppIn` holds for every `K`. -/
theorem suppIn_of_size_zero (F : FamCat S C) {q : S.Q} (hz : C.size q = 0) (K : ℕ → Bool) :
    F.SuppIn q K := by
  have : Excludes (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ {i | i < C.size q ∧ K i = true} := by
    rw [← field_eq_iff_excludes]
    unfold FamCat.fullField
    congr 2
    ext i; simp [hz]
  exact (excludes_iff_suppIn F q K).1 this

end B1A06Critic1

open Cascade.Answer in
#eval (Setting.Account.polar.classes.map fun c =>
  ((Setting.Account.polar.claim c).route?.map fun r => (PolarRoute.info r).fallback))
open Cascade.Answer in
#eval (Setting.Account.which.classes.map fun c =>
  ((Setting.Account.which.claim c).route?.map fun r => (WhichRoute.info r).fallback))
open Cascade.Answer in
#eval (Setting.Account.request.classes.map fun c =>
  ((Setting.Account.request.claim c).route?.map fun r => (RequestRoute.info r).fallback))
open Cascade.Answer in
#eval (Setting.Account.supplied.classes.map fun c =>
  ((Setting.Account.supplied.claim c).route?.map fun r => (SuppliedRoute.info r).fallback))
