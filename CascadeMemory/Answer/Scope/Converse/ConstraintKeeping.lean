import Cascade.Answer.RelationalScope
import CascadeMemory.Answer.Scope.Converse.Instances

/-!
# Keeping constraints never turns a relational answer into a refusal

If a relational question is answered under a policy, then so is, under the same policy, the question with any subset of
its constraints kept (`relational_keep_answered`).  So the scope of a relational report is never `notAnalysed`
(`relational_scope_ne_notAnalysed`), no ablation is `notRun` (`relational_ablation_ne_notRun`), and the scope label of
an answered relational question says where the supports lie without a further hypothesis (`relational_label_iff`).

Validation and the implication class are closed under keeping a subset of the constraints (`validate_keep`,
`implicationApplies_keep`), and the open tuples, hence the allowance test of the enumeration, do not depend on the
constraints.
-/

namespace Cascade.Answer.Scope.Converse.Relational
open Cascade Cascade.Answer Cascade.Language

/-! ## Lists -/

theorem keepFrom_all_of_all {α : Type} (P : α → Bool) (K : ℕ → Bool) (n : ℕ) (l : List α)
    (h : l.all P = true) : (keepFrom K n l).all P = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx; exact h x (keepFrom_sublist n l hx)

theorem asImplications_keepFrom {σ : Signature} (T : Table σ) (K : ℕ → Bool) :
    ∀ (n : ℕ) (cs : List (Formula σ)) (Ks : List (Implication σ ℕ)), asImplications T cs = some Ks →
      asImplications T (keepFrom K n cs) = some (keepFrom K n Ks)
  | _, [], Ks, h => by
    simp only [asImplications, Option.some.injEq] at h; subst h; rfl
  | n, c :: cs, Ks, h => by
    simp only [asImplications] at h
    split at h
    · rename_i i Ks' hi hKs'
      cases h
      have ih := asImplications_keepFrom T K (n + 1) cs Ks' hKs'
      by_cases hK : K n = true
      · simp only [keepFrom, hK, ite_true, asImplications, hi, ih]
      · simp only [keepFrom, hK, Bool.false_eq_true, ite_false, ih]
    · cases h

theorem reach_mono {α : Type} [DecidableEq α] {L L' : List (α × α)} (hL : ∀ x ∈ L', x ∈ L)
    (S : List α) {x : α} (h : x ∈ Reach.reach L' S) : x ∈ Reach.reach L S := by
  rw [Reach.mem_reach_iff] at h ⊢
  intro X hX hS
  exact h X (fun p hp => hX p (hL p hp)) hS

theorem fits_mono {σ : Signature} [DecidableEq σ.rel] {Ks Ks' : List (Implication σ ℕ)}
    (hsub : ∀ i ∈ Ks', i ∈ Ks) (φ : Formula σ) (h : IntervalSpec.fits Ks φ = true) :
    IntervalSpec.fits Ks' φ = true := by
  simp only [IntervalSpec.fits, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro r hr hrise
  apply h r hr
  unfold IntervalSpec.rising at hrise ⊢
  refine reach_mono (fun x hx => ?_) _ hrise
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map.2 ⟨i, hsub i hi, rfl⟩

/-- The interval supply with only the kept constraints. -/
def keepSpec {σ : Signature} (K : ℕ → Bool) (V : IntervalSpec σ) : IntervalSpec σ :=
  ⟨V.known, V.openTuples, keepFrom K 0 V.constraints⟩

theorem implicationApplies_keep {σ : Signature} [DecidableEq σ.rel] (V : IntervalSpec σ) (K : ℕ → Bool)
    (q : Language.Question σ) (h : V.implicationApplies q = true) : (keepSpec K V).implicationApplies q = true := by
  unfold IntervalSpec.implicationApplies at h ⊢
  split at h
  · cases h
  · rename_i Ks hKs
    have hK' : (keepSpec K V).implications = some (keepFrom K 0 Ks) :=
      asImplications_keepFrom V.known K 0 V.constraints Ks hKs
    rw [hK']
    have hsub : ∀ i ∈ keepFrom K 0 Ks, i ∈ Ks := fun i hi => keepFrom_sublist 0 Ks hi
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨fits_mono hsub _ h.1.1, fits_mono hsub _ h.1.2⟩, fits_mono hsub _ h.2⟩

/-! ## The relational question -/

theorem validate_keep (a : RelationalAsk) (K : ℕ → Bool) (h : validateRelational a = none) :
    validateRelational (relationalCatalogue.keep a K) = none := by
  unfold validateRelational at h ⊢
  have hok : relationalOK a = true := by
    by_contra hn; simp [hn] at h
  have hok' : relationalOK (relationalCatalogue.keep a K) = true := by
    unfold relationalOK at hok ⊢
    simp only [Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1, ?_⟩
    show (a.family.keepConstraints K).constraints.all _ = true
    rw [RelationalFamily.constraints_keep]
    exact keepFrom_all_of_all _ K 0 _ hok.2
  simp [hok']

theorem validate_of_answered {p : RelationalPolicy} {a : RelationalAsk} {v : Verdict} {r : RelationalRoute}
    (h : Setting.relational.askWith p a = .answered v r) : validateRelational a = none := by
  cases hv : validateRelational a with
  | none => rfl
  | some d =>
    have := Setting.askWith_invalid (S := Setting.relational) (p := p) (q := a) hv
    rw [h] at this; cases this

theorem openCount_le_of_answered {p : RelationalPolicy} {a : RelationalAsk} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith p a = .answered v r)
    (hni : relationalImplicationCls a = false) : a.openCount ≤ p.openTuples := by
  obtain ⟨rt, hm, -, hc, he⟩ := Setting.askWith_inherits h
  change rt ∈ relationalRoutes p.openTuples at hm
  simp only [relationalRoutes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · -- listed: then openCount = 0
    change relationalListedCls a = true at hc
    unfold relationalListedCls at hc
    unfold RelationalAsk.openCount
    split <;> simp_all
  · change relationalExtremalCls a = true at hc
    have := extremal_within_implication a hc
    rw [hni] at this; cases this
  · change relationalImplicationCls a = true at hc
    rw [hni] at hc; cases hc
  · change relationalEnumeratedExec p.openTuples a = .answer v at he
    unfold relationalEnumeratedExec at he
    unfold RelationalAsk.openCount
    split at he
    · cases he
    · rename_i V hV
      split at he
      · rename_i w hw
        exact (V.enumVerdict_isSome_iff p.openTuples a.q).1 (by rw [hw]; rfl)
      · cases he

theorem answered_of_implicationCls (p : RelationalPolicy) (a : RelationalAsk)
    (hv : validateRelational a = none) (hc : relationalImplicationCls a = true) :
    ∃ v r, Setting.relational.askWith p a = .answered v r := by
  have hA : Setting.relational.AnswersAt p .implication a := by
    refine ⟨hv, relationalImplicationRoute, by simp [Setting.relational, relationalRoutes], rfl, hc,
      fun d hd => ?_⟩
    obtain ⟨v, hv'⟩ := relationalImplication_answers a hc
    change relationalImplicationExec a = _ at hd
    rw [hv'] at hd; cases hd
  exact hA.reply

theorem answered_of_enumerated (p : RelationalPolicy) (a : RelationalAsk)
    (hv : validateRelational a = none) (hc : relationalEnumeratedCls a = true)
    (hle : a.openCount ≤ p.openTuples) :
    ∃ v r, Setting.relational.askWith p a = .answered v r := by
  have hA : Setting.relational.AnswersAt p .enumerated a := by
    refine ⟨hv, relationalEnumeratedRoute p.openTuples, by simp [Setting.relational, relationalRoutes],
      rfl, hc, fun d hd => ?_⟩
    obtain ⟨v, hv'⟩ := relationalEnumerated_answers p.openTuples a hc hle
    change relationalEnumeratedExec _ a = _ at hd
    rw [hv'] at hd; cases hd
  exact hA.reply

theorem answered_of_listed (p : RelationalPolicy) (a : RelationalAsk)
    (hv : validateRelational a = none) (hc : relationalListedCls a = true) :
    ∃ v r, Setting.relational.askWith p a = .answered v r := by
  have hA : Setting.relational.AnswersAt p .listed a := by
    refine ⟨hv, relationalListedRoute, List.mem_cons_self .., rfl, hc, fun d hd => ?_⟩
    obtain ⟨v, hv'⟩ := relationalListed_answers a hc
    change relationalListedExec a = _ at hd
    rw [hv'] at hd; cases hd
  exact hA.reply

theorem relational_keep_answered {p : RelationalPolicy} {a : RelationalAsk} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith p a = .answered v r) (K : ℕ → Bool) :
    ∃ v' r', Setting.relational.askWith p (relationalCatalogue.keep a K) = .answered v' r' := by
  have hv := validate_keep a K (validate_of_answered h)
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam with
  | listed L =>
    exact answered_of_listed p _ hv rfl
  | interval V =>
    by_cases hi : V.implicationApplies q = true
    · exact answered_of_implicationCls p _ hv (implicationApplies_keep V K q hi)
    · have hle := openCount_le_of_answered h (by simpa [relationalImplicationCls] using hi)
      exact answered_of_enumerated p _ hv rfl hle

/-! ## Consequences for the scope report -/

theorem relational_scope_ne_notAnalysed (p : RelationalPolicy) (a : RelationalAsk) (tags : List Status)
    (why : Refusal RelationalRoute) :
    (Setting.askScoped relationalCatalogue p a tags).scope ≠ .notAnalysed why := by
  intro hs
  cases ho : Setting.relational.askWith p a with
  | refused rf =>
    have : (Setting.askScoped relationalCatalogue p a tags).scope = .noAnswer :=
      (Setting.scope_noAnswer_iff (S := Setting.relational) (C := relationalCatalogue) (p := p) (q := a)
        (tags := tags)).2 ⟨rf, ho⟩
    rw [hs] at this; cases this
  | answered v r =>
    obtain ⟨-, h1 | h1⟩ := Setting.scope_notAnalysed ho hs
    · obtain ⟨v', r', h'⟩ := relational_keep_answered ho (warrantedSet tags)
      rw [h'] at h1; cases h1
    · obtain ⟨v', r', h'⟩ := relational_keep_answered ho (unaddedSet tags)
      rw [h'] at h1; cases h1

theorem relational_ablation_ne_notRun (p : RelationalPolicy) (a : RelationalAsk) (tags : List Status)
    (i : ℕ) (why : Refusal RelationalRoute) :
    (i, Ablation.notRun why) ∉ (Setting.askScoped relationalCatalogue p a tags).ablations := by
  intro hm
  cases ho : Setting.relational.askWith p a with
  | refused rf =>
    unfold Setting.askScoped at hm; rw [ho] at hm; cases hm
  | answered v r =>
    rw [Setting.askScoped_ablations_of_answered ho] at hm
    unfold Setting.ablations at hm
    obtain ⟨j, -, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    unfold Setting.ablate at he
    obtain ⟨v', r', h'⟩ := relational_keep_answered ho (allBut j)
    rw [h'] at he
    simp only at he
    split at he <;> cases he

theorem relational_label_iff {a : RelationalAsk} {tags : List Status} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith Setting.relational.default a = .answered v r) :
    (((askRelationalScoped a tags).scope = .onlyWarranted ∨ (askRelationalScoped a tags).scope = .warranted) ↔
        relationalFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .restsOnAdded b) ↔
        ¬ relationalFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ relationalFamCat.SuppIn a (warrantedSet tags) ∧ relationalFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff relationalFamCat h
    (fun w => relational_scope_ne_notAnalysed Setting.relational.default a tags w)

end Cascade.Answer.Scope.Converse.Relational
