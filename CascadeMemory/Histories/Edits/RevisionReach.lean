import CascadeMemory.Histories.Edits.CorrectionReach

/-!
# Which entries decide whether a revision reaches the family

* `fam_eq_iff_of_agree_off`: two states of one setup have the same family iff each entry on which they differ is, where
  it stands, already implied by the other state's family.
* `revision_fam_eq_iff`: for a revision that withdraws or admits entries, corrects one stored content and changes that
  entry's law, on a well-founded justification graph with local rules, only two kinds of entry have to be checked: those
  reached through computed entries, and those whose standing changes.
* `warranted_iff_of_agree_off`, `revision_warranted_iff`: the same for one answer, which can stay warranted while the
  family changes.  An answer warranted before the revision stays warranted iff it is right at every newly admitted
  model, one that an entry reached by the revision, or no longer standing, used to exclude.  With the two states
  exchanged, the same condition says when an answer warranted afterwards was already warranted.
* `withdraw_fresh_fam_eq_iff`: withdrawing the downstream closure and admitting fresh contents gives the re-derived
  family iff that family implies the old condition of every closure entry that still stands.
* `step_correct_eq_tcorrect`, `step_correct_consistent`: the one-level `correct` event as a transitive correction, and
  as a change of a stored entry with some direct dependents computed, by the rule that the policy applies to the
  corrected content, and all else stored.
* `step_correct_eq_tcorrect_all`: it is the correction that re-derives the whole downstream closure when that closure
  holds only direct dependents.  On a chain it is not
  (`Inquiry.Revision.EditHistories.Limits.CorrectionPolicies.reference_not_transitive`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.CorrectionReach

open Edits

variable {M E C : Type} [DecidableEq E]

omit [DecidableEq E] in
theorem fam_eq_iff_of_agree_off (S : Setup M E) (s s' : St M E C) (T : Set E)
    (hin : ∀ t ∉ T, In S (env s) t ↔ In S (env s') t)
    (hcond : ∀ t ∉ T, Edits.cond s t = Edits.cond s' t) :
    fam S s' = fam S s ↔
      (∀ t ∈ T, In S (env s') t → ∀ m ∈ fam S s, Edits.cond s' t m) ∧
        ∀ t ∈ T, In S (env s) t → ∀ m ∈ fam S s', Edits.cond s t m := by
  constructor
  · intro h
    exact ⟨fun t _ ht m hm => (h ▸ hm : m ∈ fam S s').2 t ht,
      fun t _ ht m hm => (h ▸ hm : m ∈ fam S s).2 t ht⟩
  · rintro ⟨h, h'⟩
    refine Set.Subset.antisymm (fun m hm => ⟨hm.1, fun t ht => ?_⟩) fun m hm => ⟨hm.1, fun t ht => ?_⟩
    · by_cases hT : t ∈ T
      · exact h' t hT ht m hm
      · rw [hcond t hT]; exact hm.2 t ((hin t hT).1 ht)
    · by_cases hT : t ∈ T
      · exact h t hT ht m hm
      · rw [← hcond t hT]; exact hm.2 t ((hin t hT).2 ht)

omit [DecidableEq E] in
theorem warranted_iff_of_agree_off {A : Type} (S : Setup M E) (R : M → A → Prop) (s s' : St M E C) (T : Set E)
    (a : A) (hin : ∀ t ∉ T, In S (env s) t ↔ In S (env s') t)
    (hcond : ∀ t ∉ T, Edits.cond s t = Edits.cond s' t) (hw : Warranted S R s a) :
    Warranted S R s' a ↔ ∀ m ∈ fam S s', (∃ t ∈ T, In S (env s) t ∧ ¬ Edits.cond s t m) → R m a := by
  refine ⟨fun h m hm _ => h m hm, fun h m hm => ?_⟩
  by_cases hx : ∃ t ∈ T, In S (env s) t ∧ ¬ Edits.cond s t m
  · exact h m hm hx
  · push Not at hx
    refine hw m ⟨hm.1, fun t ht => ?_⟩
    by_cases hT : t ∈ T
    · exact hx t hT ht
    · rw [hcond t hT]; exact hm.2 t ((hin t hT).1 ht)

theorem revision_cond_eq (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E) {σ σ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (s s' : St M E C) (h : Consistent kind rule σ s.content)
    (h' : Consistent kind rule σ' s'.content) (hlaw : ∀ d, d ≠ e → s'.law d = s.law d) (t : E)
    (ht : ¬ Reach S kind e t) : Edits.cond s t = Edits.cond s' t := by
  funext m
  simp only [Edits.cond, consistent_outside_reach S kind rule hwf hloc e hσ h h' t ht,
    hlaw t fun h => ht (h ▸ .refl)]

theorem revision_fam_eq_iff (S : Setup M E) (kind : E → Bool) (rule : E → (E → Option C) → Option C)
    (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E) {σ σ' : E → Option C}
    (hσ : ∀ d, d ≠ e → σ' d = σ d) (s s' : St M E C) (h : Consistent kind rule σ s.content)
    (h' : Consistent kind rule σ' s'.content) (hlaw : ∀ d, d ≠ e → s'.law d = s.law d) :
    fam S s' = fam S s ↔
      (∀ t, Reach S kind e t ∨ ¬ In S (env s) t → In S (env s') t → ∀ m ∈ fam S s, Edits.cond s' t m) ∧
        ∀ t, Reach S kind e t ∨ ¬ In S (env s') t → In S (env s) t →
          ∀ m ∈ fam S s', Edits.cond s t m := by
  rw [fam_eq_iff_of_agree_off S s s' {t | Reach S kind e t ∨ ¬ (In S (env s) t ↔ In S (env s') t)}
    (fun t ht => not_not.1 fun hn => ht (.inr hn))
    fun t ht => revision_cond_eq S kind rule hwf hloc e hσ s s' h h' hlaw t fun hr => ht (.inl hr)]
  simp only [Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun t => ?_) (forall_congr' fun t => ?_) <;> tauto

theorem revision_warranted_iff {A : Type} (S : Setup M E) (R : M → A → Prop) (kind : E → Bool)
    (rule : E → (E → Option C) → Option C) (hwf : WellFounded (flip S.Dep)) (hloc : Local S rule) (e : E)
    {σ σ' : E → Option C} (hσ : ∀ d, d ≠ e → σ' d = σ d) (s s' : St M E C)
    (h : Consistent kind rule σ s.content) (h' : Consistent kind rule σ' s'.content)
    (hlaw : ∀ d, d ≠ e → s'.law d = s.law d) (a : A) (hw : Warranted S R s a) :
    Warranted S R s' a ↔ ∀ m ∈ fam S s',
      (∃ t, (Reach S kind e t ∨ ¬ In S (env s') t) ∧ In S (env s) t ∧ ¬ Edits.cond s t m) → R m a := by
  rw [warranted_iff_of_agree_off S R s s' {t | Reach S kind e t ∨ ¬ (In S (env s) t ↔ In S (env s') t)} a
    (fun t ht => not_not.1 fun hn => ht (.inr hn))
    (fun t ht => revision_cond_eq S kind rule hwf hloc e hσ s s' h h' hlaw t fun hr => ht (.inl hr)) hw]
  simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun m _ => imp_congr_left (exists_congr fun t => ?_)
  tauto

theorem withdraw_fresh_fam_eq_iff (S : Setup M E) (e : E) (new : E → Option C) (s : St M E C) :
    famWith S s new {t | In S (env s \ Down S e) t} {d | d ∈ Down S e ∧ In S (env s) d} =
        fam S (tcorrect S (fun _ => true) e new s) ↔
      ∀ d ∈ Down S e, In S (env s \ Down S e) d →
        ∀ m ∈ fam S (tcorrect S (fun _ => true) e new s), Edits.cond s d m := by
  rw [rederive_all_eq_fresh]
  constructor
  · intro h d _ hd m hm
    rw [← h, mem_famWith] at hm
    exact hm.2.1 d hd
  · intro h
    ext m
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [mem_famWith] at hm ⊢
      exact ⟨hm.1, fun t ht => hm.2.1 t ((in_outside_down S e _ ht.1).2 ht.2), hm.2.2⟩
    · have hm' := (mem_famWith ..).1 hm
      refine (mem_famWith ..).2 ⟨hm'.1, fun t ht => ?_, hm'.2.2⟩
      by_cases hd : t ∈ Down S e
      · exact h t hd ht m hm
      · exact hm'.2.1 t ⟨hd, ht.mono Set.diff_subset⟩

omit [DecidableEq E] in
theorem consistent_congr_stored {kind : E → Bool} {rule : E → (E → Option C) → Option C}
    {σ σ' : E → Option C} (h : ∀ d, kind d = false → σ d = σ' d) (κ : E → Option C) :
    Consistent kind rule σ κ ↔ Consistent kind rule σ' κ := by
  refine forall_congr' fun d => ?_
  cases hd : kind d <;> simp [h, hd]

/-! ## The one-level `correct` event

`mode` marks direct dependents of `e` that take a new content; the policy keeps the content of the others.
Every direct dependent may be marked, and none when the policy keeps every content. -/

theorem step_correct_eq_tcorrect {A : Type} (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E)
    (c : C) (mode : E → Bool) (hm : ∀ d, mode d = true → S.Dep d e)
    (hk : ∀ d, S.Dep d e → mode d = false → ∀ o, pol d c o = o) :
    step (A := A) S pol s (.correct e c) =
      tcorrect S mode e (fun d => if d = e then some c else (s.content d).map (pol d c)) s := by
  simp only [step, tcorrect, St.mk.injEq, true_and, and_true]
  funext d
  by_cases hde : d = e
  · subst hde; simp [Reach, Relation.ReflTransGen.refl]
  by_cases hd : S.Dep d e
  · cases hmd : mode d
    · simp [hde, hd, keep_not_reach S mode e d hmd hde, funext (hk d hd hmd)]
    · simp [hde, hd, show Reach S mode e d from .single ⟨hd, hmd⟩]
  · have : ¬ Reach S mode e d := by
      intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨_, h, -⟩
      · exact hde h
      · exact hd (hm d h.2)
    simp [hde, hd, this]

theorem step_correct_eq_tcorrect_all {A : Type} (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E)
    (c : C) (h : ∀ d ∈ Down S e, d = e ∨ S.Dep d e) :
    step (A := A) S pol s (.correct e c) =
      tcorrect S (fun _ => true) e (fun d => if d = e then some c else (s.content d).map (pol d c)) s := by
  classical
  rw [step_correct_eq_tcorrect S pol s e c (fun d => decide (S.Dep d e)) (by simp) (by simp_all)]
  refine tcorrect_congr S _ _ e _ s fun d => ⟨fun hr => ?_, fun hr => ?_⟩
  · exact (reach_rederive_all S e).symm.subset (reach_sub_down S _ e hr)
  · rcases h d ((reach_rederive_all S e).subset hr) with rfl | h'
    · exact .refl
    · exact .single ⟨h', by simpa using h'⟩

theorem step_correct_consistent {A : Type} (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E)
    (c : C) (kind : E → Bool) (r : E → C → C) (he : kind e = false) (hm : ∀ d, kind d = true → S.Dep d e)
    (hk : ∀ d, S.Dep d e → kind d = false → ∀ o, pol d c o = o)
    (hr : ∀ d, kind d = true → (s.content d).isSome ∧ ∀ o, pol d c o = r d c) :
    let rule := fun d (κ : E → Option C) => if kind d = true then (κ e).map (r d) else none
    Local S rule ∧ Consistent kind rule (Function.update s.content e (some c))
      (step (A := A) S pol s (.correct e c)).content := by
  refine ⟨fun d κ κ' h => ?_, fun d => ?_⟩
  · by_cases hd : kind d = true
    · simp [hd, h e (hm d hd)]
    · simp [hd]
  · cases hd : kind d
    · by_cases hde : d = e
      · simp [step, hde]
      by_cases hdep : S.Dep d e
      · simp [step, hde, hdep, funext (hk d hdep hd)]
      · simp [step, hde, hdep]
    · have hde : d ≠ e := by rintro rfl; simp [he] at hd
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hr d hd).1
      simp [step, hde, hm d hd, ho, (hr d hd).2, hd]

end Cascade.Histories.Edits.CorrectionReach
