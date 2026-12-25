import Cascade.Answer.SuppliedScope

/-!
# Only the state budget can leave an answered supplied question unanalysed

If a supplied question is answered under a policy, then the question with any of its premises kept is
answered under it or refused at the policy's state budget: keeping premises preserves validity and never
increases the relevant open entries (`openCount_keep_le`).  So a `notAnalysed` scope or a `notRun` single removal of
a supplied question carries only that refusal (`supplied_scope_notAnalysed`, `supplied_ablation_notRun`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.Converse
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer

theorem relevantOpen_keep_le (V : AtomInterval) (I : InputA) (q : Question) (K : ℕ → Bool) :
    (V.relevantOpen (keepInputPremises I K) q).length ≤ (V.relevantOpen I q).length := by
  unfold AtomInterval.relevantOpen
  apply List.Nodup.length_le_of_subset (List.nodup_dedup _)
  intro e he
  rw [List.mem_dedup, List.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  have h2 := he.2
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h2 ⊢
  refine ⟨?_, h2.2⟩
  have h1 := h2.1
  unfold relevantKeys at h1 ⊢
  simp only [keepInputPremises, List.mem_append, List.mem_flatMap] at h1 ⊢
  rcases h1 with ((h | h) | ⟨c, hc, hk⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr ⟨c, keepFrom_sublist 0 _ hc, hk⟩)
  · exact Or.inr h

theorem openCount_keep_le (a : SuppliedAsk) (K : ℕ → Bool) :
    (suppliedCatalogue.keep a K).openCount ≤ a.openCount := by
  rcases a with ⟨I, F, q⟩
  cases F with
  | interval V => exact relevantOpen_keep_le V I q K
  | _ => exact Nat.le_refl _

theorem runPolar_exhausted {I : InputA} {D : Decider} {q : Question} {b k i : ℕ}
    (h : (runPolar I D q (some b)).1 = .exhausted k i) : k = b := by
  have H : ∀ (r : Frontier.Problem.Result) st, (Reference.finishRun (some b) r st).1 = .exhausted k i → k = b := by
    intro r st h
    cases r <;> simp [Reference.finishRun] at h
    exact h.1.symm
  simp only [runPolar] at h
  split at h <;> exact H _ _ h

theorem run_exhausted {I : InputA} {D : Decider} {q : Question} {b k i : ℕ}
    (h : Supplied.run I D (.polar q) (some b) = .exhausted k i) : k = b := by
  simp only [Supplied.run, runStats] at h
  split at h
  · split at h
    · exact runPolar_exhausted h
    · simp at h
  · simp at h

theorem joinMembers_exhausted {I : InputA} {q : Question} {b k i : ℕ} {Ts : List AtomTable}
    (h : joinMembers I q (some b) Ts = .exhausted k i) : k = b := by
  have H : ∀ Ts, possMembers I q (some b) Ts = .error (.exhausted k i) → k = b := by
    intro Ts
    induction Ts with
    | nil => intro h; cases h
    | cons T Ts ih =>
      intro h
      simp only [possMembers] at h
      split at h
      · cases hr : possMembers I q (some b) Ts with
        | ok p => rw [hr] at h; cases h
        | error e =>
          rw [hr] at h
          obtain rfl : e = _ := by simpa [Except.map] using h
          exact ih hr
      · injection h with h; exact run_exhausted h
  unfold joinMembers at h
  split at h
  · cases h
  · rename_i o ho; subst h; exact H _ ho

theorem runFamily_exhausted {I : InputA} {F : SupplierFamily} {q : Question} {b al k i : ℕ}
    (h : runFamily I F (.polar q) (some b) al = some (.exhausted k i)) : k = b := by
  simp only [runFamily] at h
  split at h
  · split at h
    · split at h
      · cases F with
        | fixed T => exact run_exhausted (Option.some.inj h)
        | listed w Ts => exact joinMembers_exhausted (Option.some.inj h)
        | interval V =>
          simp only [runAdmitted] at h
          split at h
          · exact joinMembers_exhausted (Option.some.inj h)
          · cases h
      · simp at h
    · simp at h
  · simp at h

theorem fmlOK_keep (I : InputA) (K : ℕ → Bool) (w n : ℕ) (φ : Fml) :
    ∀ d, fmlOK (keepInputPremises I K) w n d φ = fmlOK I w n d φ := by
  induction φ <;> intro d <;> simp only [fmlOK, *] <;> rfl

theorem validateSupplied_keep {a : SuppliedAsk} (K : ℕ → Bool) (h : validateSupplied a = none) :
    validateSupplied (suppliedCatalogue.keep a K) = none := by
  rw [validateSupplied_eq_none_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [checkWF, checkQ, Bool.and_eq_true, List.all_eq_true] at h2 h3 ⊢
  simp only [suppliedCatalogue, SuppliedAsk.keepPremises, fmlOK_keep]
  refine ⟨h1, ?_, h3⟩
  exact ⟨⟨⟨h2.1.1.1, fun r hr => h2.1.1.2 r (keepFrom_sublist _ _ hr)⟩,
    fun c hc => h2.1.2 c (keepFrom_sublist _ _ hc)⟩, h2.2⟩

theorem supplied_answered_or_budget (p : SuppliedPolicy) {a : SuppliedAsk} (hv : validateSupplied a = none)
    (ho : a.openCount ≤ p.openEntries) :
    (∃ v, Setting.supplied.askWith p a = .answered v .evaluator) ∨
      Setting.supplied.askWith p a =
        .refused (.allDeclined [(.evaluator, .resource "frontier states" p.states)]) := by
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff a).1 hv
  change (∃ v, dispatch validateSupplied [suppliedRoute (some p.states) p.openEntries] a = _) ∨
    dispatch validateSupplied [suppliedRoute (some p.states) p.openEntries] a = _
  simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, suppliedExec]
  rcases runFamily_cases a.input a.family a.q (some p.states) p.openEntries h1 h2 h3 with
    h | ⟨k, i, h⟩ | ⟨-, V, hV, hlt⟩
  · rw [h]; exact .inl ⟨_, rfl⟩
  · rw [h, runFamily_exhausted h]; exact .inr rfl
  · exact absurd (SuppliedAsk.openCount_le ho V hV) (not_le.2 hlt)

theorem supplied_keep_answered_or_budget {p : SuppliedPolicy} {a : SuppliedAsk} {v : Verdict}
    {r : SuppliedRoute} (h : Setting.supplied.askWith p a = .answered v r) (K : ℕ → Bool) :
    (∃ v', Setting.supplied.askWith p (suppliedCatalogue.keep a K) = .answered v' .evaluator) ∨
      Setting.supplied.askWith p (suppliedCatalogue.keep a K) =
        .refused (.allDeclined [(.evaluator, .resource "frontier states" p.states)]) := by
  have hv : validateSupplied a = none := by
    cases hv : validateSupplied a with
    | none => rfl
    | some d => have := Setting.askWith_invalid (S := Setting.supplied) (p := p) hv; rw [h] at this; cases this
  refine supplied_answered_or_budget p (validateSupplied_keep K hv)
    ((openCount_keep_le a K).trans ?_)
  obtain ⟨rt, hm, -, -, he⟩ := Setting.askWith_inherits h
  obtain rfl := List.mem_singleton.1 hm
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff a).1 hv
  rcases a with ⟨I, F, q⟩
  cases F with
  | interval V =>
    by_contra hn
    simp only [SuppliedAsk.openCount] at hn
    simp [suppliedRoute, suppliedExec, runFamily, (problems_isEmpty_iff _).2 h1, h2, h3, runAdmitted, hn] at he
  | _ => exact Nat.zero_le _

theorem supplied_keep_refused {p : SuppliedPolicy} {a : SuppliedAsk} {v : Verdict} {r : SuppliedRoute}
    {K : ℕ → Bool} {w : Refusal SuppliedRoute} (h : Setting.supplied.askWith p a = .answered v r)
    (hw : Setting.supplied.askWith p (suppliedCatalogue.keep a K) = .refused w) :
    w = .allDeclined [(.evaluator, .resource "frontier states" p.states)] := by
  rcases supplied_keep_answered_or_budget h K with ⟨_, h'⟩ | h' <;> rw [hw] at h' <;> cases h'
  rfl

theorem supplied_scope_notAnalysed {p : SuppliedPolicy} {a : SuppliedAsk} {tags : List Status}
    {w : Refusal SuppliedRoute}
    (h : (Setting.askScoped suppliedCatalogue p a tags).scope = .notAnalysed w) :
    w = .allDeclined [(.evaluator, .resource "frontier states" p.states)] := by
  cases ha : Setting.supplied.askWith p a with
  | refused r => unfold Setting.askScoped at h; rw [ha] at h; cases h
  | answered v r =>
    rcases (Setting.scope_notAnalysed ha h).2 with h | h <;> exact supplied_keep_refused ha h

theorem supplied_ablation_notRun {p : SuppliedPolicy} {a : SuppliedAsk} {tags : List Status} {i : ℕ}
    {w : Refusal SuppliedRoute}
    (h : (i, .notRun w) ∈ (Setting.askScoped suppliedCatalogue p a tags).ablations) :
    w = .allDeclined [(.evaluator, .resource "frontier states" p.states)] := by
  cases ha : Setting.supplied.askWith p a with
  | refused r => unfold Setting.askScoped at h; rw [ha] at h; cases h
  | answered v r =>
    rw [Setting.askScoped_ablations_of_answered ha] at h
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h
    obtain ⟨rfl, hj⟩ := Prod.mk.inj hj
    unfold Setting.ablate at hj
    split at hj
    · rename_i hr; cases hj; exact supplied_keep_refused ha hr
    · split at hj <;> cases hj

end Cascade.Answer.Scope.Converse
