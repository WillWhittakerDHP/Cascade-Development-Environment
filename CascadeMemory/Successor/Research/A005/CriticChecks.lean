import Research.A005.SchemaWitnesses

/-!
# A005 critic-2 checks

1. Non-vacuity of the flag corollaries' hypotheses: for every `Ready` input, the release's
   `polarSolver` without budget and the base `(semanticAnswer I q).toPoss` meet all hypotheses of
   `analysis_sound`; and `Ready` holds on the witness input (Ifree, qE, obsEF).
2. Probe of Book II §9.2's prose "resolves it when every outcome leaves at most one answer":
   a schema on Ifree whose *computed* flags allResolve and covers are both `true`, yet admissible
   worlds of both answers predict no outcome, so no observation that lumps the non-predicting
   worlds together resolves qE on the admissible family.
-/

namespace SchemaBridge.Critic

open Cascade Inquiry Inquiry.Examples
open Cascade.Observation (Resolves)

/-- The flag hypotheses are jointly satisfiable whenever `Ready` holds. -/
theorem flag_hyps_of_ready {I : Input} {q : Question} {m : Obs} (hr : Ready I q m) :
    ∃ base : Poss, (∀ a, base.has a = true ↔ PossibleAns I q a) ∧
      (analyzeObs polarSolver I q m none base).allComputed = true := by
  refine ⟨(semanticAnswer I q).toPoss, fun a => semanticAnswer_poss_has I q a, ?_⟩
  show (slices polarSolver I q m none).all (fun e => isVerdict e.2) = true
  simp only [slices, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def]
  intro o _
  obtain ⟨v, hv⟩ := slices_complete hr o
  show isVerdict (polarSolver (cond I (m.out o)) q none) = true
  unfold polarSolver; rw [hv]; rfl

theorem ready_EF : Ready Ifree qE Witness.obsEF := ⟨by decide, by decide, by decide⟩

/-! ## The prose probe -/

/-- Two outcomes, "energized and free" and "unenergized and free"; jammed shafts predict nothing. -/
abbrev obsFree : Obs := ⟨"free shaft, by voltage", [.and (E true) (F true), .and (E false) (F true)]⟩

theorem predicts_free {W : World} (hr : W.ref 0 = some 0) {o : Nat}
    (h : obsFree.Predicts Ifree W o) : W.val 1 0 = true ∧ (W.val 0 0 = true ↔ o = 0) := by
  obtain ⟨ho, h⟩ := h
  have : o = 0 ∨ o = 1 := by simp at ho; omega
  rcases this with rfl | rfl
  · change fsem Ifree W Ifree.laws [] (.and (E true) (F true)) at h
    rw [fsem, fsem_attr0 _ _ _ hr, fsem_attr0 _ _ _ hr] at h
    exact ⟨h.2, by simp [h.1]⟩
  · change fsem Ifree W Ifree.laws [] (.and (E false) (F true)) at h
    rw [fsem, fsem_attr0 _ _ _ hr, fsem_attr0 _ _ _ hr] at h
    exact ⟨h.2, by simp [h.1]⟩

theorem predicts_free_0 : obsFree.Predicts Ifree (w1 true true false) 0 := by
  refine ⟨by decide, ?_⟩
  change fsem Ifree _ Ifree.laws [] (.and (E true) (F true))
  rw [fsem, fsem_attr0 _ _ _ rfl, fsem_attr0 _ _ _ rfl]; exact ⟨rfl, rfl⟩

theorem predicts_free_1 : obsFree.Predicts Ifree (w1 false true false) 1 := by
  refine ⟨by decide, ?_⟩
  change fsem Ifree _ Ifree.laws [] (.and (E false) (F true))
  rw [fsem, fsem_attr0 _ _ _ rfl, fsem_attr0 _ _ _ rfl]; exact ⟨rfl, rfl⟩

theorem jammed_silent (e : Bool) (o : Nat) : ¬ obsFree.Predicts Ifree (w1 e false false) o :=
  fun h => by have := (predicts_free rfl h).1; simp [w1] at this

theorem ready_free : Ready Ifree qE obsFree := ⟨by decide, by decide, by decide⟩

/-- **Semantic and computed**: allResolve and covers both hold, yet worlds of both answers
predict nothing and no lumping observation resolves qE on the admissible family. -/
theorem resolves_covers_not_answered :
    (∀ o a a', Inquiry.Field Ifree qE obsFree a o → Inquiry.Field Ifree qE obsFree a' o → a = a') ∧
    (∀ a, PossibleAns Ifree qE a → ∃ o, Inquiry.Field Ifree qE obsFree a o) ∧
    (∃ base, (analyzeObs polarSolver Ifree qE obsFree none base).allResolve = true ∧
       (analyzeObs polarSolver Ifree qE obsFree none base).covers = true) ∧
    (∀ o, ¬ obsFree.Predicts Ifree (w1 true false false) o) ∧
    (∀ o, ¬ obsFree.Predicts Ifree (w1 false false false) o) ∧
    answerOf Ifree qE (w1 true false false) ≠ answerOf Ifree qE (w1 false false false) ∧
    (∀ (O : Type) (obs : World → O),
      (∀ W W', Admissible Ifree W → Admissible Ifree W' →
        (∀ o, ¬ obsFree.Predicts Ifree W o) → (∀ o, ¬ obsFree.Predicts Ifree W' o) → obs W = obs W') →
      ¬ Resolves {W | Admissible Ifree W} obs (answerOf Ifree qE)) := by
  have hAR : ∀ o a a', Inquiry.Field Ifree qE obsFree a o → Inquiry.Field Ifree qE obsFree a' o →
      a = a' := by
    rintro o a a' ⟨W, hW, ha, hp⟩ ⟨W', hW', ha', hp'⟩
    have hr := ref0 hW; have hr' := ref0 hW'
    have h1 := (predicts_free hr hp).2; have h2 := (predicts_free hr' hp').2
    rw [answer_qE hr] at ha; rw [answer_qE hr'] at ha'
    subst ha; subst ha'
    by_cases ho : o = 0
    · rw [if_pos (h1.mpr ho), if_pos (h2.mpr ho)]
    · rw [if_neg (fun h => ho (h1.mp h)), if_neg (fun h => ho (h2.mp h))]
  have hCov : ∀ a, PossibleAns Ifree qE a → ∃ o, Inquiry.Field Ifree qE obsFree a o := by
    rintro a ⟨W, hW, rfl⟩
    rw [answer_qE (ref0 hW)]
    by_cases h : W.val 0 0 = true
    · rw [if_pos h]
      exact ⟨0, w1 true true false, adm_free _ _ _, by rw [answer_qE rfl]; rfl, predicts_free_0⟩
    · rw [if_neg h]
      exact ⟨1, w1 false true false, adm_free _ _ _, by rw [answer_qE rfl]; rfl, predicts_free_1⟩
  obtain ⟨base, hbase, hall⟩ := flag_hyps_of_ready ready_free
  have hs := analysis_sound polarSolver_sound ready_free hbase hall
  refine ⟨hAR, hCov, ⟨base, hs.2.2.1.mpr hAR, hs.2.2.2.mpr hCov⟩, jammed_silent true,
    jammed_silent false, by rw [answer_qE rfl, answer_qE rfl]; simp [w1], ?_⟩
  intro O obs hconst hres
  have := hres (w1 true false false) (adm_free _ _ _) (w1 false false false) (adm_free _ _ _)
    (hconst _ _ (adm_free _ _ _) (adm_free _ _ _) (jammed_silent true) (jammed_silent false))
  rw [answer_qE rfl, answer_qE rfl] at this
  simp [w1] at this

/-! ## Rival: one observation on the graph of the relation, no selections, no choice -/

/-- `AllResolve` is literally Book I's `Resolves` on the graph `{(w, o) | Adm w ∧ P w o}`,
observing the outcome coordinate and asking the answer of the world coordinate. -/
theorem allResolve_iff_graph {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A) :
    Rel.AllResolve Adm P ans ↔
      Resolves {p : W × O | Adm p.1 ∧ P p.1 p.2} Prod.snd (fun p => ans p.1) := by
  constructor
  · rintro h ⟨w, o⟩ ⟨hw, hp⟩ ⟨w', o'⟩ ⟨hw', hp'⟩ (he : o = o')
    subst he
    exact h o _ _ ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
  · rintro h o a a' ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    exact h (w, o) ⟨hw, hp⟩ (w', o) ⟨hw', hp'⟩ rfl

end SchemaBridge.Critic
