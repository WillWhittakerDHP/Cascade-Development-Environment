import CascadeMemory.Inquiry.Schema.Examples.SeparatingWitnesses

/-!
# Limits of the computed schema flags

1. For every `Ready` input, `polarSolver` without a budget and some base meet the hypotheses of
   `Inquiry.analysis_sound` (`flag_hyps_of_ready`).
2. For `obsFree` the computed flags `allResolve` and `covers` are both `true`, yet admissible worlds of both answers
   predict no outcome, so no observation that is constant on the admissible worlds that predict nothing resolves `qE`
   on the admissible family (`resolves_covers_not_answered`).
3. The computed flags `someSplit`, `allReduce`, `allResolve` and `covers` of the three schemas of
   `Examples.SeparatingWitnesses` are listed in `witness_flags`.
4. `Rel.AllResolve` is `Resolves` on the graph of the relation, for the outcome coordinate and the answer of the world
   coordinate (`allResolve_iff_graph`).
-/

namespace Cascade.Inquiry.Schema.Bridge.Limits

open Cascade _root_.Inquiry Inquiry.Examples
open Cascade.Observation (Resolves)

theorem flag_hyps_of_ready {I : Input} {q : Question} {m : Obs} (hr : Ready I q m) :
    ∃ base : Poss, (∀ a, base.has a = true ↔ PossibleAns I q a) ∧
      (analyzeObs polarSolver I q m none base).allComputed = «true» := by
  refine ⟨(semanticAnswer I q).poss, fun a => semanticAnswer_poss_has I q a, ?_⟩
  show (slices polarSolver I q m none).all (fun e => isVerdict e.2) = true
  simp only [slices, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def]
  intro o _
  obtain ⟨v, hv⟩ := slices_complete hr o
  show isVerdict (polarSolver (cond I (m.out o)) q none) = true
  unfold polarSolver; rw [hv]; rfl

theorem ready_EF : Ready Ifree qE Examples.SeparatingWitnesses.obsEF := ⟨by decide, by decide, by decide⟩

theorem witness_flags :
    let flags := fun (I : Input) (m : Obs) (v : Bool × Bool × Bool × Bool) =>
      ∃ base : Poss, (∀ a, base.has a = true ↔ PossibleAns I qE a) ∧
        let A := analyzeObs polarSolver I qE m none base
        A.allComputed = true ∧ (A.someSplit, A.allReduce, A.allResolve, A.covers) = v
    flags Ifree Examples.SeparatingWitnesses.obsEF (true, true, true, false) ∧
      flags Ifan Examples.SeparatingWitnesses.obsNone (false, true, true, false) ∧
      flags Ifan obsHum (true, false, false, true) := by
  have key : ∀ {I m}, Ready I qE m → ∀ v : Bool × Bool × Bool × Bool,
      ((v.1 = true ↔ ∃ o, Feasible I m o ∧ ∃ a, PossibleAns I qE a ∧ ¬ Inquiry.Field I qE m a o) ∧
      (v.2.1 = true ↔ ∀ o, Feasible I m o → ∃ a, PossibleAns I qE a ∧ ¬ Inquiry.Field I qE m a o) ∧
      (v.2.2.1 = true ↔ ∀ o a a', Inquiry.Field I qE m a o → Inquiry.Field I qE m a' o → a = a') ∧
      (v.2.2.2 = true ↔ ∀ a, PossibleAns I qE a → ∃ o, Inquiry.Field I qE m a o)) →
      ∃ base : Poss, (∀ a, base.has a = true ↔ PossibleAns I qE a) ∧
        let A := analyzeObs polarSolver I qE m none base
        A.allComputed = true ∧ (A.someSplit, A.allReduce, A.allResolve, A.covers) = v := by
    rintro I m hr ⟨v1, v2, v3, v4⟩ ⟨e1, e2, e3, e4⟩
    obtain ⟨base, hb, ha⟩ := flag_hyps_of_ready hr
    obtain ⟨h1, h2, h3, h4⟩ := analysis_sound polarSolver_sound hr hb ha
    refine ⟨base, hb, ha, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨Bool.eq_iff_iff.2 (h1.trans e1.symm), Bool.eq_iff_iff.2 (h2.trans e2.symm),
      Bool.eq_iff_iff.2 (h3.trans e3.symm), Bool.eq_iff_iff.2 (h4.trans e4.symm)⟩
  open Examples.SeparatingWitnesses in
  refine ⟨key ready_EF _ ?_, key ⟨by decide, by decide, by decide⟩ _ ?_, key ⟨by decide, by decide, by decide⟩ _ ?_⟩
  · have hf := witness_a.2.2.2.1
    refine ⟨iff_of_true rfl ⟨0, hf, witness_a_reduce 0 hf⟩, iff_of_true rfl witness_a_reduce,
      iff_of_true rfl witness_a.1, iff_of_false (by simp) fun h => ?_⟩
    obtain ⟨a, ha, hn⟩ := witness_a_reduce 0 hf
    obtain ⟨o, ho⟩ := h a ha
    obtain ⟨W, hW, _, hp⟩ := id ho
    exact hn (((predicts_EF (ref0 hW) o).1 hp).1 ▸ ho)
  · obtain ⟨h1, h2, h3, h4⟩ := witness_b
    exact ⟨iff_of_false (by simp) fun ⟨o, ho, _⟩ => h1 o ho, iff_of_true rfl h2, iff_of_true rfl h3,
      iff_of_false (by simp) h4⟩
  · obtain ⟨⟨W, hW, p0, p1⟩, n0, y1, n1⟩ := hum_overlaps
    have all : ∀ a, PossibleAns Ifan qE a → Inquiry.Field Ifan qE obsHum a 1 := by
      rintro a ⟨W, hW, rfl⟩; rw [answer_qE (ref0 hW)]; split_ifs <;> assumption
    exact ⟨iff_of_true rfl ⟨0, ⟨W, hW, p0⟩, .no, field_possible n1, n0⟩,
      iff_of_false (by simp) fun h => let ⟨a, ha, hn⟩ := h 1 ⟨W, hW, p1⟩; hn (all a ha),
      iff_of_false (by simp) witness_c.2.1, iff_of_true rfl fun a ha => ⟨1, all a ha⟩⟩

/-! ## `allResolve` and `covers` without resolution -/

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

/-! ## The graph of the relation -/

theorem allResolve_iff_graph {W O A : Type} (Adm : W → Prop) (P : W → O → Prop) (ans : W → A) :
    Rel.AllResolve Adm P ans ↔
      Resolves {p : W × O | Adm p.1 ∧ P p.1 p.2} Prod.snd (fun p => ans p.1) := by
  constructor
  · rintro h ⟨w, o⟩ ⟨hw, hp⟩ ⟨w', o'⟩ ⟨hw', hp'⟩ (he : o = o')
    subst he
    exact h o _ _ ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
  · rintro h o a a' ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    exact h (w, o) ⟨hw, hp⟩ (w', o) ⟨hw', hp'⟩ rfl

end Cascade.Inquiry.Schema.Bridge.Limits
