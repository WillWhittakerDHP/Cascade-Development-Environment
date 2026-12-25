import CascadeMemory.Inquiry.Schema.Resolves

/-!
# Schemas that separate `allResolve`, `covers` and resolution of the question

All on the one-description inputs of `Inquiry.Examples` and the polar question `qE` ("is the motor energized?"), whose
possible answers are `yes` and `no`.

* `obsEF` is not exhaustive.  Every outcome leaves at most one answer, `yes` and `no` are both possible, some outcome
  is feasible, some admissible world predicts nothing, and no observation that is constant on the admissible worlds
  that predict nothing resolves the question on the admissible family (`witness_a`).  Every feasible outcome also
  excludes a possible answer (`witness_a_reduce`).
* `obsNone` has no outcome, so the conditions on every outcome hold vacuously, and no possible answer occurs under an
  outcome (`witness_b`).
* `obsHum` has outcomes that overlap.  Some outcome leaves two answers, although the selection `humSel` resolves the
  question where the schema predicts an outcome (`witness_c`); so "every selection" cannot be weakened to "some
  selection" in `Rel.allResolve_iff_selections`.
-/

namespace Cascade.Inquiry.Schema.Bridge.Examples.SeparatingWitnesses

open Cascade _root_.Inquiry Inquiry.Examples
open Cascade.Observation (Resolves)

/-! ## (a) A schema that is not exhaustive -/

/-- One outcome, "energized and free".  Worlds not energized and free predict nothing. -/
abbrev obsEF : Obs := ⟨"energized and free", [.and (E true) (F true)]⟩

theorem predicts_EF {W : World} (hr : W.ref 0 = some 0) (o : Nat) :
    obsEF.Predicts Ifree W o ↔ o = 0 ∧ W.val 0 0 = true ∧ W.val 1 0 = «true» := by
  unfold Obs.Predicts
  constructor
  · rintro ⟨ho, h⟩
    have ho0 : o = 0 := by simp at ho; omega
    subst ho0
    have h' : fsem Ifree W Ifree.laws [] (.and (E true) (F true)) := h
    rw [fsem, fsem_attr0 _ _ _ hr, fsem_attr0 _ _ _ hr] at h'
    exact ⟨rfl, h'⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨by decide, ?_⟩
    show fsem Ifree W Ifree.laws [] (.and (E true) (F true))
    rw [fsem, fsem_attr0 _ _ _ hr, fsem_attr0 _ _ _ hr]
    exact ⟨h1, h2⟩

theorem witness_a :
    (∀ o a a', Inquiry.Field Ifree qE obsEF a o → Inquiry.Field Ifree qE obsEF a' o → a = a') ∧
    PossibleAns Ifree qE .yes ∧ PossibleAns Ifree qE .no ∧
    Feasible Ifree obsEF 0 ∧
    (∃ W, Admissible Ifree W ∧ ∀ o, ¬ obsEF.Predicts Ifree W o) ∧
    (∀ (O : Type) (obs : World → O),
      (∀ W W', Admissible Ifree W → Admissible Ifree W' →
        (∀ o, ¬ obsEF.Predicts Ifree W o) → (∀ o, ¬ obsEF.Predicts Ifree W' o) → obs W = obs W') →
      ¬ Resolves {W | Admissible Ifree W} obs (answerOf Ifree qE)) := by
  refine ⟨?_, ⟨w1 true false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl⟩,
    ⟨w1 false false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl⟩,
    ⟨w1 true true false, adm_free _ _ _, (predicts_EF rfl 0).mpr ⟨rfl, rfl, rfl⟩⟩,
    ⟨w1 false false false, adm_free _ _ _, fun o h => by
      have := ((predicts_EF rfl o).mp h).2.1; simp [w1] at this⟩, ?_⟩
  · rintro o a a' ⟨W, hW, ha, hp⟩ ⟨W', hW', ha', hp'⟩
    have hr := ref0 hW; have hr' := ref0 hW'
    rw [answer_qE hr, if_pos ((predicts_EF hr o).mp hp).2.1] at ha
    rw [answer_qE hr', if_pos ((predicts_EF hr' o).mp hp').2.1] at ha'
    rw [← ha, ← ha']
  · intro O obs hconst hres
    have hn : ∀ e, ∀ o, ¬ obsEF.Predicts Ifree (w1 e false false) o := fun e o h => by
      have := ((predicts_EF rfl o).mp h).2.2; simp [w1] at this
    have := hres (w1 true false false) (adm_free _ _ _) (w1 false false false) (adm_free _ _ _)
      (hconst _ _ (adm_free _ _ _) (adm_free _ _ _) (hn true) (hn false))
    rw [answer_qE rfl, answer_qE rfl] at this
    simp [w1] at this

theorem witness_a_reduce :
    ∀ o, Feasible Ifree obsEF o →
      ∃ a, PossibleAns Ifree qE a ∧ ¬ Inquiry.Field Ifree qE obsEF a o := by
  intro o _
  refine ⟨.no, ⟨w1 false false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl⟩, ?_⟩
  rintro ⟨W, hW, ha, hp⟩
  have hr := ref0 hW
  rw [answer_qE hr, if_pos ((predicts_EF hr o).mp hp).2.1] at ha
  cases ha

/-! ## (b) No feasible outcome -/

/-- The empty schema: no outcomes declared. -/
abbrev obsNone : Obs := ⟨"no outcome", []⟩

theorem witness_b :
    (∀ o, ¬ Feasible Ifan obsNone o) ∧
    (∀ o, Feasible Ifan obsNone o → ∃ a, PossibleAns Ifan qE a ∧ ¬ Inquiry.Field Ifan qE obsNone a o) ∧
    (∀ o a a', Inquiry.Field Ifan qE obsNone a o → Inquiry.Field Ifan qE obsNone a' o → a = a') ∧
    ¬ (∀ a, PossibleAns Ifan qE a → ∃ o, Inquiry.Field Ifan qE obsNone a o) := by
  have hnp : ∀ W o, ¬ obsNone.Predicts Ifan W o := fun W o h => by
    have := h.1; simp at this
  refine ⟨fun o ⟨W, _, h⟩ => hnp W o h, fun o ⟨W, _, h⟩ => (hnp W o h).elim,
    fun o _ _ ⟨W, _, _, h⟩ => (hnp W o h).elim, fun h => ?_⟩
  obtain ⟨o, W, _, _, hp⟩ :=
    h .yes ⟨w1 true false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl⟩
  exact hnp W o hp

/-! ## (c) Overlapping outcomes -/

/-- The resolving selection for the hum test: "hum" for energized worlds, "silent" otherwise. -/
def humSel (W : World) : Nat := if W.val 0 0 = true then 0 else 1

theorem humSel_selection : Bridge.Selection Ifan obsHum humSel := by
  intro W hW _
  have hr := ref0 hW
  unfold humSel
  by_cases h : W.val 0 0 = true
  · rw [if_pos h]; exact ⟨by decide, (fsem_attr0 _ _ _ hr 0 true).mpr h⟩
  · rw [if_neg h]
    refine ⟨by decide, ?_⟩
    show fsem Ifan W [] [] .tt; rw [fsem]; trivial

theorem witness_c :
    (∃ W, Admissible Ifan W ∧ obsHum.Predicts Ifan W 0 ∧ obsHum.Predicts Ifan W 1) ∧
    ¬ (∀ o a a', Inquiry.Field Ifan qE obsHum a o → Inquiry.Field Ifan qE obsHum a' o → a = a') ∧
    Bridge.Selection Ifan obsHum humSel ∧
    Resolves (Bridge.PredDom Ifan obsHum) humSel (answerOf Ifan qE) := by
  obtain ⟨h2, -, hy, hn⟩ := hum_overlaps
  refine ⟨h2, fun h => absurd (h 1 _ _ hy hn) (by decide), humSel_selection, ?_⟩
  rintro W ⟨hW, -⟩ W' ⟨hW', -⟩ he
  rw [answer_qE (ref0 hW), answer_qE (ref0 hW')]
  unfold humSel at he
  by_cases h1 : W.val 0 0 = true <;> by_cases h2 : W'.val 0 0 = true <;> simp_all

end Cascade.Inquiry.Schema.Bridge.Examples.SeparatingWitnesses
