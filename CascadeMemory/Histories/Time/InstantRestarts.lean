import CascadeMemory.Histories.RunGrouping.Runs
import CascadeMemory.Histories.Time.QuestionScopes

/-!
# A stop and a restart at one instant

Leaving one inner instant out of an interval makes two runs of one (`runs_without_instant`).  A history with a stop and
a restart at one instant can have the same durations as a history without occurrences, while the times at which its
condition holds on some side form one run, and those at which it holds on every side omit the instant
(`instant_restart`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set RunGrouping

theorem runs_without_instant {T : Type*} [LinearOrder T] {a t b : T} (h1 : a < t) (h2 : t < b) :
    (runs (Icc a b)).encard = 1 ∧ (runs (Icc a b \ {t})).encard = 2 := by
  have h3 := h1.trans h2
  constructor
  · rw [show runs (Icc a b) = {Icc a b} from ?_, encard_singleton]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨a, left_mem_Icc.2 h3.le, ?_⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact ordConnectedComponent_subset.antisymm (subset_ordConnectedComponent hx Subset.rfl)
    · exact ordConnectedComponent_subset.antisymm (subset_ordConnectedComponent (left_mem_Icc.2 h3.le) Subset.rfl)
  · have ha : a ∈ Icc a b \ {t} := ⟨left_mem_Icc.2 h3.le, h1.ne⟩
    have hb : b ∈ Icc a b \ {t} := ⟨right_mem_Icc.2 h3.le, h2.ne'⟩
    rw [show runs (Icc a b \ {t}) = {(Icc a b \ {t}).ordConnectedComponent a, (Icc a b \ {t}).ordConnectedComponent b}
      from ?_, encard_pair fun e => ?_]
    · have := e ▸ self_mem_ordConnectedComponent.2 hb
      exact (this (mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩))).2 rfl
    · refine Subset.antisymm ?_ (pair_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
      rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩
      rcases lt_or_gt_of_ne hxt with h | h
      · refine .inl (ordConnectedComponent_eq fun z hz => ?_)
        rw [uIcc_of_ge hx.1] at hz
        exact ⟨⟨hz.1, hz.2.trans hx.2⟩, (hz.2.trans_lt h).ne⟩
      · refine .inr (ordConnectedComponent_eq fun z hz => ?_)
        rw [uIcc_of_le hx.2] at hz
        exact ⟨⟨hx.1.trans hz.1, hz.2⟩, (h.trans_le hz.1).ne'⟩

theorem instant_restart : ∃ h h' : Hist (steady Bool) (fun (o : Bool) u w => u = !o ∧ w = o) 0 2 true true,
    h.ops = [(1, false), (1, true)] ∧ h'.ops = [] ∧
      Icc 0 2 ∩ h.timesAny (· = true) = Icc 0 2 ∧ Icc 0 2 ∩ h.timesAll (· = true) = Icc 0 2 \ {1} ∧
      ∀ P s e d, h.TimeIn P s e d ↔ h'.TimeIn P s e d := by
  let h : Hist (steady Bool) (fun (o : Bool) u w => u = !o ∧ w = o) 0 2 true true :=
    .seg (fun _ => true) zero_le_one (fun _ _ _ => rfl) rfl <| .evt false ⟨rfl, rfl⟩ <| .evt true ⟨rfl, rfl⟩ <|
      .seg (fun _ => true) one_le_two (fun _ _ _ => rfl) rfl <| .done 2 true trivial
  let h' : Hist (steady Bool) (fun (o : Bool) u w => u = !o ∧ w = o) 0 2 true true :=
    .seg (fun _ => true) zero_le_two (fun _ _ _ => rfl) rfl <| .done 2 true trivial
  have hv : ∀ t v, h.Visits t v ↔ (0 ≤ t ∧ t ≤ 2 ∧ v = true) ∨ (t = 1 ∧ v = false) := fun t v => by
    simp only [h, Hist.Visits]
    constructor
    · rintro (⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num <;>
        constructor <;> linarith
    · rintro (⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases le_total t 1 with h | h <;> simp [*]
      · simp
  have hv' : ∀ t v, h'.Visits t v ↔ 0 ≤ t ∧ t ≤ 2 ∧ v = true := fun t v => by
    simp only [h', Hist.Visits]
    constructor
    · rintro (h | ⟨rfl, rfl⟩)
      exacts [h, ⟨zero_le_two, le_rfl, rfl⟩]
    · exact .inl
  refine ⟨h, h', rfl, rfl, ?_, ?_, fun P s e d => ?_⟩
  · exact inter_eq_left.2 fun t ht => ⟨true, (hv t _).2 (.inl ⟨ht.1, ht.2, rfl⟩), rfl⟩
  · ext t
    refine and_congr_right fun ht => ⟨fun H e => ?_, fun H v hvt => ?_⟩
    · exact Bool.noConfusion (H false ((hv t _).2 (.inr ⟨e, rfl⟩)))
    · exact ((hv t v).1 hvt).elim (fun h => h.2.2) fun h => absurd h.1 H
  · have key : ∀ t, t ∉ [(1 : ℝ)] → (t ∈ h.timesAny P ↔ t ∈ h'.timesAny P) := fun t ht =>
      exists_congr fun v => and_congr_left fun _ => by
        rw [hv, hv', or_iff_left fun h => ht (by simp [h.1])]
    exact ⟨fun H => H.modify_list _ fun t _ _ ht => key t ht, fun H => H.modify_list _ fun t _ _ ht => (key t ht).symm⟩

end Cascade.Histories.Time
