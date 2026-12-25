import CascadeMemory.Histories.Time.AnsweringHistories
import CascadeMemory.Histories.Time.Onsets
import CascadeMemory.Histories.Time.ReadoutLifting
import Mathlib.Data.List.Forall2

/-!
# Answering histories step by step

A history of one system is answered in another by a history with the same times and operations in which each step has
related values before and after it, and in which the values visited after as many steps at each instant are related.
One history is answered when its segments, and the steps of the operations that occur in it, are
(`Hist.exists_related`).

Every history is answered from every related formed value exactly when every segment and every step is
(`hist_answers_steps_iff`).  This only asks that operations end at formed values.  Necessity already follows when the
answering history keeps the steps related and visits no value without a related one (`answers_of_hist`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v v' w

variable {T : Type u} {V : Type v} {W : Type v'} {O : Type w}

/-- The occurrences have the same time and operation, and related values before and after. -/
def StepRel (R : W → V → Prop) (s' : Step T O W) (s : Step T O V) : Prop :=
  s'.stamp = s.stamp ∧ R s'.pre s.pre ∧ R s'.post s.post

theorem Hist.exists_related [Preorder T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {Φ : W → Prop} {R : W → V → Prop}
    (hΦ : ∀ w, E.Φ w → Φ w) (hΦ' : ∀ w v, Φ w → R w v → D.Φ v → E.Φ w)
    (hs : SegAnswers D.L.Adm Φ E.L.Adm R) {a c : T} {x y : V} (h : Hist D Ev a c x y)
    (hE : ∀ e ∈ h.ops, StepAnswers (Ev e.2) Φ (Ev' e.2) R) {w : W} (hw : Φ w) (hR : R w x) :
    ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, List.Forall₂ (StepRel R) h'.stepList h.stepList ∧
      ∀ n t, (∀ v, h.VisitsAfter n t v → ∃ u, h'.VisitsAfter n t u ∧ R u v) ∧
          ∀ u, h'.VisitsAfter n t u → ∃ v, h.VisitsAfter n t v ∧ R u v := by
  induction h generalizing w with
  | done a x hx =>
    refine ⟨w, hR, .done a w (hΦ' w x hw hR hx), .nil, fun n t => ?_⟩
    simp only [Hist.VisitsAfter]
    exact ⟨fun v hv => ⟨w, ⟨hv.1, hv.2.1, rfl⟩, hv.2.2 ▸ hR⟩, fun u hu => ⟨x, ⟨hu.1, hu.2.1, rfl⟩, hu.2.2 ▸ hR⟩⟩
  | @seg a b c x y p hab hp hx rest ih =>
    obtain ⟨q, hq, e, he⟩ := hs hab hp w hw (hx.symm ▸ hR)
    obtain ⟨z, hz, r, h1, h2⟩ := ih hE (hΦ _ (E.formed hq b hab le_rfl)) (he b hab le_rfl)
    refine ⟨z, hz, .seg q hab hq e r, h1, fun n t => ?_⟩
    simp only [Hist.VisitsAfter]
    refine ⟨fun v hv => ?_, fun u hu => ?_⟩
    · rcases hv with ⟨h0, ⟨h3, h4⟩, rfl⟩ | hv
      · exact ⟨q t, .inl ⟨h0, ⟨h3, h4⟩, rfl⟩, he t h3 h4⟩
      · obtain ⟨u, hu, hr⟩ := (h2 n t).1 v hv
        exact ⟨u, .inr hu, hr⟩
    · rcases hu with ⟨h0, ⟨h3, h4⟩, rfl⟩ | hu
      · exact ⟨p t, .inl ⟨h0, ⟨h3, h4⟩, rfl⟩, he t h3 h4⟩
      · obtain ⟨v, hv, hr⟩ := (h2 n t).2 u hu
        exact ⟨v, .inr hv, hr⟩
  | @evt a c x x₁ y o ho rest ih =>
    obtain ⟨w₁, ho', hw₁, e⟩ := hE _ List.mem_cons_self ho w hw hR
    obtain ⟨z, hz, r, h1, h2⟩ := ih (fun e he => hE e (List.mem_cons_of_mem _ he)) hw₁ e
    refine ⟨z, hz, .evt o ho' r, .cons ⟨rfl, hR, e⟩ h1, fun n t => ?_⟩
    cases n with
    | zero =>
      simp only [Hist.VisitsAfter]
      exact ⟨fun v hv => ⟨w, ⟨hv.1, rfl⟩, hv.2 ▸ hR⟩, fun u hu => ⟨x, ⟨hu.1, rfl⟩, hu.2 ▸ hR⟩⟩
    | succ n => exact h2 n t

theorem answers_of_hist [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y)
    (H : ∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, List.Forall₂ (StepRel R) h'.stepList h.stepList ∧
        ∀ t u, h'.Visits t u → ∃ v, h.Visits t v ∧ R u v) :
    SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  refine ⟨fun a c p hac hp w hw hR => ?_, fun o x y ho w hw hR => ?_⟩
  · obtain ⟨z, -, h', h1, h2⟩ := H a c _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl))) w hw hR
    have e : h'.ops = [] := by
      rw [← h'.stepList_stamp, List.map_eq_nil_iff]
      exact List.forall₂_nil_right_iff.1 h1
    obtain ⟨p', hp', hx, -, hv⟩ := exists_segment_of_no_step h' e
    refine ⟨p', hp', hx, fun t h3 h4 => ?_⟩
    have vis : h'.Visits t (p' t) := (hv t _).2 ⟨⟨h3, h4⟩, rfl⟩
    obtain ⟨v, hv'', hr⟩ := h2 t _ vis
    rcases hv'' with ⟨-, -, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hr
  · obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨z, hz, h', h1, -⟩ := H a a x y (.evt o ho (.done a y (hD o x y ho))) w hw hR
    obtain ⟨s, l, hs, hl, e⟩ := List.forall₂_cons_right_iff.1 h1
    obtain rfl := List.forall₂_nil_right_iff.1 hl
    have ha : h'.StepAt a := by
      have := h'.stepList_time (s := s) (by simp [e])
      exact ⟨s, by simp [e], le_antisymm this.2 this.1⟩
    obtain ⟨s₁, m₁, -, e₁⟩ := h'.start_is_pre ha
    obtain ⟨s₂, m₂, -, e₂⟩ := h'.stop_is_post ha
    rw [e, List.mem_singleton] at m₁ m₂
    subst m₁ m₂ e₁ e₂
    have ho' := h'.stepList_ev (s := s₂) (by simp [e])
    rw [show s₂.op = o from congrArg Prod.snd hs.1] at ho'
    exact ⟨_, ho', hE _ _ _ ho', hs.2.2⟩

theorem hist_answers_steps_iff [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, List.Forall₂ (StepRel R) h'.stepList h.stepList ∧
        ∀ n t, (∀ v, h.VisitsAfter n t v → ∃ u, h'.VisitsAfter n t u ∧ R u v) ∧
          ∀ u, h'.VisitsAfter n t u → ∃ v, h.VisitsAfter n t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  refine ⟨fun H => answers_of_hist hD hE fun a c x y h w hw hR => ?_,
    fun ⟨h₁, h₂⟩ a c x y h w hw hR => Hist.exists_related (fun _ h => h) (fun _ _ h _ _ => h) h₁ h (fun e _ =>
      h₂ e.2) hw hR⟩
  obtain ⟨z, hz, h', h1, h2⟩ := H a c x y h w hw hR
  refine ⟨z, hz, h', h1, fun t u hu => ?_⟩
  obtain ⟨n, hn⟩ := (Hist.visits_iff_exists_after ..).1 hu
  obtain ⟨v, hv, hr⟩ := (h2 n t).2 _ hn
  exact ⟨v, (Hist.visits_iff_exists_after ..).2 ⟨n, hv⟩, hr⟩

end Cascade.Histories.Time
