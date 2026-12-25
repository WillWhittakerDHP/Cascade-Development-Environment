import CascadeMemory.Histories.Time.GapBehaviours
import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# What the occurrences and the visits of a history leave open

The values that a history has at each instant after each number of steps (`Hist.VisitsAfter`) are what remains of it
when the cuts of its segments are forgotten.  Let two histories over one span be read by `π` and `ρ`, and let operations
start at formed values.  They have the same log and the same readouts at each instant after as many steps exactly when
they have the same readout at the start, the same occurrences with the same readouts before and after each, and the same
readouts at each instant (`readouts_after_iff`).

* The visits and the ends alone do not give the number of occurrences: a change and its reversal at one instant may be
  repeated (`Examples.RepeatedReversal.same_visits`).
* With the log as well, they do not give the values before and after an occurrence
  (`Examples.ExchangedSides.same_visits_and_log`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u w

variable {T : Type u} {V W K : Type*} {O : Type w}

theorem InGap.start_le [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {c : T} :
    ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V}, Follows D Ev c a l p → ∀ {n t}, InGap c a l n t → a ≤ t
  | _, [], _, _, 0, _, ht => ht.1
  | _, _ :: _, _, _, 0, _, ht => ht.1
  | _, _ :: _, _, h, _ + 1, _, ht => h.1.trans (InGap.start_le h.2.2.2 ht)

theorem map_stepsOf_eq [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {π : V → K} {ρ : W → K} {c : T} :
    ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V} {q : ℕ → T → W},
    Follows D Ev c a l p → (∀ n t, InGap c a l n t → π (p n t) = ρ (q n t)) →
      (stepsOf l p).map (Step.map π) = (stepsOf l q).map (Step.map ρ)
  | _, [], _, _, _, _ => rfl
  | a, e :: l, p, q, h, H => by
    have h0 := H 0 e.1 ⟨h.1, le_rfl⟩
    have h1 := H 1 e.1 (Follows.start_mem h.2.2.2)
    simp only [stepsOf, List.map_cons, Step.map, h0, h1]
    exact congrArg _ (map_stepsOf_eq h.2.2.2 fun n t ht => H (n + 1) t ht)

theorem readout_eq_of_steps [PartialOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {π : V → K} {ρ : W → K}
    {c : T} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V} {q : ℕ → T → W},
    Follows D Ev c a l p → π (p 0 a) = ρ (q 0 a) →
      (stepsOf l p).map (Step.map π) = (stepsOf l q).map (Step.map ρ) →
      (∀ n t, InGap c a l n t → (∀ e ∈ l, e.1 ≠ t) → π (p n t) = ρ (q n t)) →
      ∀ n t, InGap c a l n t → π (p n t) = ρ (q n t)
  | _, [], _, _, _, _, _, H, n, t, ht => H n t ht (by simp)
  | a, e :: l, p, q, h, h0, hs, H, n, t, ht => by
    simp only [stepsOf, List.map_cons, Step.map, List.cons.injEq, Step.mk.injEq, true_and] at hs
    obtain ⟨⟨hpre, hpost⟩, hs⟩ := hs
    have hr := h.2.2.2
    cases n with
    | zero =>
      by_cases hta : t = a
      · exact hta ▸ h0
      by_cases hte : t = e.1
      · exact hte ▸ hpre
      refine H 0 t ht fun d hd hdt => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hte hdt.symm
      · obtain ⟨k, -, hk, -⟩ := hr.exists_hist
        exact hte (ht.2.antisymm (hdt ▸ (k.ops_time (hk.symm ▸ hd)).1))
    | succ n =>
      refine readout_eq_of_steps (p := fun n => p (n + 1)) (q := fun n => q (n + 1)) hr hpost hs
        (fun n t ht hn => ?_) n t ht
      by_cases hte : e.1 = t
      · -- the first gap of the rest is the only one that contains its start
        subst hte
        match l, n, hr, ht with
        | [], 0, _, _ => exact hpost
        | _ :: _, 0, _, _ => exact hpost
        | d :: l, n + 1, hr, ht =>
          exact absurd ((InGap.start_le hr.2.2.2 ht).antisymm hr.1) (hn d List.mem_cons_self)
      · exact H (n + 1) t ht (List.forall_mem_cons.2 ⟨hte, hn⟩)

theorem readouts_after_iff [LinearOrder T] {D : SegmentLaw T V} {D' : SegmentLaw T W} {Ev : O → V → V → Prop}
    {Ev' : O → W → W → Prop} (hΦ : ∀ o x z, Ev o x z → D.Φ x) (hΦ' : ∀ o x z, Ev' o x z → D'.Φ x) (π : V → K)
    (ρ : W → K) {a c : T} {x y : V} {x' y' : W} (h : Hist D Ev a c x y) (h' : Hist D' Ev' a c x' y') :
    (h.ops = h'.ops ∧ ∀ n t k, (∃ v, h.VisitsAfter n t v ∧ π v = k) ↔ ∃ v, h'.VisitsAfter n t v ∧ ρ v = k) ↔
      π x = ρ x' ∧ h.stepList.map (Step.map π) = h'.stepList.map (Step.map ρ) ∧
        ∀ t k, (∃ v, h.Visits t v ∧ π v = k) ↔ ∃ v, h'.Visits t v ∧ ρ v = k := by
  obtain ⟨p, h1, h2, -, h3, h4⟩ := h.exists_follows hΦ
  obtain ⟨q, h1', h2', -, h3', h4'⟩ := h'.exists_follows hΦ'
  constructor
  · rintro ⟨hl, H⟩
    rw [← hl] at h1' h3' h4'
    have key n t (ht : InGap c a h.ops n t) : π (p n t) = ρ (q n t) := by
      obtain ⟨v, hv, e⟩ := (H n t _).1 ⟨_, (h4 n t _).2 ⟨ht, rfl⟩, rfl⟩
      rw [← e, ((h4' n t v).1 hv).2]
    refine ⟨h2 ▸ h2' ▸ key 0 a h1.start_mem, h3 ▸ h3' ▸ map_stepsOf_eq h1 key, fun t k => ?_⟩
    exact Hist.visits_readout_iff H t k
  · rintro ⟨h0, hs, H⟩
    have hl : h.ops = h'.ops := Hist.ops_eq_of_readouts hs
    rw [← hl] at h1' h3' h4'
    refine ⟨hl, fun n t k => ?_⟩
    have key := readout_eq_of_steps (π := π) (ρ := ρ) h1 (h2 ▸ h2' ▸ h0) (h3 ▸ h3' ▸ hs) fun n t ht hn => by
      obtain ⟨v, hv, e⟩ := (H t _).1 ⟨_, h.visits_iff_exists_after.2 ⟨n, (h4 n t _).2 ⟨ht, rfl⟩⟩, rfl⟩
      rw [← e, h'.visits_unique_of_no_step
        (fun hs => let ⟨e, he, e'⟩ := (h'.stepAt_iff_ops t).1 hs; hn e (hl ▸ he) e') hv
        (h'.visits_iff_exists_after.2 ⟨n, (h4' n t _).2 ⟨ht, rfl⟩⟩)]
    simp only [h4, h4', and_assoc, exists_and_left, exists_eq_left]
    exact and_congr_right fun ht => by rw [key n t ht]

namespace Examples.RepeatedReversal

/-- No segment changes the value. -/
def D : SegmentLaw ℕ Bool := .ofFormed (fun _ => True) (.const id) fun _ _ _ _ _ _ => rfl

theorem same_visits : ∃ h h' : Hist D (fun (_ : Unit) u w => w = !u) 0 0 false false,
    (∀ t v, h.Visits t v ↔ h'.Visits t v) ∧ h.ops.length = 2 ∧ h'.ops.length = 4 := by
  refine ⟨.evt () rfl <| .evt () rfl <| .done 0 false trivial,
    .evt () rfl <| .evt () rfl <| .evt () rfl <| .evt () rfl <| .done 0 false trivial, fun t v => ?_, rfl, rfl⟩
  simp only [Hist.Visits, Bool.not_false, Bool.not_true]
  tauto

end Examples.RepeatedReversal

namespace Examples.ExchangedSides

/-- Every behaviour is admitted. -/
def D : SegmentLaw ℕ Bool := .ofFormed (fun _ => True) (.const fun _ => ()) fun _ _ _ _ _ _ => rfl

theorem same_visits_and_log : ∃ h h' : Hist D (fun (_ : Unit) u w => w = !u) 0 2 false true,
    (∀ t v, h.Visits t v ↔ h'.Visits t v) ∧ h.ops = h'.ops ∧ h.stepList = [⟨1, (), false, true⟩] ∧
      h'.stepList = [⟨1, (), true, false⟩] := by
  have adm (a b : ℕ) (p : ℕ → Bool) : D.L.Adm a b p := ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩
  refine ⟨.seg (fun _ => false) zero_le_one (adm ..) rfl <| .evt () rfl <|
      .seg (fun _ => true) one_le_two (adm ..) rfl <| .done 2 true trivial,
    .seg (fun t => decide (t = 1)) zero_le_one (adm ..) rfl <| .evt () rfl <|
      .seg (fun t => decide (t = 2)) one_le_two (adm ..) rfl <| .done 2 true trivial, fun t v => ?_, rfl, rfl, rfl⟩
  simp only [Hist.Visits]
  by_cases ht : t ≤ 2
  · interval_cases t <;> cases v <;> simp
  · simp only [show ¬ t ≤ 2 from ht, show ¬ t ≤ 1 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, false_and,
      and_false, or_false]

end Examples.ExchangedSides

end Cascade.Histories.Time
