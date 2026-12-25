import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# The time that a set occupies in a window

`Dur S s e d` cuts the window `[s, e]` into finitely many pieces, on the open interior of each of which `S` holds
throughout or nowhere, and adds the lengths of the first kind.  The total is the Lebesgue measure of `S` in the window
(`Dur.volume_eq`), so it does not depend on the pieces (`Dur.unique`).  A set has such a total exactly when, inside the
window, membership is constant between finitely many dates (`Dur.iff_volume`).  The total reads the open window only and
does not change when `S` is changed at finitely many instants (`Dur.modify_list`).  The irrational instants of
`[0, 1]` have measure `1` and no such total (`irrational_no_dur`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set MeasureTheory

/-- `S` occupies the total time `d` of the window `[s, e]`: consecutive pieces share an end, and `S` holds throughout
(`full`) or nowhere (`empty`) on the open interior of each. -/
inductive Dur (S : Set ℝ) : ℝ → ℝ → ℝ → Prop
  | full {s e : ℝ} (hse : s ≤ e) (h : ∀ t, s < t → t < e → t ∈ S) : Dur S s e (e - s)
  | empty {s e : ℝ} (hse : s ≤ e) (h : ∀ t, s < t → t < e → t ∉ S) : Dur S s e 0
  | cat {s m e d₁ d₂ : ℝ} : Dur S s m d₁ → Dur S m e d₂ → Dur S s e (d₁ + d₂)

namespace Dur

variable {S S' : Set ℝ} {s m e d d' d₁ d₂ : ℝ}

theorem of_eq (h : Dur S s e d) (hd : d = d') : Dur S s e d' := hd ▸ h

theorem le (h : Dur S s e d) : s ≤ e := by
  induction h with
  | full h _ => exact h
  | empty h _ => exact h
  | cat _ _ h₁ h₂ => exact h₁.trans h₂

theorem nonneg (h : Dur S s e d) : 0 ≤ d := by
  induction h with
  | full h _ => exact sub_nonneg.2 h
  | empty _ _ => exact le_rfl
  | cat _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem le_span (h : Dur S s e d) : d ≤ e - s := by
  induction h with
  | full _ _ => exact le_rfl
  | empty h _ => exact sub_nonneg.2 h
  | cat _ _ h₁ h₂ => linarith

theorem volume_eq (h : Dur S s e d) : volume (S ∩ Ioc s e) = ENNReal.ofReal d := by
  have off (S : Set ℝ) (s e : ℝ) : volume (S ∩ Ioc s e) = volume (S ∩ Ioo s e) :=
    measure_congr (ae_eq_set_inter (by rfl) Ioo_ae_eq_Ioc.symm)
  induction h with
  | @full s e _ h => rw [off, inter_eq_right.2 fun t (ht : t ∈ Ioo s e) => h t ht.1 ht.2, Real.volume_Ioo]
  | @empty s e _ h =>
    rw [off, (disjoint_left.2 fun t hS ht => h t ht.1 ht.2 hS : Disjoint S (Ioo s e)).inter_eq, measure_empty,
      ENNReal.ofReal_zero]
  | @cat s m e d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    rw [ENNReal.ofReal_add h₁.nonneg h₂.nonneg, ← ih₁, ← ih₂, ← Ioc_union_Ioc_eq_Ioc h₁.le h₂.le,
      ← measure_inter_add_sdiff _ (measurableSet_Iic (a := m))]
    congr 2 <;> ext t <;> simp only [mem_inter_iff, mem_union, mem_Ioc, mem_Iic, mem_sdiff, not_le]
    · exact ⟨fun ⟨⟨hS, h⟩, ht⟩ => ⟨hS, h.elim id fun h => absurd h.1 ht.not_gt⟩, fun ⟨hS, h⟩ => ⟨⟨hS, .inl h⟩, h.2⟩⟩
    · exact ⟨fun ⟨⟨hS, h⟩, ht⟩ => ⟨hS, h.elim (fun h => absurd h.2 ht.not_ge) id⟩, fun ⟨hS, h⟩ => ⟨⟨hS, .inr h⟩, h.1⟩⟩

theorem mono (h : Dur S s e d) (h' : Dur S' s e d') (hs : ∀ t, s < t → t < e → t ∈ S' → t ∈ S) : d' ≤ d := by
  rw [← ENNReal.ofReal_le_ofReal_iff h.nonneg, ← h'.volume_eq, ← h.volume_eq]
  refine measure_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton e : volume {e} = 0)] with t ht hS
  exact ⟨hs t hS.2.1 (hS.2.2.lt_of_ne ht) hS.1, hS.2⟩

theorem unique (h : Dur S s e d) (h' : Dur S s e d') : d = d' :=
  le_antisymm (h'.mono h fun _ _ _ => id) (h.mono h' fun _ _ _ => id)

theorem point (S : Set ℝ) (s : ℝ) : Dur S s s 0 := empty le_rfl fun _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl s)

theorem eq_zero_of_point (h : Dur S s s d) : d = 0 := h.unique (point S s)

theorem eq_zero_of_empty (h : Dur S s e d) (hS : ∀ t, s < t → t < e → t ∉ S) : d = 0 := h.unique (empty h.le hS)

theorem eq_span_of_full (h : Dur S s e d) (hS : ∀ t, s < t → t < e → t ∈ S) : d = e - s := h.unique (full h.le hS)

theorem exists_mem_of_pos (h : Dur S s e d) (hd : 0 < d) : ∃ t, s < t ∧ t < e ∧ t ∈ S := by
  by_contra! hn
  exact hd.ne' (h.eq_zero_of_empty hn)

theorem split (h : Dur S s e d) (h₁ : s ≤ m) (h₂ : m ≤ e) : ∃ d₁ d₂, Dur S s m d₁ ∧ Dur S m e d₂ ∧ d = d₁ + d₂ := by
  induction h with
  | full _ hS =>
    exact ⟨_, _, full h₁ fun t a b => hS t a (b.trans_le h₂), full h₂ fun t a b => hS t (h₁.trans_lt a) b, by ring⟩
  | empty _ hS =>
    exact ⟨_, _, empty h₁ fun t a b => hS t a (b.trans_le h₂), empty h₂ fun t a b => hS t (h₁.trans_lt a) b, by ring⟩
  | @cat s n e _ _ k₁ k₂ ih₁ ih₂ =>
    rcases le_total m n with hm | hm
    · obtain ⟨a, b, ha, hb, rfl⟩ := ih₁ h₁ hm
      exact ⟨a, _, ha, hb.cat k₂, by ring⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := ih₂ hm h₂
      exact ⟨_, b, k₁.cat ha, hb, by ring⟩

theorem exists_of_constant_off (F : Finset ℝ) (hse : s ≤ e)
    (hF : ∀ u v, s < u → u ≤ v → v < e → Disjoint (F : Set ℝ) (Icc u v) → (u ∈ S ↔ v ∈ S)) : ∃ d, Dur S s e d := by
  induction hn : (F.filter (· ∈ Ioo s e)).card using Nat.strong_induction_on generalizing s e with
  | _ n ih =>
    subst hn
    rcases (F.filter (· ∈ Ioo s e)).eq_empty_or_nonempty with h0 | ⟨m, hm⟩
    · have free u v (hu : s < u) (hv : v < e) : Disjoint (F : Set ℝ) (Icc u v) := disjoint_left.2 fun t ht h =>
        Finset.notMem_empty t (h0 ▸ Finset.mem_filter.2 ⟨ht, hu.trans_le h.1, h.2.trans_lt hv⟩)
      by_cases hS : ∃ u, s < u ∧ u < e ∧ u ∈ S
      · obtain ⟨u, h1, h2, hu⟩ := hS
        refine ⟨_, .full hse fun t ht1 ht2 => ?_⟩
        rcases le_total u t with h | h
        · exact (hF u t h1 h ht2 (free _ _ h1 ht2)).1 hu
        · exact (hF t u ht1 h h2 (free _ _ ht1 h2)).2 hu
      · exact ⟨_, .empty hse fun t h1 h2 ht => hS ⟨t, h1, h2, ht⟩⟩
    · obtain ⟨hmF, h1, h2⟩ := Finset.mem_filter.1 hm
      have fewer {s' e' : ℝ} (hs : s ≤ s') (he : e' ≤ e) (hm' : m ∉ Ioo s' e') :
          (F.filter (· ∈ Ioo s' e')).card < (F.filter (· ∈ Ioo s e)).card :=
        Finset.card_lt_card ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1,
          Ioo_subset_Ioo hs he (Finset.mem_filter.1 ht).2⟩, fun H => hm' (Finset.mem_filter.1 (H hm)).2⟩
      obtain ⟨d₁, k₁⟩ := ih _ (fewer le_rfl h2.le fun h => h.2.false) h1.le
        (fun u v a b c => hF u v a b (c.trans h2)) rfl
      obtain ⟨d₂, k₂⟩ := ih _ (fewer h1.le le_rfl fun h => h.1.false) h2.le
        (fun u v a b c => hF u v (h1.trans a) b c) rfl
      exact ⟨_, k₁.cat k₂⟩

theorem iff_volume : Dur S s e d ↔ s ≤ e ∧ d = volume.real (S ∩ Ioc s e) ∧
    ∃ F : Finset ℝ, ∀ u v, s < u → u ≤ v → v < e → Disjoint (F : Set ℝ) (Icc u v) → (u ∈ S ↔ v ∈ S) := by
  have val {d : ℝ} (h : Dur S s e d) : d = volume.real (S ∩ Ioc s e) := by
    rw [Measure.real, h.volume_eq, ENNReal.toReal_ofReal h.nonneg]
  refine ⟨fun h => ⟨h.le, val h, ?_⟩, fun ⟨h, hd, F, hF⟩ => ?_⟩
  · clear val
    induction h with
    | full _ hS => exact ⟨∅, fun u v a b c _ => iff_of_true (hS u a (b.trans_lt c)) (hS v (a.trans_le b) c)⟩
    | empty _ hS => exact ⟨∅, fun u v a b c _ => iff_of_false (hS u a (b.trans_lt c)) (hS v (a.trans_le b) c)⟩
    | @cat s m e _ _ _ _ ih₁ ih₂ =>
      obtain ⟨F, hF⟩ := ih₁
      obtain ⟨G, hG⟩ := ih₂
      refine ⟨insert m (F ∪ G), fun u v a b c h => ?_⟩
      simp only [Finset.coe_insert, Finset.coe_union, disjoint_insert_left, disjoint_union_left, mem_Icc, not_and,
        not_le] at h
      rcases le_or_gt u m with hu | hu
      · exact hF u v a b (h.1 hu) h.2.1
      · exact hG u v hu b c h.2.2
  · obtain ⟨d', h'⟩ := exists_of_constant_off F h hF
    exact h'.of_eq ((val h').trans hd.symm)

theorem modify_list (l : List ℝ) (h : Dur S s e d) (hl : ∀ t, s < t → t < e → t ∉ l → (t ∈ S ↔ t ∈ S')) :
    Dur S' s e d := by
  obtain ⟨hse, hd, F, hF⟩ := iff_volume.1 h
  refine iff_volume.2 ⟨hse, hd.trans ?_, F ∪ l.toFinset, fun u v a b c hd => ?_⟩
  · refine congrArg ENNReal.toReal (measure_congr (μ := volume) (s := S ∩ Ioc s e) (t := S' ∩ Ioc s e) ?_)
    have h0 : volume {t | t ∈ e :: l} = 0 := (List.finite_toSet _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
    simp only [List.mem_cons, not_or] at ht
    exact (and_congr_left fun (h : s < t ∧ t ≤ e) => hl t h.1 (h.2.lt_of_ne ht.1) ht.2)
  · simp only [Finset.coe_union, disjoint_union_left, List.coe_toFinset] at hd
    have off {t} (ht : t ∈ Icc u v) : t ∉ l := fun h => disjoint_left.1 hd.2 h ht
    rw [← hl u a (b.trans_lt c) (off ⟨le_rfl, b⟩), ← hl v (a.trans_le b) c (off ⟨b, le_rfl⟩)]
    exact hF u v a b c hd.1

theorem congr (h : Dur S s e d) (hS : ∀ t, s < t → t < e → (t ∈ S ↔ t ∈ S')) : Dur S' s e d :=
  h.modify_list [] fun t a b _ => hS t a b

theorem of_finite (l : List ℝ) (hse : s ≤ e) (hS : ∀ t, s < t → t < e → t ∈ S → t ∈ l) : Dur S s e 0 :=
  (empty (S := ∅) hse fun _ _ _ => id).modify_list l fun t a b hl => iff_of_false id fun h => hl (hS t a b h)

theorem compl (h : Dur S s e d) : Dur Sᶜ s e (e - s - d) := by
  induction h with
  | full h hS => exact (empty (S := Sᶜ) h fun t a b ht => ht (hS t a b)).of_eq (by ring)
  | empty h hS => exact (full (S := Sᶜ) h hS).of_eq (by ring)
  | cat _ _ h₁ h₂ => exact (h₁.cat h₂).of_eq (by ring)

theorem Icc {u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) (hve : v ≤ e) : Dur (Set.Icc u v) s e (v - u) :=
  ((empty (S := Set.Icc u v) hsu fun _ _ b h => b.not_ge h.1).cat
    ((full (S := Set.Icc u v) huv fun _ a b => ⟨a.le, b.le⟩).cat <|
      empty (S := Set.Icc u v) hve fun _ a _ h => a.not_ge h.2)).of_eq (by ring)

theorem exists_Ioo (h : Dur S s e d) (hd : 0 < d) : ∃ u w, s ≤ u ∧ u < w ∧ w ≤ e ∧ Ioo u w ⊆ S := by
  induction h with
  | @full s e _ hS => exact ⟨s, e, le_rfl, sub_pos.1 hd, le_rfl, fun t ht => hS t ht.1 ht.2⟩
  | empty _ _ => exact absurd hd (lt_irrefl 0)
  | cat h₁ h₂ ih₁ ih₂ =>
    rcases h₁.nonneg.eq_or_lt with h | h
    · obtain ⟨u, w, a, b, c, hS⟩ := ih₂ (by linarith)
      exact ⟨u, w, h₁.le.trans a, b, c, hS⟩
    · obtain ⟨u, w, a, b, c, hS⟩ := ih₁ h
      exact ⟨u, w, a, b, c.trans h₂.le, hS⟩

end Dur

theorem irrational_no_dur : volume ({t | Irrational t} ∩ Ioc 0 1) = 1 ∧
    (∀ d, ¬ Dur {t | Irrational t} 0 1 d) ∧ ∀ S ⊆ {t | Irrational t}, ∀ d, Dur S 0 1 d → d = 0 := by
  have part : ∀ S ⊆ {t | Irrational t}, ∀ d, Dur S 0 1 d → d = 0 := fun S hS d h => by
    by_contra hd
    obtain ⟨u, w, -, huw, -, hh⟩ := h.exists_Ioo (h.nonneg.lt_of_ne' hd)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn huw
    exact hS (hh ⟨h1, h2⟩) ⟨q, rfl⟩
  have full : volume ({t | Irrational t} ∩ Ioc 0 1) = 1 := by
    have h0 : volume {t | Irrational t}ᶜ = 0 :=
      ((countable_range ((↑) : ℚ → ℝ)).mono fun t ht => not_not.1 ht).measure_zero _
    rw [inter_comm, measure_inter_conull h0, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  refine ⟨full, fun d h => ?_, part⟩
  have := h.volume_eq
  rw [part _ Subset.rfl d h, full] at this
  simp at this

end Cascade.Histories.Time
