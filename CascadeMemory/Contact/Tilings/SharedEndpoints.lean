import CascadeMemory.Contact.Tilings.Contact

/-!
# How much density the tiling results use

In any linear order, finitely many nondegenerate intervals whose consecutive endpoints coincide form a tiling
(`isTiling_of_localNoGap`), and their contact is index adjacency (`meets_iff_adj_of_localNoGap`).  Finiteness is
needed: `noGap_not_covers` indexes intervals of `ℝ` by `WithTop ℕ`, namely `[-1/(k+1), -1/(k+2)]` for `k : ℕ` and then
`[1, 2]`, which leave `0` uncovered.  Density enters only in the other direction,
from covering to coinciding endpoints, and only at two pairs of endpoints for each two consecutive intervals
(`Sorted.localNoGap_iff_not_covBy`).  The two intervals of `Density.int_covers_not_meets` cover, share no endpoint and
do not meet.
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings

open Set

variable {α : Type} [LinearOrder α] {n : ℕ} {a b : Fin (n + 1) → α}

theorem b_le_a_of_consecutive (hn : ∀ i, a i < b i) (hc : ∀ i j : Fin (n + 1), i.val + 1 = j.val → b i ≤ a j)
    {i j : Fin (n + 1)} (hij : i < j) : b i ≤ a j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with h | h
    · exact hc i _ (by simp [h])
    · exact (ih (by omega) h).trans ((hn _).le.trans (hc ⟨j, by omega⟩ _ rfl))

theorem isTiling_of_localNoGap (hn : ∀ i, a i < b i) (hl : LocalNoGap a b) : IsTiling a b := by
  have hba {i j : Fin (n + 1)} (h : i < j) : b i ≤ a j := b_le_a_of_consecutive hn (fun i j h => (hl i j h).le) h
  have ha : Monotone a := fun i j h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (hn i).le.trans (hba h)
  have hb : Monotone b := fun i j h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (hba h).trans (hn j).le
  refine ⟨⟨hn, ha, fun i j hij => disjoint_left.mpr fun x hi hj => ?_⟩, Subset.antisymm (iUnion_subset fun i =>
    Icc_subset_Icc (ha (Fin.zero_le i)) (hb (Fin.le_last i))) fun x hx => ?_⟩
  · rcases hij.lt_or_gt with h | h
    · exact (hi.2.trans_le (hba h)).not_gt hj.1
    · exact (hj.2.trans_le (hba h)).not_gt hi.1
  · obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter (a · ≤ x)).exists_max_image id ⟨0, by simpa using hx.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hmax
    refine mem_iUnion.mpr ⟨k, hk, ?_⟩
    rcases (Fin.le_last k).eq_or_lt with rfl | h
    · exact hx.2
    · rw [hl k ⟨k + 1, by simpa [Fin.lt_def] using h⟩ rfl]
      by_contra hx'
      simpa [Fin.le_def] using hmax _ (not_le.mp hx').le

theorem meets_iff_adj_of_localNoGap (hn : ∀ i, a i < b i) (hl : LocalNoGap a b) (i j : Fin (n + 1)) :
    Meets a b i j ↔ Adj i j := by
  have key {i j : Fin (n + 1)} (hij : i < j) : Meets a b i j ↔ i.val + 1 = j.val := by
    refine ⟨fun ⟨x, hi, hj⟩ => ?_, fun h => ⟨b i, ⟨(hn i).le, le_rfl⟩, (hl i j h).ge, hl i j h ▸ (hn j).le⟩⟩
    by_contra h
    have h2 : i.val + 1 < j.val := lt_of_le_of_ne hij h
    refine ((hj.1.trans hi.2).trans (hl i ⟨i + 1, by omega⟩ rfl).le).not_gt ((hn _).trans_le ?_)
    exact b_le_a_of_consecutive hn (fun i j h => (hl i j h).le) h2
  rcases lt_trichotomy i j with h | rfl | h
  · rw [key h, Adj]; omega
  · exact ⟨fun _ => .inl rfl, fun _ => ⟨a i, ⟨le_rfl, (hn i).le⟩, le_rfl, (hn i).le⟩⟩
  · rw [show Meets a b i j ↔ Meets a b j i from exists_congr fun _ => and_comm, key h, Adj]; omega

theorem Sorted.localNoGap_iff_not_covBy (h : Sorted a b) (hc : Covers a b) :
    LocalNoGap a b ↔ ∀ i j : Fin (n + 1), i.val + 1 = j.val → ¬ b i ⋖ a j ∧ ¬ a j ⋖ min (b i) (b j) := by
  refine ⟨fun hl i j hij => ?_, fun hd => ?_⟩
  · rw [hl i j hij, min_eq_left (h.nondeg j).le]
    exact ⟨fun h => h.lt.false, fun h => h.lt.false⟩
  have hle (i j : Fin (n + 1)) (hij : i.val + 1 = j.val) : b i ≤ a j := by
    by_contra hlt
    obtain ⟨x, h1, h2⟩ := (not_covBy_iff (lt_min (not_le.mp hlt) (h.nondeg j))).mp (hd i j hij).2
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    exact disjoint_left.mp (h.disj i j hlt.ne) ⟨(h.mono hlt.le).trans_lt h1, h2.trans_le (min_le_left _ _)⟩
      ⟨h1, h2.trans_le (min_le_right _ _)⟩
  have hb : Monotone b := fun i j hij => hij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hij =>
    (b_le_a_of_consecutive h.nondeg hle hij).trans (h.nondeg j).le
  refine fun i j hij => (hle i j hij).eq_of_not_lt fun hlt => ?_
  obtain ⟨x, h1, h2⟩ := (not_covBy_iff hlt).mp (hd i j hij).1
  have hx : x ∈ ⋃ i, Icc (a i) (b i) := hc.ge ⟨(h.mono (Fin.zero_le i)).trans ((h.nondeg i).le.trans h1.le),
    h2.le.trans ((h.nondeg j).le.trans (hb (Fin.le_last j)))⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  rcases le_or_gt k i with hki | hki
  · exact (hk.2.trans (hb hki)).not_gt h1
  · exact ((h.mono (Fin.le_def.mpr (by omega))).trans hk.1).not_gt h2

theorem noGap_not_covers : ∃ a b : WithTop ℕ → ℝ, (∀ i, a i < b i) ∧ Monotone a ∧
    (∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧ (∀ i j, i ⋖ j → b i = a j) ∧
    (⋃ i, Icc (a i) (b i)) ≠ Icc (a 0) (b ⊤) := by
  let a : WithTop ℕ → ℝ := WithTop.recTopCoe 1 fun k => -1 / ((k : ℝ) + 1)
  let b : WithTop ℕ → ℝ := WithTop.recTopCoe 2 fun k => -1 / ((k : ℝ) + 2)
  have hneg (k : ℕ) : b k < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hn (i) : a i < b i := by
    induction i using WithTop.recTopCoe with
    | top => norm_num [a, b]
    | coe k => simp only [a, b, WithTop.recTopCoe_coe]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hba (i j) (h : i < j) : b i ≤ a j := by
    induction j using WithTop.recTopCoe with
    | top =>
      lift i to ℕ using h.ne
      exact (hneg i).le.trans zero_le_one
    | coe k =>
      lift i to ℕ using (h.trans (WithTop.coe_lt_top k)).ne
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast WithTop.coe_lt_coe.mp h
      simp only [a, b, WithTop.recTopCoe_coe]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨a, b, hn, fun i j h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (hn i).le.trans (hba i j h),
    fun i j hij => disjoint_left.mpr fun x hi hj => ?_, fun i j h => ?_, fun h => ?_⟩
  · rcases hij.lt_or_gt with h | h
    · exact (hi.2.trans_le (hba i j h)).not_gt hj.1
    · exact (hj.2.trans_le (hba j i h)).not_gt hi.1
  · lift i to ℕ using (h.lt.trans_le le_top).ne
    have : j = ((i + 1 : ℕ) : WithTop ℕ) := h.unique_right (WithTop.coe_covBy_coe.mpr (Order.covBy_add_one i))
    subst this
    show -1 / ((i : ℝ) + 2) = -1 / (((i + 1 : ℕ) : ℝ) + 1)
    push_cast; ring
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (h.ge (show (0 : ℝ) ∈ _ from
      ⟨(hn 0).le.trans (hneg 0).le, by norm_num [b]⟩))
    induction i using WithTop.recTopCoe with
    | top => exact absurd hi.1 (by norm_num [a])
    | coe k => exact (hneg k).not_ge hi.2

end Cascade.Contact.Tilings
