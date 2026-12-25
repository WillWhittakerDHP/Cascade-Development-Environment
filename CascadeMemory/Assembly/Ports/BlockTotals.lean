import CascadeMemory.Assembly.Ports.BlockProducts

/-!
# Block totals and shares on a series path, over ordered groups and under readings with error

The nodes read cut a path into blocks of segments with nonnegative drops.  Exact readings confine the drops to the
product over blocks of the allocations of the block totals (`path_family_eq_pi`); it is nonempty iff the readings do
not increase (`path_family_nonempty_iff`).  On it the drop of one segment in a block of two or more takes every value
from `0` to the block's total (`segment_drop_values`), though the drops do not vary independently within a block of
positive total (`allocations_ssubset_box`).  A linear question that also involves the segments `o` before the first or
after the last node read has one value iff its coefficients vanish on `o` and are equal within each block of positive
total (`linear_constant_path_iff`).

If the value at each node is known only to lie between `lo` and `hi`, `block_totals_iff` gives the joint set of the
block totals of drops of either sign, whose neighbours share a reading; for nonnegative drops the totals must also be
nonnegative, and nothing more (`nonneg_block_totals_iff`).  `segment_drop_interval_iff` gives the range of
one nonnegative drop in a block of two or more segments, when `lo j ≤ hi i` for all `i ≤ j`, that is, when some
nonincreasing values lie between `lo` and `hi` (`exists_antitone_readings_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

section Group
variable {G : Type*} [AddCommGroup G] {n : ℕ}

theorem nodes_iff_block_totals (q : Fin (n + 1) → G) (T : Fin n → G) :
    (∀ k, q 0 - Fin.partialSum T k = q k) ↔ ∀ k : Fin n, T k = q k.castSucc - q k.succ := by
  constructor
  · intro h k
    rw [← h, ← h k.succ, Fin.partialSum_succ]
    abel
  · intro h k
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => rw [Fin.partialSum_succ, h, ← sub_sub, ih, sub_sub_cancel]

variable [PartialOrder G]

theorem path_family_eq_pi {ι : Fin n → Type*} [∀ k, Fintype (ι k)] (q : Fin (n + 1) → G) :
    {d : ∀ k, ι k → G | (∀ k i, 0 ≤ d k i) ∧ ∀ k, q 0 - Fin.partialSum (fun k => ∑ i, d k i) k = q k} =
      Set.univ.pi fun k => {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = q k.castSucc - q k.succ} := by
  ext d
  simp [nodes_iff_block_totals, forall_and]

variable [IsOrderedAddMonoid G]

theorem allocations_nonempty_iff {ι : Type*} [Fintype ι] [Nonempty ι] {T : G} :
    {d : ι → G | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = T}.Nonempty ↔ 0 ≤ T := by
  classical
  refine ⟨fun ⟨d, h, e⟩ => e ▸ Finset.sum_nonneg fun i _ => h i, fun h => ?_⟩
  exact ⟨Pi.single (Classical.arbitrary ι) T, Pi.single_nonneg.2 h, by simp⟩

theorem path_family_nonempty_iff {ι : Fin n → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (q : Fin (n + 1) → G) :
    {d : ∀ k, ι k → G | (∀ k i, 0 ≤ d k i) ∧ ∀ k, q 0 - Fin.partialSum (fun k => ∑ i, d k i) k = q k}.Nonempty ↔
      Antitone q := by
  simp [path_family_eq_pi, Set.univ_pi_nonempty_iff, allocations_nonempty_iff, Fin.antitone_iff_succ_le]

theorem segment_drop_values {κ : Type*} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)] {T : κ → G}
    (hT : ∀ k, 0 ≤ T k) (k : κ) [Nontrivial (ι k)] (a : ι k) :
    (fun d => d k a) '' Set.univ.pi (fun k => {d : ι k → G | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = T k}) = Set.Icc 0 (T k) := by
  classical
  refine (Set.image_image (fun e : ι k → G => e a) (Function.eval (β := fun k => ι k → G) k) _).symm.trans ?_
  rw [Set.eval_image_univ_pi (Set.univ_pi_nonempty_iff.2 fun k => allocations_nonempty_iff.2 (hT k))]
  obtain ⟨b, hb⟩ := exists_ne a
  ext t
  simpa [and_assoc] using SeriesParallel.share_iff a b hb.symm (T k) t

theorem allocations_ssubset_box {ι : Type*} [Fintype ι] [Nontrivial ι] {T : G} (hT : 0 < T) :
    {d : ι → G | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = T} ⊂ Set.univ.pi fun _ => Set.Icc 0 T := by
  classical
  refine ⟨fun d ⟨h, e⟩ i _ => ⟨h i, e ▸ Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)⟩, fun h => ?_⟩
  simpa [hT.ne'] using (@h 0 fun _ _ => ⟨le_rfl, hT.le⟩).2.symm

end Group

section Error
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {n : ℕ} {lo hi : Fin (n + 1) → G}

theorem block_totals_iff {T : Fin n → G} :
    (∃ q : Fin (n + 1) → G, (∀ k, q k ∈ Set.Icc (lo k) (hi k)) ∧ ∀ k : Fin n, T k = q k.castSucc - q k.succ) ↔
      ∀ i j, lo i + Fin.partialSum T i ≤ hi j + Fin.partialSum T j := by
  simp only [← nodes_iff_block_totals]
  constructor
  · rintro ⟨q, hq, e⟩ i j
    have h1 := (hq i).1
    have h2 := (hq j).2
    rw [← e] at h1 h2
    exact (le_sub_iff_add_le.1 h1).trans (sub_le_iff_le_add.1 h2)
  · intro h
    let x := Finset.univ.sup' Finset.univ_nonempty fun i => lo i + Fin.partialSum T i
    refine ⟨fun k => x - Fin.partialSum T k, fun k => ⟨?_, ?_⟩, fun k => by simp⟩
    · exact le_sub_iff_add_le.2 (Finset.le_sup' (fun i => lo i + Fin.partialSum T i) (Finset.mem_univ k))
    · exact sub_le_iff_le_add.2 (Finset.sup'_le _ _ fun i _ => h i k)

theorem nonneg_block_totals_iff {ι : Fin n → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)] {T : Fin n → G} :
    (∃ q : Fin (n + 1) → G, (∀ k, q k ∈ Set.Icc (lo k) (hi k)) ∧ ∃ d : ∀ k, ι k → G, (∀ k i, 0 ≤ d k i) ∧
        (∀ k, q 0 - Fin.partialSum (fun k => ∑ i, d k i) k = q k) ∧ ∀ k, ∑ i, d k i = T k) ↔
      (∀ i j, lo i + Fin.partialSum T i ≤ hi j + Fin.partialSum T j) ∧ ∀ k, 0 ≤ T k := by
  rw [← block_totals_iff]
  constructor
  · rintro ⟨q, hq, d, h0, hd, e⟩
    obtain rfl : (fun k => ∑ i, d k i) = T := funext e
    exact ⟨⟨q, hq, (nodes_iff_block_totals q _).1 hd⟩, fun k => Finset.sum_nonneg fun i _ => h0 k i⟩
  · rintro ⟨⟨q, hq, hT⟩, h0⟩
    choose d hd using fun k => allocations_nonempty_iff (ι := ι k).2 (h0 k)
    refine ⟨q, hq, d, fun k => (hd k).1, ?_, fun k => (hd k).2⟩
    simp only [(hd _).2]
    exact (nodes_iff_block_totals q T).2 hT

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
theorem exists_antitone_readings_iff :
    (∃ q : Fin (n + 1) → G, Antitone q ∧ ∀ k, q k ∈ Set.Icc (lo k) (hi k)) ↔ ∀ i j, i ≤ j → lo j ≤ hi i := by
  refine ⟨fun ⟨q, ha, hq⟩ i j hij => (hq j).1.trans ((ha hij).trans (hq i).2), fun h => ?_⟩
  refine ⟨fun k => (Finset.Iic k).inf' Finset.nonempty_Iic hi,
    fun i j hij => Finset.inf'_mono _ (Finset.Iic_subset_Iic.2 hij) _, fun k => ⟨?_, ?_⟩⟩
  · exact Finset.le_inf' _ _ fun i hi => h i k (Finset.mem_Iic.1 hi)
  · exact Finset.inf'_le _ (Finset.mem_Iic.2 le_rfl)

theorem segment_drop_interval_iff {ι : Fin n → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (h : ∀ i j, i ≤ j → lo j ≤ hi i) (k : Fin n) [Nontrivial (ι k)] (a : ι k) (t : G) :
    (∃ q : Fin (n + 1) → G, (∀ k, q k ∈ Set.Icc (lo k) (hi k)) ∧ ∃ d : ∀ k, ι k → G, (∀ k i, 0 ≤ d k i) ∧
        (∀ k, q 0 - Fin.partialSum (fun k => ∑ i, d k i) k = q k) ∧ d k a = t) ↔
      0 ≤ t ∧ ∀ i ≤ k.castSucc, ∀ j ≥ k.succ, lo j + t ≤ hi i := by
  have key (q : Fin (n + 1) → G) (hq : Antitone q) : (∃ d : ∀ k, ι k → G, (∀ k i, 0 ≤ d k i) ∧
      (∀ k, q 0 - Fin.partialSum (fun k => ∑ i, d k i) k = q k) ∧ d k a = t) ↔
      0 ≤ t ∧ t ≤ q k.castSucc - q k.succ := by
    have := Set.ext_iff.1 (segment_drop_values (ι := ι) (T := fun k => q k.castSucc - q k.succ)
      (fun k => sub_nonneg.2 (hq k.castSucc_lt_succ.le)) k a) t
    rw [← path_family_eq_pi] at this
    simpa [and_assoc] using this
  constructor
  · rintro ⟨q, hq, hd⟩
    have ha : Antitone q := (path_family_nonempty_iff q).1 (hd.imp fun d h => ⟨h.1, h.2.1⟩)
    obtain ⟨h0, h1⟩ := (key q ha).1 hd
    refine ⟨h0, fun i hi j hj => ?_⟩
    calc lo j + t ≤ q k.succ + (q k.castSucc - q k.succ) := add_le_add ((hq j).1.trans (ha hj)) h1
      _ = q k.castSucc := add_sub_cancel ..
      _ ≤ _ := (ha hi).trans (hq i).2
  · rintro ⟨h0, ht⟩
    -- the highest nonincreasing values up to the block, and the lowest after it
    let up (m : Fin (n + 1)) := (Finset.Iic m).inf' Finset.nonempty_Iic hi
    let dn (m : Fin (n + 1)) := (Finset.Ici m).sup' Finset.nonempty_Ici lo
    have hud {m m' : Fin (n + 1)} (hm : m ≤ m') : dn m' ≤ up m :=
      Finset.sup'_le _ _ fun j hj => Finset.le_inf' _ _ fun i hi =>
        h i j ((Finset.mem_Iic.1 hi).trans (hm.trans (Finset.mem_Ici.1 hj)))
    let q (m : Fin (n + 1)) := if m ≤ k.castSucc then up m else dn m
    have hq : Antitone q := fun m m' hm => by
      dsimp only [q]
      split_ifs with h1 h2 h2
      · exact Finset.inf'_mono _ (Finset.Iic_subset_Iic.2 hm) _
      · exact absurd (hm.trans h1) h2
      · exact hud hm
      · exact Finset.sup'_mono _ (Finset.Ici_subset_Ici.2 hm) _
    refine ⟨q, fun m => ?_, (key q hq).2 ⟨h0, ?_⟩⟩
    · have h1 : lo m ≤ dn m := Finset.le_sup' lo (Finset.mem_Ici.2 le_rfl)
      have h2 : up m ≤ hi m := Finset.inf'_le _ (Finset.mem_Iic.2 le_rfl)
      dsimp only [q]
      split_ifs
      exacts [⟨h1.trans (hud le_rfl), h2⟩, ⟨h1, (hud le_rfl).trans h2⟩]
    · simp only [q, le_refl, if_true, k.castSucc_lt_succ.not_ge, if_false]
      rw [le_sub_comm]
      refine Finset.sup'_le _ _ fun j hj => le_sub_iff_add_le.2 (Finset.le_inf' _ _ fun i hi => ?_)
      exact ht i (Finset.mem_Iic.1 hi) j (Finset.mem_Ici.1 hj)

end Error

theorem linear_constant_path_iff {κ o : Type*} [Fintype κ] [Fintype o] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    [∀ k, Nonempty (ι k)] {T : κ → ℝ} (hT : ∀ k, 0 ≤ T k) (c : ∀ k, ι k → ℝ) (c₀ : o → ℝ) :
    let D := (Set.univ.pi fun k => blockSimplex (ι k) (T k)) ×ˢ {d : o → ℝ | ∀ i, 0 ≤ d i}
    (∀ d ∈ D, ∀ e ∈ D, ∑ k, ∑ i, c k i * d.1 k i + ∑ i, c₀ i * d.2 i = ∑ k, ∑ i, c k i * e.1 k i + ∑ i, c₀ i * e.2 i) ↔
      (∀ k, 0 < T k → ∀ i j, c k i = c k j) ∧ ∀ i, c₀ i = 0 := by
  classical
  intro D
  refine .trans ?_ (and_congr_left' (linear_constant_blocks_iff hT c))
  constructor
  · intro h
    obtain ⟨b, hb⟩ : (Set.univ.pi fun k => blockSimplex (ι k) (T k)).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun k => allocations_nonempty_iff.2 (hT k)
    refine ⟨fun d hd e he => by simpa using h (d, 0) ⟨hd, fun _ => le_rfl⟩ (e, 0) ⟨he, fun _ => le_rfl⟩, fun i => ?_⟩
    simpa [Pi.single_apply] using
      h (b, Pi.single i 1) ⟨hb, Pi.single_nonneg.2 zero_le_one⟩ (b, 0) ⟨hb, fun _ => le_rfl⟩
  · rintro ⟨h, h0⟩ d hd e he
    simp [h0, h _ hd.1 _ he.1]

end Cascade.Assembly.Ports
