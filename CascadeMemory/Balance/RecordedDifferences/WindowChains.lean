import CascadeMemory.Balance.RecordedDifferences.ContributorCounts

/-!
# Least covers of windows, and the uniform cap

Numbers with `0 ≤ q i ≤ u i`, `u i` natural, are to sum to at least an integer `d i j` over each window. If real
numbers do this, the least sum is attained by natural numbers and is the greatest weight of a chain of windows, one
that adds the demand of each window it runs through and pays `u i` for each interval it goes back over
(`exists_least_cover`). So with one cap on every branch and interval and a history, the least sum of contributor
numbers over a set of intervals is the greatest weight of a chain, and the real relaxation with rounded demands has
the same value (`exists_least_counts`).

Over all intervals, if no window demands more than the number `k` of branches, disjoint windows suffice: the least sum
is the greatest total demand of a family of pairwise disjoint windows (`exists_least_counts_disjoint`). When some window
demands more than `k`, such families can fall short of it (`disjoint_windows_insufficient`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

section General

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}

/-- `q` keeps within `0` and `u` on the intervals `1, …, m` and sums to at least `d i j` over each window. -/
def IsCover (m : ℕ) (u : ℕ → ℕ) (d : ℕ → ℕ → ℤ) (q : ℕ → F) : Prop :=
  (∀ i ∈ Ioc 0 m, 0 ≤ q i ∧ q i ≤ u i) ∧ ∀ i j, i < j → j ≤ m → (d i j : F) ≤ R q i j

/-- `Chain m u d i w`: a chain from cut `0` to cut `i` of weight `w`. It runs through windows, adding their demands,
passes over single intervals free of charge, and goes back over interval `i` at the price `u i`. -/
inductive Chain (m : ℕ) (u : ℕ → ℕ) (d : ℕ → ℕ → ℤ) : ℕ → ℤ → Prop
  | start : Chain m u d 0 0
  | window {i j : ℕ} {w : ℤ} : Chain m u d i w → i < j → j ≤ m → Chain m u d j (w + d i j)
  | skip {i : ℕ} {w : ℤ} : Chain m u d i w → i < m → Chain m u d (i + 1) w
  | back {i : ℕ} {w : ℤ} : Chain m u d (i + 1) w → Chain m u d i (w - u (i + 1))

theorem Chain.le {u : ℕ → ℕ} {d : ℕ → ℕ → ℤ} {q : ℕ → F} (hq : IsCover m u d q) {i : ℕ} {w : ℤ}
    (h : Chain m u d i w) : i ≤ m ∧ (w : F) ≤ R q 0 i := by
  induction h with
  | start => simp [R_self]
  | @window i j w _ hij hj ih =>
    have := hq.2 i j hij hj
    have := R_add (r := q) (Nat.zero_le i) hij.le
    refine ⟨hj, ?_⟩
    push_cast
    linarith [ih.2]
  | @skip i w _ hi ih =>
    have := (hq.1 (i + 1) (mem_Ioc.2 ⟨by omega, hi⟩)).1
    have := R_succ (r := q) (Nat.zero_le i)
    exact ⟨hi, by linarith [ih.2]⟩
  | @back i w _ ih =>
    have := (hq.1 (i + 1) (mem_Ioc.2 ⟨by omega, ih.1⟩)).2
    have := R_succ (r := q) (Nat.zero_le i)
    refine ⟨by omega, ?_⟩
    push_cast at *
    linarith [ih.2]

theorem exists_least_cover {u : ℕ → ℕ} {d : ℕ → ℕ → ℤ} (h : ∃ q : ℕ → F, IsCover m u d q) :
    ∃ q : ℕ → ℕ, IsCover m u d (fun i => (q i : F)) ∧
      IsGreatest {w | Chain m u d m w} (∑ i ∈ Ioc 0 m, q i : ℕ) ∧
      ∀ y : ℕ → F, IsCover m u d y → ((∑ i ∈ Ioc 0 m, q i : ℕ) : F) ≤ R y 0 m := by
  obtain ⟨y, hy⟩ := h
  have reach : ∀ i, i ≤ m → ∃ w, Chain m u d i w := fun i => by
    induction i with
    | zero => exact fun _ => ⟨0, .start⟩
    | succ i ih => exact fun hi => (ih (by omega)).imp fun w hw => hw.skip hi
  have ex : ∀ i, ∃ p, i ≤ m → IsGreatest {w | Chain m u d i w} p := fun i => by
    by_cases hi : i ≤ m
    · have bd : ∀ w, Chain m u d i w → w ≤ ∑ l ∈ Ioc 0 i, (u l : ℤ) := fun w hw => by
        have : (w : F) ≤ ((∑ l ∈ Ioc 0 i, (u l : ℤ) : ℤ) : F) := by
          push_cast
          exact (Chain.le hy hw).2.trans (sum_le_sum fun l hl => (hy.1 l (Ioc_subset_Ioc_right hi hl)).2)
        exact_mod_cast this
      obtain ⟨p, hp, hp'⟩ := Int.exists_greatest_of_bdd ⟨_, bd⟩ (reach i hi)
      exact ⟨p, fun _ => ⟨hp, fun w hw => hp' w hw⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using ex
  have p0 : p 0 = 0 := le_antisymm
    (by have := ((hp 0 (Nat.zero_le m)).1.le hy).2; rw [R_self] at this; exact_mod_cast this)
    ((hp 0 (Nat.zero_le m)).2 .start)
  have up : ∀ i, i < m → p i ≤ p (i + 1) := fun i hi => (hp (i + 1) hi).2 ((hp i hi.le).1.skip hi)
  have down : ∀ i, i < m → p (i + 1) - u (i + 1) ≤ p i := fun i hi => (hp i hi.le).2 (hp (i + 1) hi).1.back
  have eq : ∀ i ∈ Ioc 0 m, (((p i - p (i - 1)).toNat : ℕ) : ℤ) = p i - p (i - 1) := fun i hi => by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by have := mem_Ioc.1 hi; omega⟩
    exact Int.toNat_of_nonneg (sub_nonneg.2 (up l (mem_Ioc.1 hi).2))
  have tel : ∀ i j, i ≤ j → j ≤ m →
      R (fun l => (((p l - p (l - 1)).toNat : ℕ) : F)) i j = p j - p i := fun i j hij hj => by
    rw [← telescope (fun l => (p l : F)) hij]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ioc] at hl
    have := congrArg (Int.cast : ℤ → F) (eq l (mem_Ioc.2 ⟨by omega, by omega⟩))
    push_cast at this
    simpa using this
  have tot : ((∑ i ∈ Ioc 0 m, (p i - p (i - 1)).toNat : ℕ) : ℤ) = p m := by
    have := tel 0 m (Nat.zero_le m) le_rfl
    rw [p0, R] at this
    have h2 : (((∑ i ∈ Ioc 0 m, (p i - p (i - 1)).toNat : ℕ) : ℤ) : F) = p m := by
      push_cast; simpa using this
    exact_mod_cast h2
  refine ⟨fun i => (p i - p (i - 1)).toNat, ⟨fun i hi => ⟨Nat.cast_nonneg _, ?_⟩, fun i j hij hj => ?_⟩,
    tot ▸ hp m le_rfl, fun y hy => ?_⟩
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by have := mem_Ioc.1 hi; omega⟩
    have := down l (mem_Ioc.1 hi).2
    have e := eq _ hi
    simp only [Nat.add_sub_cancel] at e ⊢
    exact_mod_cast (by omega : (p (l + 1) - p l).toNat ≤ u (l + 1))
  · rw [tel i j hij.le hj]
    have := (hp j hj).2 ((hp i (hij.le.trans hj)).1.window hij hj)
    have : d i j ≤ p j - p i := by linarith
    exact_mod_cast this
  · have := ((hp m le_rfl).1.le hy).2
    rw [← tot] at this
    exact_mod_cast this

/-- `W` is a family of pairwise disjoint windows between the cuts `0` and `i`. -/
def DisjointWindows (i : ℕ) (W : Finset (ℕ × ℕ)) : Prop :=
  (∀ w ∈ W, w.1 < w.2 ∧ w.2 ≤ i) ∧ (W : Set (ℕ × ℕ)).PairwiseDisjoint fun w => Ioc w.1 w.2

theorem DisjointWindows.sum_le {u : ℕ → ℕ} {d : ℕ → ℕ → ℤ} {q : ℕ → F} (hq : IsCover m u d q)
    {W : Finset (ℕ × ℕ)} (hW : DisjointWindows m W) : ((∑ w ∈ W, d w.1 w.2 : ℤ) : F) ≤ R q 0 m := by
  push_cast
  refine (sum_le_sum fun w hw => hq.2 w.1 w.2 (hW.1 w hw).1 (hW.1 w hw).2).trans ?_
  simp only [R]
  rw [← sum_biUnion hW.2]
  exact sum_le_sum_of_subset_of_nonneg
    (biUnion_subset.2 fun w hw => Ioc_subset_Ioc (Nat.zero_le _) (hW.1 w hw).2) fun i hi _ => (hq.1 i hi).1

theorem Chain.exists_disjointWindows {u : ℕ → ℕ} {d : ℕ → ℕ → ℤ} (hd : ∀ i j, i < j → j ≤ m → d i j ≤ u j)
    {i : ℕ} {w : ℤ} (h : Chain m u d i w) :
    i ≤ m ∧ ∃ W, DisjointWindows i W ∧ w ≤ ∑ v ∈ W, d v.1 v.2 := by
  induction h with
  | start => exact ⟨Nat.zero_le _, ∅, by simp [DisjointWindows], by simp⟩
  | @window i j w _ hij hj ih =>
    obtain ⟨-, W, ⟨h1, h2⟩, hw⟩ := ih
    have hn : (i, j) ∉ W := fun h => by have := (h1 _ h).2; dsimp only at this; omega
    refine ⟨hj, insert (i, j) W, ⟨fun v hv => ?_, ?_⟩, ?_⟩
    · rcases mem_insert.1 hv with rfl | hv
      · exact ⟨hij, le_rfl⟩
      · exact ⟨(h1 v hv).1, (h1 v hv).2.trans hij.le⟩
    · rw [coe_insert]
      refine h2.insert fun v hv _ => disjoint_left.2 fun l hl hl' => ?_
      have := (h1 v hv).2
      simp only [mem_Ioc] at hl hl'
      omega
    · rw [sum_insert hn]; linarith
  | @skip i w _ hi ih =>
    obtain ⟨-, W, ⟨h1, h2⟩, hw⟩ := ih
    exact ⟨hi, W, ⟨fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.trans (Nat.le_succ i)⟩, h2⟩, hw⟩
  | @back i w _ ih =>
    obtain ⟨hi, W, ⟨h1, h2⟩, hw⟩ := ih
    refine ⟨by omega, ?_⟩
    by_cases hv : ∃ v ∈ W, v.2 = i + 1
    · obtain ⟨v, hv, e⟩ := hv
      refine ⟨W.erase v, ⟨fun v' hv' => ⟨(h1 v' (mem_of_mem_erase hv')).1, ?_⟩,
        h2.subset (by simp)⟩, ?_⟩
      · by_contra hlt
        have a := h1 v' (mem_of_mem_erase hv')
        have b := h1 v hv
        exact disjoint_left.1 (h2 (mem_of_mem_erase hv') hv (ne_of_mem_erase hv'))
          (mem_Ioc.2 ⟨by omega, by omega⟩ : i + 1 ∈ Ioc v'.1 v'.2) (mem_Ioc.2 ⟨by omega, by omega⟩)
      · have := hd v.1 v.2 (h1 v hv).1 (by omega)
        rw [← add_sum_erase _ _ hv] at hw
        rw [e] at this hw
        linarith
    · push Not at hv
      exact ⟨W, ⟨fun v h => ⟨(h1 v h).1, by have := (h1 v h).2; have := hv v h; omega⟩, h2⟩, by
        have : (0 : ℤ) ≤ u (i + 1) := Nat.cast_nonneg _
        linarith⟩

variable [FloorRing F] {L U r : ℕ → F}

/-- The number of branches of cap `c` that the surplus of the window from cut `i` to cut `j` needs. -/
def windowDemand (L U r : ℕ → F) (c : F) (i j : ℕ) : ℤ := ⌈(R r i j + L i - U j) / c⌉

theorem exists_least_counts {k : ℕ} {c : F} (hc : 0 < c) {I : Finset ℕ} (hI : I ⊆ Ioc 0 m)
    (hfeas : ∃ s h : ℕ → F, IsHistory m L U r (fun _ => k * c) s h) :
    ∃ Q : ℕ, IsLeast {N | ∃ n, CountsFit m k L U r (fun _ => 0) (fun _ => c) n ∧ ∑ i ∈ I, n i = N} Q ∧
      IsGreatest {w | Chain m (fun i => if i ∈ I then k else 0)
        (fun i j => windowDemand L U r c i j - k * #(Ioc i j \ I)) m w} Q ∧
      ∀ y : ℕ → F, (∀ i ∈ Ioc 0 m, 0 ≤ y i ∧ y i ≤ k) →
        (∀ i j, i < j → j ≤ m → (windowDemand L U r c i j : F) ≤ R y i j) → (Q : F) ≤ ∑ i ∈ I, y i := by
  obtain ⟨s, h, H⟩ := hfeas
  have W := windowCondition_of_history H
  have fits : ∀ n : ℕ → ℕ, CountsFit m k L U r (fun _ => 0) (fun _ => c) n ↔ (∀ i ∈ Ioc 0 m, n i ≤ k) ∧
      ∀ i j, i < j → j ≤ m → (windowDemand L U r c i j : F) ≤ R (fun l => (n l : F)) i j := fun n => by
    refine and_congr_right fun _ => ?_
    have e : ∀ i j, (windowDemand L U r c i j : F) ≤ R (fun l => (n l : F)) i j ↔
        R r i j ≤ U j - L i + R (fun l => (n l : F) * c) i j := fun i j => by
      have : R (fun l => (n l : F) * c) i j = R (fun l => (n l : F)) i j * c := (sum_mul _ _ _).symm
      rw [this, show R (fun l => (n l : F)) i j = ((∑ l ∈ Ioc i j, (n l : ℤ) : ℤ) : F) by simp [R],
        Int.cast_le, windowDemand, Int.ceil_le, div_le_iff₀ hc]
      constructor <;> intro h <;> linarith
    simp only [WindowCondition, mul_zero, sub_zero, e]
    exact ⟨fun h i j hij hj => (h.2 i j hij hj).2, fun h => ⟨W.1, fun i j hij hj =>
      ⟨(W.2 i j hij hj).1, h i j hij hj⟩⟩⟩
  have split : ∀ (y : ℕ → F) (i j : ℕ),
      R y i j = R (fun l => if l ∈ I then y l else 0) i j + ∑ l ∈ Ioc i j \ I, y l := fun y i j => by
    rw [R, R, sum_ite_mem, ← sum_union (disjoint_sdiff.mono_left inter_subset_right), union_comm,
      sdiff_union_inter]
  have mask : ∀ y : ℕ → F, (∀ i ∈ Ioc 0 m, 0 ≤ y i ∧ y i ≤ k) →
      (∀ i j, i < j → j ≤ m → (windowDemand L U r c i j : F) ≤ R y i j) →
      IsCover m (fun i => if i ∈ I then k else 0) (fun i j => windowDemand L U r c i j - k * #(Ioc i j \ I))
        (fun i => if i ∈ I then y i else 0) := fun y h1 h2 => by
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · dsimp only; split_ifs
      · exact h1 i hi
      · simp
    · have := h2 i j hij hj
      have e := split y i j
      have b : ∑ l ∈ Ioc i j \ I, y l ≤ #(Ioc i j \ I) • (k : F) := sum_le_card_nsmul _ _ _ fun l hl => by
        rw [mem_sdiff, mem_Ioc] at hl
        exact (h1 l (mem_Ioc.2 ⟨by omega, by omega⟩)).2
      rw [nsmul_eq_mul] at b
      push_cast
      linarith
  have total : ∀ y : ℕ → F, R (fun i => if i ∈ I then y i else 0) 0 m = ∑ i ∈ I, y i := fun y => by
    rw [R, sum_ite_mem, inter_eq_right.2 hI]
  have hk := (fits fun _ => k).1 ⟨fun _ _ => le_rfl, by simpa using W⟩
  have full := mask (fun _ => k) (fun i _ => ⟨Nat.cast_nonneg _, le_rfl⟩) hk.2
  obtain ⟨q, hq, hgr, hle⟩ := exists_least_cover ⟨_, full⟩
  have off : ∀ i ∈ Ioc 0 m, i ∉ I → q i = 0 := fun i hi h => by simpa [h] using (hq.1 i hi).2
  have hs : ∑ i ∈ Ioc 0 m, q i = ∑ i ∈ I, q i := (sum_subset hI fun i hi h => off i hi h).symm
  have hle' := fun y h1 h2 => total y ▸ hle _ (mask y h1 h2)
  refine ⟨_, ⟨⟨fun i => if i ∈ I then q i else k, (fits _).2 ⟨fun i hi => ?_, fun i j hij hj => ?_⟩, ?_⟩, ?_⟩,
    hgr, hle'⟩
  · split_ifs with h
    · simpa [h] using (hq.1 i hi).2
    · exact le_rfl
  · have := hq.2 i j hij hj
    rw [split]
    have e1 : R (fun l => if l ∈ I then (((if l ∈ I then q l else k : ℕ)) : F) else 0) i j =
        R (fun l => (q l : F)) i j := sum_congr rfl fun l hl => by
      rw [mem_Ioc] at hl
      dsimp only
      split_ifs with h
      · rfl
      · rw [off l (mem_Ioc.2 ⟨by omega, by omega⟩) h, Nat.cast_zero]
    have e2 : ∑ l ∈ Ioc i j \ I, (((if l ∈ I then q l else k : ℕ)) : F) = #(Ioc i j \ I) * k := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun l hl => by rw [if_neg (mem_sdiff.1 hl).2]
    rw [e1, e2]
    push_cast at this
    linarith
  · rw [hs]; exact sum_congr rfl fun i hi => if_pos hi
  · rintro N ⟨n, hn, rfl⟩
    have := (fits n).1 hn
    exact_mod_cast hle' (fun i => n i) (fun i hi => ⟨Nat.cast_nonneg _, by exact_mod_cast this.1 i hi⟩) this.2

theorem exists_least_counts_disjoint {k : ℕ} {c : F} (hc : 0 < c)
    (hfeas : ∃ s h : ℕ → F, IsHistory m L U r (fun _ => k * c) s h)
    (hk : ∀ i j, i < j → j ≤ m → windowDemand L U r c i j ≤ k) :
    ∃ Q : ℕ, IsLeast {N | ∃ n, CountsFit m k L U r (fun _ => 0) (fun _ => c) n ∧ ∑ i ∈ Ioc 0 m, n i = N} Q ∧
      IsGreatest {w | ∃ W, DisjointWindows m W ∧ ∑ v ∈ W, windowDemand L U r c v.1 v.2 = w} (Q : ℤ) := by
  obtain ⟨Q, hQ, hch, -⟩ := exists_least_counts hc Subset.rfl hfeas
  have e : ∀ i j, j ≤ m → windowDemand L U r c i j - k * #(Ioc i j \ Ioc 0 m) = windowDemand L U r c i j :=
    fun i j hj => by simp [sdiff_eq_empty_iff_subset.2 (Ioc_subset_Ioc (Nat.zero_le i) hj)]
  have hd : ∀ i j, i < j → j ≤ m → windowDemand L U r c i j - k * #(Ioc i j \ Ioc 0 m) ≤
      ((if j ∈ Ioc 0 m then k else 0 : ℕ) : ℤ) := fun i j hij hj => by
    rw [e i j hj, if_pos (mem_Ioc.2 ⟨by omega, hj⟩)]
    exact hk i j hij hj
  have eW : ∀ W, DisjointWindows m W → ∑ v ∈ W, (windowDemand L U r c v.1 v.2 - k * #(Ioc v.1 v.2 \ Ioc 0 m)) =
      ∑ v ∈ W, windowDemand L U r c v.1 v.2 := fun W hW => sum_congr rfl fun v hv => e _ _ (hW.1 v hv).2
  have full : IsCover m (fun i => if i ∈ Ioc 0 m then k else 0)
      (fun i j => windowDemand L U r c i j - k * #(Ioc i j \ Ioc 0 m))
      (fun i => ((if i ∈ Ioc 0 m then k else 0 : ℕ) : F)) :=
    ⟨fun i _ => ⟨Nat.cast_nonneg _, le_rfl⟩, fun i j hij hj => (Int.cast_le.2 (hd i j hij hj)).trans <| by
      simpa [R] using single_le_sum (f := fun i => ((if i ∈ Ioc 0 m then k else 0 : ℕ) : F))
        (fun i _ => Nat.cast_nonneg _) (mem_Ioc.2 ⟨hij, le_rfl⟩ : j ∈ Ioc i j)⟩
  obtain ⟨q, hq, hq', -⟩ := exists_least_cover ⟨_, full⟩
  have up : ∀ W, DisjointWindows m W → ∑ v ∈ W, windowDemand L U r c v.1 v.2 ≤ Q := fun W hW => by
    have := hW.sum_le hq
    rw [eW W hW] at this
    rw [hch.unique hq']
    exact_mod_cast (by simpa [R] using this : ((∑ v ∈ W, windowDemand L U r c v.1 v.2 : ℤ) : F) ≤
      ((∑ i ∈ Ioc 0 m, q i : ℕ) : F))
  obtain ⟨-, W, hW, hle⟩ := Chain.exists_disjointWindows hd hch.1
  rw [eW W hW] at hle
  exact ⟨Q, hQ, ⟨W, hW, le_antisymm (up W hW) hle⟩, fun _ ⟨W, hW, e⟩ => e ▸ up W hW⟩

end General

theorem disjoint_windows_insufficient :
    let L : ℕ → ℚ := fun i => if i = 0 then 23 else if i = 1 then 21 else 0
    let U : ℕ → ℚ := fun i => if i = 2 then 2 else if i = 3 then 0 else 23
    IsLeast {N | ∃ n, CountsFit 3 2 L U (fun _ => 0) (fun _ => 0) (fun _ => 10) n ∧ ∑ i ∈ Ioc 0 3, n i = N} 4 ∧
      ∀ W, DisjointWindows 3 W → ∑ w ∈ W, windowDemand L U (fun _ => 0) 10 w.1 w.2 ≤ 3 := by
  intro L U
  have table : ∀ w ∈ ({(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)} : Finset (ℕ × ℕ)),
      windowDemand L U (fun _ => 0) 10 w.1 w.2 ≤ if w = (1, 2) then 2 else if w.2 - w.1 = 1 then 0 else 3 := by
    simp only [forall_mem_insert, mem_singleton, forall_eq, windowDemand, Int.ceil_le]
    norm_num [R, L, U]
  refine ⟨⟨⟨fun i => if i = 2 then 2 else 1, ⟨fun i _ => ?_, fun i _ => ?_, fun i j hij hj => ?_⟩, rfl⟩, ?_⟩,
    fun W ⟨hW, hd⟩ => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [L, U]; split_ifs <;> first | omega | norm_num
  · interval_cases j <;> interval_cases i <;> norm_num [R, sum_Ioc_succ_top, L, U]
  · rintro N ⟨n, h, rfl⟩
    have h1 := (h.2.2 0 2 (by norm_num) (by norm_num)).2
    have h2 := (h.2.2 1 3 (by norm_num) le_rfl).2
    norm_num [R, sum_Ioc_succ_top, L, U] at h1 h2
    norm_num [sum_Ioc_succ_top]
    have h1 : 21 ≤ n 1 * 10 + n 2 * 10 := by exact_mod_cast (by linarith : (21 : ℚ) ≤ n 1 * 10 + n 2 * 10)
    have h2 : 21 ≤ n 2 * 10 + n 3 * 10 := by exact_mod_cast (by linarith : (21 : ℚ) ≤ n 2 * 10 + n 3 * 10)
    have := h.1 2 (by simp)
    omega
  · have hs : W ⊆ {(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)} := fun ⟨i, j⟩ hw => by
      obtain ⟨h1, h2⟩ := hW _ hw
      dsimp only at h1 h2
      interval_cases j <;> interval_cases i <;> simp
    refine (sum_le_sum fun w hw => table w (hs hw)).trans ?_
    have key : ∀ W ∈ ({(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)} : Finset (ℕ × ℕ)).powerset,
        (∀ v ∈ W, ∀ w ∈ W, v ≠ w → Disjoint (Ioc v.1 v.2) (Ioc w.1 w.2)) →
        ∑ w ∈ W, (if w = (1, 2) then 2 else if w.2 - w.1 = 1 then 0 else 3 : ℤ) ≤ 3 := by decide
    exact key W (mem_powerset.2 hs) fun v hv w hw => hd hv hw

end Cascade.Balance.RecordedDifferences
