import Research.B060.Withdrawal

/-!
# B060, item 2: the bound `M n k` is attained, for every `n` and `k`

Each layer has values `a = inl false`, `b = inl true`; internal layers have `k - 2` extra
values `inr e`. `lo = a`, `ro = b`. All transitions are possible; `x → y` has blocker `∅`
iff `x = b` or `y = a`, and otherwise the single report `⟨i, x, y⟩` (reports = transitions).
-/

namespace Research.B060.Sharp

open Finset Research.B060

variable {n k : ℕ}

/-- Number of extra values at layer `l`: `0` at the two valve layers, `k - 2` inside. -/
def e (n k : ℕ) (l : Fin (n+1)) : ℕ := if (l : ℕ) = 0 ∨ (l : ℕ) = n then 0 else k - 2

abbrev Val (n k : ℕ) (l : Fin (n+1)) := Bool ⊕ Fin (e n k l)

def va (l : Fin (n+1)) : Val n k l := Sum.inl false
def vb (l : Fin (n+1)) : Val n k l := Sum.inl true

lemma va_ne_vb (l : Fin (n+1)) : (va l : Val n k l) ≠ vb l := by simp [va, vb]

/-- Reports are the transitions themselves. -/
abbrev Rep (n k : ℕ) := Σ i : Fin n, Val n k i.castSucc × Val n k i.succ

/-- The sharp structure. -/
abbrev sharp (n k : ℕ) : Layered n (Rep n k) where
  V := Val n k
  poss := fun _ _ _ => True
  B := fun i x y => if x = vb _ ∨ y = va _ then ∅ else {⟨i, (x, y)⟩}
  lo := va 0
  ro := vb (Fin.last n)

lemma B_eq {i : Fin n} {x : Val n k i.castSucc} {y : Val n k i.succ} :
    (sharp n k).B i x y = if x = vb _ ∨ y = va _ then ∅ else {⟨i, (x, y)⟩} := rfl

lemma B_sub_empty {i : Fin n} {x : Val n k i.castSucc} {y : Val n k i.succ} :
    (sharp n k).B i x y ⊆ ∅ ↔ x = vb _ ∨ y = va _ := by
  simp only [sharp, subset_empty]
  split_ifs with h
  · simp [h]
  · simp [h]

def Pa : (sharp n k).Path := fun l => va l
def Pb : (sharp n k).Path := fun l => vb l

lemma avl_Pa : (sharp n k).Avl ∅ Pa := fun _ => ⟨trivial, B_sub_empty.2 (Or.inr rfl)⟩
lemma avl_Pb : (sharp n k).Avl ∅ Pb := fun _ => ⟨trivial, B_sub_empty.2 (Or.inl rfl)⟩

theorem H1 : (sharp n k).H1 := ⟨Pa, avl_Pa, rfl⟩
theorem H2 : (sharp n k).H2 := ⟨Pb, avl_Pb, rfl⟩

theorem H3 : ¬ (sharp n k).Avail ∅ := by
  rintro ⟨Q, hQ, h0, hn⟩
  have hall : ∀ l, Q l = va l := by
    intro l
    induction l using Fin.induction with
    | zero => exact h0
    | succ m ih =>
      have := (hQ m).2
      rw [B_sub_empty, ih] at this
      rcases this with h | h
      · exact absurd h (va_ne_vb _)
      · exact h
  have := hall (Fin.last n)
  rw [hn] at this
  exact va_ne_vb _ this.symm

theorem internalCard (hk : 2 ≤ k) : (sharp n k).InternalCardLe k := by
  intro l h0 hn
  have h0' : (l : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
  have hn' : (l : ℕ) ≠ n := fun h => hn (Fin.ext h)
  show Fintype.card (Val n k l) ≤ k
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have : e n k l = k - 2 := by unfold e; rw [if_neg (by omega)]
  omega

/-- Every transition available under `∅` lies on a whole (a path available under `∅`). -/
theorem local_extends (i : Fin n) (x : Val n k i.castSucc) (y : Val n k i.succ)
    (h : (sharp n k).poss i x y ∧ (sharp n k).B i x y ⊆ ∅) :
    ∃ p : (sharp n k).Path, (sharp n k).Avl ∅ p ∧ p i.castSucc = x ∧ p i.succ = y := by
  have hxy := B_sub_empty.1 h.2
  let base : (sharp n k).Path := fun l => if l < i.castSucc then vb l else va l
  have hcs : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  let p : (sharp n k).Path := Function.update (Function.update base i.castSucc x) i.succ y
  have p1 : p i.castSucc = x := by
    simp only [p]; rw [Function.update_of_ne hcs, Function.update_self]
  have p2 : p i.succ = y := by simp only [p]; rw [Function.update_self]
  refine ⟨p, fun m => ⟨trivial, ?_⟩, p1, p2⟩
  rw [B_sub_empty]
  by_cases hm : m = i
  · subst hm; rw [p1, p2]; exact hxy
  · have hm' : (m : ℕ) ≠ i := fun h => hm (Fin.ext h)
    by_cases hlt : m.castSucc < i.castSucc
    · left
      have hlt' : (m : ℕ) < i := hlt
      have e1 : m.castSucc ≠ i.succ := by
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      have e2 : m.castSucc ≠ i.castSucc := by
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      simp only [p]
      rw [Function.update_of_ne e1, Function.update_of_ne e2]
      simp [base, hlt]
    · right
      have hlt' : (i : ℕ) < m := by
        have : ¬ (m : ℕ) < i := hlt
        omega
      have e1 : m.succ ≠ i.succ := by
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      have e2 : m.succ ≠ i.castSucc := by
        intro h; rw [Fin.ext_iff] at h; simp at h; omega
      have e3 : ¬ m.succ < i.castSucc := by
        rw [Fin.lt_def]; simp; omega
      simp only [p]
      rw [Function.update_of_ne e1, Function.update_of_ne e2]
      simp [base, e3]

/-! ## Crossings of the sharp structure -/

lemma val_cases {i j : Fin (n+1)} (hij : i < j) {R : (sharp n k).Path}
    (hR : R ∈ Fintype.piFinset ((sharp n k).T Pa Pb i j)) (l : Fin (n+1)) :
    (l ≤ i ∧ R l = va l) ∨ (j ≤ l ∧ R l = vb l) ∨
      (i < l ∧ l < j ∧ R l ≠ va l ∧ R l ≠ vb l) := by
  have hl := Fintype.mem_piFinset.1 hR l
  unfold Layered.T at hl
  by_cases h1 : l ≤ i
  · rw [if_pos h1, mem_singleton] at hl
    exact Or.inl ⟨h1, hl⟩
  · by_cases h2 : j ≤ l
    · rw [if_neg h1, if_pos h2, mem_singleton] at hl
      exact Or.inr (Or.inl ⟨h2, hl⟩)
    · rw [if_neg h1, if_neg h2, mem_filter] at hl
      exact Or.inr (Or.inr ⟨not_le.1 h1, not_le.1 h2, hl.2.1, hl.2.2⟩)

lemma shape {i j : Fin (n+1)} (hij : i < j) {R : (sharp n k).Path}
    (hR : R ∈ Fintype.piFinset ((sharp n k).T Pa Pb i j)) :
    (∀ l, R l = va l ↔ l ≤ i) ∧ (∀ l, R l = vb l ↔ j ≤ l) := by
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rcases val_cases hij hR l with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h'', -⟩
    · exact ⟨fun _ => h, fun _ => h'⟩
    · refine ⟨fun e => absurd (e.symm.trans h') (va_ne_vb l), fun e => ?_⟩
      exact absurd (lt_of_lt_of_le hij h) (not_lt.2 e)
    · exact ⟨fun e => absurd e h'', fun e => absurd h (not_lt.2 e)⟩
  · rcases val_cases hij hR l with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', -, h''⟩
    · refine ⟨fun e => absurd (h'.symm.trans e) (va_ne_vb l), fun e => ?_⟩
      exact absurd (lt_of_lt_of_le hij e) (not_lt.2 h)
    · exact ⟨fun _ => h, fun _ => h'⟩
    · exact ⟨fun e => absurd e h'', fun e => absurd h' (not_lt.2 e)⟩

lemma crossShape {R : (sharp n k).Path} (hR : R ∈ (sharp n k).cross Pa Pb) :
    ∃ i j : Fin (n+1), i < j ∧ (∀ l, R l = va l ↔ l ≤ i) ∧ (∀ l, R l = vb l ↔ j ≤ l) := by
  obtain ⟨⟨i, j⟩, hij, hR⟩ := mem_biUnion.1 hR
  have hij : i < j := (mem_filter.1 hij).2
  exact ⟨i, j, hij, shape hij hR⟩

lemma mem_blk {R : (sharp n k).Path} {t : Rep n k} :
    t ∈ (sharp n k).blk R ↔ ∃ m : Fin n, (R m.castSucc ≠ vb _ ∧ R m.succ ≠ va _) ∧
      t = ⟨m, (R m.castSucc, R m.succ)⟩ := by
  simp only [Layered.blk, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    try rw [B_eq] at hm
    split_ifs at hm with h
    · simp at hm
    · rw [mem_singleton] at hm; push_neg at h; exact ⟨h, hm⟩
  · rintro ⟨m, h, rfl⟩
    refine ⟨m, ?_⟩
    try rw [B_eq]
    rw [if_neg (by tauto)]; exact mem_singleton_self _

lemma agree {R R' : (sharp n k).Path} (h : (sharp n k).blk R' ⊆ (sharp n k).blk R) (m : Fin n)
    (hm : R' m.castSucc ≠ vb _ ∧ R' m.succ ≠ va _) :
    (R m.castSucc ≠ vb _ ∧ R m.succ ≠ va _) ∧ R' m.castSucc = R m.castSucc ∧
      R' m.succ = R m.succ := by
  obtain ⟨m₂, hm₂, he⟩ := mem_blk.1 (h (mem_blk.2 ⟨m, hm, rfl⟩))
  rw [Sigma.mk.inj_iff] at he
  obtain ⟨rfl, he⟩ := he
  rw [heq_iff_eq, Prod.mk.injEq] at he
  exact ⟨hm₂, he⟩

/-- Distinct crossings have incomparable blocker sets: inclusion forces equality. -/
theorem eq_of_blk_subset {R R' : (sharp n k).Path} (hR : R ∈ (sharp n k).cross Pa Pb)
    (hR' : R' ∈ (sharp n k).cross Pa Pb) (h : (sharp n k).blk R' ⊆ (sharp n k).blk R) :
    R' = R := by
  obtain ⟨i, j, hij, ha, hb⟩ := crossShape hR
  obtain ⟨i', j', hij', ha', hb'⟩ := crossShape hR'
  have act : ∀ (Q : (sharp n k).Path) (i j : Fin (n+1)), (∀ l, Q l = va l ↔ l ≤ i) →
      (∀ l, Q l = vb l ↔ j ≤ l) → ∀ m : Fin n,
      ((Q m.castSucc ≠ vb _ ∧ Q m.succ ≠ va _) ↔ ((m : ℕ) < j ∧ (i : ℕ) ≤ m)) := by
    intro Q i j hQa hQb m
    simp only [ne_eq, hQa, hQb, not_le, Fin.lt_def, Fin.coe_castSucc, Fin.val_succ]
    omega
  have hij'v : (i' : ℕ) < j' := hij'
  have hj'n : (j' : ℕ) ≤ n := Nat.lt_succ_iff.1 j'.isLt
  -- the first step of R'
  obtain ⟨m1, hm1⟩ : ∃ m1 : Fin n, (m1 : ℕ) = i' := ⟨⟨i', by omega⟩, rfl⟩
  have c1 : m1.castSucc = i' := Fin.ext (by simp [hm1])
  obtain ⟨hA1, hv1, -⟩ := agree h m1 ((act R' i' j' ha' hb' m1).2 ⟨by omega, by omega⟩)
  have hR'1 : R' m1.castSucc = va _ := (ha' m1.castSucc).2 (le_of_eq c1)
  have h1 : m1.castSucc ≤ i := (ha m1.castSucc).1 (hv1.symm.trans hR'1)
  have h1' := ((act R i j ha hb m1).1 hA1).2
  have hii : i = i' := by
    rw [c1] at h1
    apply Fin.ext
    have hv : (i' : ℕ) ≤ i := h1
    omega
  subst hii
  -- the last step of R'
  obtain ⟨m2, hm2⟩ : ∃ m2 : Fin n, (m2 : ℕ) = j' - 1 := ⟨⟨(j' : ℕ) - 1, by omega⟩, rfl⟩
  have m2s : m2.succ = j' := Fin.ext (by simp [hm2]; omega)
  obtain ⟨hA2, -, hv2⟩ :=
    agree h m2 ((act R' i j' ha' hb' m2).2 ⟨by omega, by omega⟩)
  have hR'2 : R' m2.succ = vb _ := (hb' m2.succ).2 (le_of_eq m2s.symm)
  have h2 : j ≤ m2.succ := (hb m2.succ).1 (hv2.symm.trans hR'2)
  have h2' := ((act R i j ha hb m2).1 hA2).1
  have hjj : j = j' := by
    apply Fin.ext
    rw [m2s] at h2
    have : (j : ℕ) ≤ j' := h2
    omega
  subst hjj
  -- agreement everywhere
  funext l
  by_cases hl1 : l ≤ i
  · rw [(ha' l).2 hl1, (ha l).2 hl1]
  · by_cases hl2 : j ≤ l
    · rw [(hb' l).2 hl2, (hb l).2 hl2]
    · have hl1' : (i : ℕ) < l := by rw [not_le, Fin.lt_def] at hl1; exact hl1
      have hl2' : (l : ℕ) < j := by rw [not_le, Fin.lt_def] at hl2; exact hl2
      obtain ⟨m, hm⟩ : ∃ m : Fin n, (m : ℕ) = l := ⟨⟨l, by omega⟩, rfl⟩
      have c : m.castSucc = l := Fin.ext (by simp [hm])
      obtain ⟨-, hv, -⟩ :=
        agree h m ((act R' i j ha' hb' m).2 ⟨by omega, by omega⟩)
      rw [c] at hv
      exact hv

/-! ## The minimal withdrawals and their number -/

theorem minimal_iff {W : Finset (Rep n k)} :
    Minimal (sharp n k).Avail W ↔ ∃ R ∈ (sharp n k).cross Pa Pb, W = (sharp n k).blk R := by
  constructor
  · intro hW
    exact (sharp n k).minimal_eq_blk H3 avl_Pa rfl avl_Pb rfl hW
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨i, j, hij, ha, hb⟩ := crossShape hR
    have hR0 : R 0 = (sharp n k).lo := (ha 0).2 (Fin.zero_le _)
    have hRn : R (Fin.last n) = (sharp n k).ro := (hb _).2 (Fin.le_last _)
    refine ⟨⟨R, (sharp n k).avl_iff.2 ⟨fun _ => trivial, subset_rfl⟩, hR0, hRn⟩, ?_⟩
    intro W' hW' hsub
    obtain ⟨R', hR', hav, -, -⟩ := (sharp n k).exists_cross H3 avl_Pa rfl avl_Pb rfl hW'
    rw [(sharp n k).avl_iff] at hav
    have := eq_of_blk_subset hR hR' (hav.2.trans hsub)
    rw [← this]; exact hav.2

/-- Distinct crossings give incomparable minimal withdrawals. -/
theorem blk_incomparable {R R' : (sharp n k).Path} (hR : R ∈ (sharp n k).cross Pa Pb)
    (hR' : R' ∈ (sharp n k).cross Pa Pb) (hne : R ≠ R') :
    ¬ (sharp n k).blk R ⊆ (sharp n k).blk R' :=
  fun h => hne (eq_of_blk_subset hR' hR h)

lemma card_T (i j l : Fin (n+1)) :
    ((sharp n k).T Pa Pb i j l).card = if l ∈ Ioo i j then k - 2 else 1 := by
  unfold Layered.T
  by_cases ha : l ≤ i
  · have : l ∉ Ioo i j := fun h => absurd (mem_Ioo.1 h).1 (not_lt.2 ha)
    simp [ha, this]
  · by_cases hb : j ≤ l
    · have : l ∉ Ioo i j := fun h => absurd (mem_Ioo.1 h).2 (not_lt.2 hb)
      simp [ha, hb, this]
    · have hc1 : i < l := not_le.1 ha
      have hc2 : l < j := not_le.1 hb
      have hc : l ∈ Ioo i j := mem_Ioo.2 ⟨hc1, hc2⟩
      rw [if_neg ha, if_neg hb, if_pos hc,
        Layered.card_filter_ne_ne (a := Pa l) (b := Pb l) (va_ne_vb l)]
      have h0 : (l : ℕ) ≠ 0 := by
        intro h; rw [Fin.lt_def] at hc1; omega
      have hn : (l : ℕ) ≠ n := by
        intro h; rw [Fin.lt_def] at hc2; have := j.isLt; omega
      show Fintype.card (Val n k l) - 2 = k - 2
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
      have : e n k l = k - 2 := by unfold e; rw [if_neg (by omega)]
      omega

theorem card_cross : ((sharp n k).cross Pa Pb).card = M n k := by
  unfold Layered.cross
  rw [card_biUnion, ← pairSum_eq_M]
  · refine sum_congr rfl fun ij _ => ?_
    rw [Fintype.card_piFinset, prod_congr rfl fun l _ => card_T ij.1 ij.2 l,
      prod_ite_mem, univ_inter, prod_const, Fin.card_Ioo]
  · intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro R h1 h2
    have hx' : x.1 < x.2 := (mem_filter.1 hx).2
    have hy' : y.1 < y.2 := (mem_filter.1 hy).2
    obtain ⟨a1, b1⟩ := shape hx' h1
    obtain ⟨a2, b2⟩ := shape hy' h2
    apply hxy
    have e1 : x.1 = y.1 := le_antisymm ((a2 x.1).1 ((a1 x.1).2 le_rfl))
      ((a1 y.1).1 ((a2 y.1).2 le_rfl))
    have e2 : x.2 = y.2 := le_antisymm ((b1 y.2).1 ((b2 y.2).2 le_rfl))
      ((b2 x.2).1 ((b1 x.2).2 le_rfl))
    exact Prod.ext e1 e2

/-- The minimal withdrawals of the sharp structure are exactly the blocker sets of its
crossings (the count is `minimal_encard`). -/
theorem minimal_set_eq :
    {W : Finset (Rep n k) | Minimal (sharp n k).Avail W} =
      ↑(((sharp n k).cross Pa Pb).image (sharp n k).blk) := by
  ext W
  simp only [Set.mem_setOf_eq, coe_image, Set.mem_image, mem_coe, minimal_iff]
  constructor
  · rintro ⟨R, hR, rfl⟩; exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩; exact ⟨R, hR, rfl⟩

/-- **Sharpness.** The sharp structure has exactly `M n k` minimal withdrawals (all `n`, `k`). -/
theorem minimal_encard : {W : Finset (Rep n k) | Minimal (sharp n k).Avail W}.encard = M n k := by
  rw [minimal_set_eq, Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn, card_cross]
  intro R hR R' hR' h
  exact eq_of_blk_subset hR' hR (le_of_eq h)

theorem minimal_ncard : {W : Finset (Rep n k) | Minimal (sharp n k).Avail W}.ncard = M n k := by
  rw [minimal_set_eq, Set.ncard_coe_finset, card_image_of_injOn, card_cross]
  intro R hR R' hR' h
  exact eq_of_blk_subset hR' hR (le_of_eq h)

/-- The general upper bound applied to the sharp structure is attained. -/
theorem bound_attained (hk : 2 ≤ k) :
    (sharp n k).InternalCardLe k ∧ (sharp n k).H1 ∧ (sharp n k).H2 ∧ ¬ (sharp n k).Avail ∅ ∧
      {W : Finset (Rep n k) | Minimal (sharp n k).Avail W}.encard = M n k :=
  ⟨internalCard hk, H1, H2, H3, minimal_encard⟩

example : M 3 4 = 11 := by decide
example : M 2 3 = 3 := by decide

end Research.B060.Sharp
