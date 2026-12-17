import Mathlib

/-!
# B060: minimal withdrawals on layered paths with one blocker set per transition

Layers `0..n`, layer `l` has a finite value type `V l`. Each transition
`(i, x, y)` is possible or not (`poss`), and carries ONE blocker set `B i x y : Finset ρ`.
A withdrawal `W : Finset ρ` makes a transition available iff it is possible and `B ⊆ W`.
`Avail W` : some path from `lo` (layer 0) to `ro` (layer n) is available under `W`.

Main result `Layered.minimal_encard_le`: under H1–H3 and `card (V l) ≤ k` for internal
layers, the set of inclusion-minimal `W` with `Avail W` has at most
`M n k = ∑ r < n, (n - r) * (k - 2) ^ r` elements (`encard`, so finiteness is included).
-/

namespace Research.B060

open Finset

/-- The bound `M(n,k) = ∑_{r<n} (n-r)(k-2)^r`. -/
def M (n k : ℕ) : ℕ := ∑ r ∈ range n, (n - r) * (k - 2) ^ r

/-- A layered path structure with `n` links, a single blocker set per transition. -/
structure Layered (n : ℕ) (ρ : Type*) where
  V : Fin (n+1) → Type
  [fin : ∀ i, Fintype (V i)]
  [deq : ∀ i, DecidableEq (V i)]
  poss : (i : Fin n) → V i.castSucc → V i.succ → Prop
  B : (i : Fin n) → V i.castSucc → V i.succ → Finset ρ
  lo : V 0
  ro : V (Fin.last n)

attribute [instance] Layered.fin Layered.deq

namespace Layered

variable {n : ℕ} {ρ : Type*} (S : Layered n ρ)

/-- A candidate whole: one value per layer. -/
abbrev Path := (l : Fin (n+1)) → S.V l

/-- Every transition of `p` is available under `W`. -/
def Avl (W : Finset ρ) (p : S.Path) : Prop :=
  ∀ i : Fin n, S.poss i (p i.castSucc) (p i.succ) ∧ S.B i (p i.castSucc) (p i.succ) ⊆ W

/-- Some path from `lo` to `ro` is available under `W`. -/
def Avail (W : Finset ρ) : Prop :=
  ∃ p : S.Path, S.Avl W p ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro

/-- (H1) under `∅` some available path starts at `lo`. -/
def H1 : Prop := ∃ p : S.Path, S.Avl ∅ p ∧ p 0 = S.lo
/-- (H2) under `∅` some available path ends at `ro`. -/
def H2 : Prop := ∃ p : S.Path, S.Avl ∅ p ∧ p (Fin.last n) = S.ro

/-- Internal layers `1..n-1` have at most `k` values. -/
def InternalCardLe (k : ℕ) : Prop :=
  ∀ l : Fin (n+1), l ≠ 0 → l ≠ Fin.last n → Fintype.card (S.V l) ≤ k

/-- Union of the blockers along a path. -/
def blk [DecidableEq ρ] (p : S.Path) : Finset ρ :=
  univ.biUnion (fun i : Fin n => S.B i (p i.castSucc) (p i.succ))

lemma avl_iff [DecidableEq ρ] {W : Finset ρ} {p : S.Path} :
    S.Avl W p ↔ (∀ i, S.poss i (p i.castSucc) (p i.succ)) ∧ S.blk p ⊆ W := by
  simp only [Avl, blk, Finset.biUnion_subset, Finset.mem_univ, true_implies, forall_and]

lemma Avl.mono {W W' : Finset ρ} (h : W ⊆ W') {p : S.Path} (hp : S.Avl W p) : S.Avl W' p :=
  fun i => ⟨(hp i).1, (hp i).2.trans h⟩

/-- Splice: `p` up to layer `l`, then `q`. -/
def splice (p q : S.Path) (l : Fin (n+1)) : S.Path := fun m => if m ≤ l then p m else q m

lemma Avl_splice {W : Finset ρ} {p q : S.Path} {l : Fin (n+1)}
    (hp : S.Avl W p) (hq : S.Avl W q) (h : p l = q l) : S.Avl W (S.splice p q l) := by
  intro i
  by_cases h1 : i.succ ≤ l
  · have h0 : i.castSucc ≤ l := le_trans (Fin.castSucc_lt_succ (i := i)).le h1
    simp only [splice, h1, h0, ↓reduceIte]; exact hp i
  · by_cases h0 : i.castSucc ≤ l
    · have : i.castSucc = l := by
        apply le_antisymm h0
        rw [not_le] at h1
        exact Fin.le_castSucc_iff.mpr h1
      subst this
      simp only [splice, h1, h0, ↓reduceIte]
      rw [h]; exact hq i
    · simp only [splice, h1, h0, ↓reduceIte]; exact hq i

/-- Two `∅`-available paths, one from `lo` and one to `ro`, share no node (else splice). -/
lemma disj (H3 : ¬ S.Avail ∅) {P1 P2 : S.Path} (h1 : S.Avl ∅ P1) (hlo : P1 0 = S.lo)
    (h2 : S.Avl ∅ P2) (hro : P2 (Fin.last n) = S.ro) (l : Fin (n+1)) : P1 l ≠ P2 l := by
  intro h
  apply H3
  refine ⟨S.splice P1 P2 l, S.Avl_splice h1 h2 h, ?_, ?_⟩
  · simp [splice, hlo]
  · by_cases hl : Fin.last n ≤ l
    · have : l = Fin.last n := le_antisymm (Fin.le_last l) hl
      subst this; simp [splice, h, hro]
    · simp [splice, hl, hro]

/-- Allowed values at layer `l` for a crossing leaving `P1` at `i` and joining `P2` at `j`. -/
def T (P1 P2 : S.Path) (i j : Fin (n+1)) (l : Fin (n+1)) : Finset (S.V l) :=
  if l ≤ i then {P1 l} else if j ≤ l then {P2 l} else univ.filter (fun x => x ≠ P1 l ∧ x ≠ P2 l)

/-- Crossings, as spliced paths: `P1` on `[0,i]`, interior avoiding `P1,P2`, `P2` on `[j,n]`. -/
def cross (P1 P2 : S.Path) : Finset S.Path :=
  (univ.filter (fun ij : Fin (n+1) × Fin (n+1) => ij.1 < ij.2)).biUnion
    (fun ij => Fintype.piFinset (S.T P1 P2 ij.1 ij.2))

/-- Key extraction: a path available under `W` yields a crossing available under `W`
with the same endpoints. -/
theorem exists_cross (H3 : ¬ S.Avail ∅) {P1 P2 : S.Path} (h1 : S.Avl ∅ P1) (hlo : P1 0 = S.lo)
    (h2 : S.Avl ∅ P2) (hro : P2 (Fin.last n) = S.ro) {W : Finset ρ} (hW : S.Avail W) :
    ∃ R ∈ S.cross P1 P2, S.Avl W R ∧ R 0 = S.lo ∧ R (Fin.last n) = S.ro := by
  obtain ⟨Q, hQ, hQ0, hQn⟩ := hW
  have hd := S.disj H3 h1 hlo h2 hro
  obtain ⟨i, hi, hi_max⟩ : ∃ i, Q i = P1 i ∧ ∀ l, Q l = P1 l → l ≤ i := by
    let A := univ.filter (fun l => Q l = P1 l)
    have hA : A.Nonempty := ⟨0, by simp [A, hQ0, hlo]⟩
    exact ⟨A.max' hA, (mem_filter.1 (A.max'_mem hA)).2,
      fun l hl => A.le_max' l (by simp [A, hl])⟩
  have hilast : i < Fin.last n := by
    refine lt_of_le_of_ne (Fin.le_last _) ?_
    intro h; subst h
    exact hd _ (hi.symm.trans (hQn.trans hro.symm))
  obtain ⟨j, hij, hj, hj_min⟩ : ∃ j, i < j ∧ Q j = P2 j ∧ ∀ l, i < l → Q l = P2 l → j ≤ l := by
    let A := univ.filter (fun l => i < l ∧ Q l = P2 l)
    have hA : A.Nonempty := ⟨Fin.last n, by simp [A, hilast, hQn, hro]⟩
    obtain ⟨h1', h2'⟩ := (mem_filter.1 (A.min'_mem hA)).2
    exact ⟨A.min' hA, h1', h2', fun l hl hl' => A.min'_le l (by simp [A, hl, hl'])⟩
  let R := S.splice (S.splice P1 Q i) P2 j
  have hR_le : ∀ l, l ≤ i → R l = P1 l := by
    intro l hl; simp [R, splice, hl, le_trans hl hij.le]
  have hR_ge : ∀ l, j ≤ l → R l = P2 l := by
    intro l hl
    by_cases hlj : l ≤ j
    · have : l = j := le_antisymm hlj hl
      subst this
      simp [R, splice, not_le.2 hij, hj]
    · simp [R, splice, hlj]
  have hR_mid : ∀ l, i < l → l < j → R l = Q l := by
    intro l hil hlj; simp [R, splice, not_le.2 hil, hlj.le]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · refine mem_biUnion.2 ⟨(i, j), by simp [hij], ?_⟩
    rw [Fintype.mem_piFinset]
    intro l
    simp only [T]
    split_ifs with ha hb
    · rw [hR_le l ha]; exact mem_singleton_self _
    · rw [hR_ge l hb]; exact mem_singleton_self _
    · rw [not_le] at ha hb
      rw [hR_mid l ha hb]
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro h; exact absurd (hi_max l h) (not_le.2 ha)
      · intro h; exact absurd (hj_min l ha h) (not_le.2 hb)
  · refine S.Avl_splice (S.Avl_splice (Avl.mono S (empty_subset _) h1) hQ hi.symm)
      (Avl.mono S (empty_subset _) h2) ?_
    simp [splice, not_le.2 hij, hj]
  · rw [hR_le 0 (Fin.zero_le _), hlo]
  · rw [hR_ge _ (Fin.le_last _), hro]

/-- Every minimal withdrawal is the blocker union of a crossing. -/
theorem minimal_eq_blk [DecidableEq ρ] (H3 : ¬ S.Avail ∅) {P1 P2 : S.Path} (h1 : S.Avl ∅ P1)
    (hlo : P1 0 = S.lo) (h2 : S.Avl ∅ P2) (hro : P2 (Fin.last n) = S.ro) {W : Finset ρ}
    (hW : Minimal S.Avail W) : ∃ R ∈ S.cross P1 P2, W = S.blk R := by
  obtain ⟨R, hRc, hR, hR0, hRn⟩ := S.exists_cross H3 h1 hlo h2 hro hW.1
  rw [avl_iff] at hR
  refine ⟨R, hRc, le_antisymm (hW.2 ⟨R, (S.avl_iff).2 ⟨hR.1, subset_rfl⟩, hR0, hRn⟩ hR.2) hR.2⟩

lemma card_filter_ne_ne {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (univ.filter (fun x => x ≠ a ∧ x ≠ b)).card = Fintype.card α - 2 := by
  have : univ.filter (fun x => x ≠ a ∧ x ≠ b) = (univ.erase a).erase b := by
    ext x; simp [and_comm]
  rw [this, card_erase_of_mem (by simp [Ne.symm hab]), card_erase_of_mem (mem_univ _),
    card_univ]
  omega

lemma card_T_le {k : ℕ} (hk : S.InternalCardLe k) {P1 P2 : S.Path} (hd : ∀ l, P1 l ≠ P2 l)
    (i j l : Fin (n+1)) :
    (S.T P1 P2 i j l).card ≤ if l ∈ Ioo i j then k - 2 else 1 := by
  unfold T
  by_cases ha : l ≤ i
  · have : l ∉ Ioo i j := fun h => absurd (mem_Ioo.1 h).1 (not_lt.2 ha)
    simp [ha, this]
  · by_cases hb : j ≤ l
    · have : l ∉ Ioo i j := fun h => absurd (mem_Ioo.1 h).2 (not_lt.2 hb)
      simp [ha, hb, this]
    · have hc1 : i < l := not_le.1 ha
      have hc2 : l < j := not_le.1 hb
      have hc : l ∈ Ioo i j := mem_Ioo.2 ⟨hc1, hc2⟩
      rw [if_neg ha, if_neg hb, if_pos hc, card_filter_ne_ne (hd l)]
      have h0 : l ≠ 0 := by
        rintro rfl; exact absurd hc1 (not_lt.2 (Fin.zero_le _))
      have hn : l ≠ Fin.last n := by
        rintro rfl; exact absurd hc2 (not_lt.2 (Fin.le_last _))
      have := hk l h0 hn
      omega

lemma card_cross_le {k : ℕ} (hk : S.InternalCardLe k) {P1 P2 : S.Path} (hd : ∀ l, P1 l ≠ P2 l) :
    (S.cross P1 P2).card ≤
      ∑ ij ∈ univ.filter (fun ij : Fin (n+1) × Fin (n+1) => ij.1 < ij.2),
        (k - 2) ^ ((ij.2 : ℕ) - ij.1 - 1) := by
  refine (card_biUnion_le).trans (sum_le_sum fun ij _ => ?_)
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun l _ => S.card_T_le hk hd ij.1 ij.2 l).trans ?_
  rw [prod_ite_mem, univ_inter, prod_const, Fin.card_Ioo]

end Layered

/-! ## The counting identity -/

/-- Summand of the pair sum. -/
def pg (c a b : ℕ) : ℕ := if a < b then c ^ (b - a - 1) else 0

lemma M_succ (n k : ℕ) : M (n+1) k = M n k + ∑ r ∈ range (n+1), (k - 2) ^ r := by
  unfold M
  have : ∀ r ∈ range (n+1), (n + 1 - r) * (k-2)^r = (n - r) * (k-2)^r + (k-2)^r := by
    intro r hr; rw [mem_range] at hr
    rw [show n + 1 - r = (n - r) + 1 by omega, add_mul, one_mul]
  rw [sum_congr rfl this, sum_add_distrib, sum_range_succ (fun r => (n - r) * (k-2)^r)]
  simp

lemma pairSum_range (c n : ℕ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (if i < j then c ^ (j - i - 1) else 0) =
      ∑ r ∈ range n, (n - r) * c ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => ∑ j ∈ range (n+1+1), _)]
    have hrow : ∑ j ∈ range (n+1+1), (if n + 1 < j then c ^ (j - (n+1) - 1) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj; rw [if_neg (by omega)]
    rw [hrow, add_zero]
    simp_rw [sum_range_succ (fun j => if _ < j then c ^ (j - _ - 1) else 0) (n+1)]
    rw [sum_add_distrib, ih]
    have hcol : ∑ i ∈ range (n+1), (if i < n + 1 then c ^ (n + 1 - i - 1) else 0) =
        ∑ r ∈ range (n+1), c ^ r := by
      rw [← sum_range_reflect (fun r => c ^ r) (n+1)]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi; rw [if_pos hi]; congr 1; omega
    rw [hcol]
    have := M_succ n (c + 2)
    simp only [M, Nat.add_sub_cancel] at this
    rw [this]

lemma pairSum_eq_M (n k : ℕ) :
    ∑ ij ∈ univ.filter (fun ij : Fin (n+1) × Fin (n+1) => ij.1 < ij.2),
        (k - 2) ^ ((ij.2 : ℕ) - ij.1 - 1) = M n k := by
  rw [sum_filter, ← univ_product_univ, sum_product]
  have : ∀ i j : Fin (n+1), (if i < j then (k-2) ^ ((j : ℕ) - i - 1) else 0) =
      pg (k-2) i j := by
    intro i j
    unfold pg
    by_cases h : i < j
    · have h' : (i:ℕ) < j := h
      rw [if_pos h, if_pos h']
    · have h' : ¬ (i:ℕ) < j := h
      rw [if_neg h, if_neg h']
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ j : Fin (n+1), pg (k-2) a j) (n+1)]
  rw [sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (pg (k-2) a) (n+1)]
  exact pairSum_range (k-2) n

namespace Layered

variable {n : ℕ} {ρ : Type*} (S : Layered n ρ)

/-! ## Theorem 1: the upper bound -/

/-- **Upper bound.** Under H1–H3 and internal layers of size `≤ k`, the inclusion-minimal
withdrawals `W` with `Avail W` number at most `M n k` (as an extended cardinal, so the set is
finite). -/
theorem minimal_encard_le (k : ℕ) (H1 : S.H1) (H2 : S.H2) (H3 : ¬ S.Avail ∅)
    (hk : S.InternalCardLe k) :
    {W : Finset ρ | Minimal S.Avail W}.encard ≤ M n k := by
  classical
  obtain ⟨P1, h1, hlo⟩ := H1
  obtain ⟨P2, h2, hro⟩ := H2
  have hd := S.disj H3 h1 hlo h2 hro
  have hsub : {W : Finset ρ | Minimal S.Avail W} ⊆ ↑((S.cross P1 P2).image S.blk) := by
    intro W hW
    obtain ⟨R, hR, rfl⟩ := S.minimal_eq_blk H3 h1 hlo h2 hro hW
    exact mem_coe.2 (mem_image_of_mem _ hR)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  refine card_image_le.trans ((S.card_cross_le hk hd).trans ?_)
  rw [pairSum_eq_M]

theorem minimal_finite (k : ℕ) (H1 : S.H1) (H2 : S.H2) (H3 : ¬ S.Avail ∅)
    (hk : S.InternalCardLe k) : {W : Finset ρ | Minimal S.Avail W}.Finite :=
  Set.finite_of_encard_le_coe (S.minimal_encard_le k H1 H2 H3 hk)

theorem minimal_ncard_le (k : ℕ) (H1 : S.H1) (H2 : S.H2) (H3 : ¬ S.Avail ∅)
    (hk : S.InternalCardLe k) : {W : Finset ρ | Minimal S.Avail W}.ncard ≤ M n k := by
  have h := S.minimal_encard_le k H1 H2 H3 hk
  rw [← (S.minimal_finite k H1 H2 H3 hk).cast_ncard_eq] at h
  exact_mod_cast h

/-- For `n ≥ 2` and `k ≤ 1` the hypotheses H1–H3 and `InternalCardLe k` cannot hold together:
the two `∅`-paths must differ at layer 1 (`disj`), so layer 1 has at least two values. -/
theorem hyps_inconsistent_small_k {k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 1) :
    ¬ (S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe k) := by
  rintro ⟨⟨P1, h1, hlo⟩, ⟨P2, h2, hro⟩, H3, hc⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (n+1), (l : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h0 : l ≠ 0 := fun h => by rw [h] at hl; simp at hl
  have hn' : l ≠ Fin.last n := fun h => by rw [h, Fin.val_last] at hl; omega
  have hcard := (hc l h0 hn').trans hk
  exact S.disj H3 h1 hlo h2 hro l (Fintype.card_le_one_iff.1 hcard _ _)

end Layered

/-! ## Theorem 3: closed forms -/

lemma geom_two (n : ℕ) : ∑ r ∈ range n, 2 ^ r + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem M_two (n : ℕ) : M n 2 = n := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ, ih, sum_range_succ']
    simp

theorem M_three_two_mul (n : ℕ) : 2 * M n 3 = n * (n + 1) := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ, mul_add, ih]
    simp; ring

theorem M_three (n : ℕ) : M n 3 = n * (n + 1) / 2 := by
  rw [← M_three_two_mul]; omega

theorem M_four_add (n : ℕ) : M n 4 + n + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [M_succ]
    have := geom_two (n+1)
    simp only [show (4:ℕ) - 2 = 2 from rfl] at *
    rw [pow_succ 2 (n+1)]
    omega

theorem M_four (n : ℕ) : M n 4 = 2 ^ (n + 1) - n - 2 := by
  have := M_four_add n; omega

end Research.B060
