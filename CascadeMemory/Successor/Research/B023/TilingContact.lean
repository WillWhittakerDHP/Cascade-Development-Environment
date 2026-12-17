import Mathlib
import Cascade.Observation

/-!
# B023 Target A: contact of intervals in a tiling factors through the index order

Research Lean, commission B023 (formalizer-1). Not part of any release.

Setting: `n + 1` closed intervals `[a i, b i]`, `i : Fin (n + 1)`, in a densely ordered linear
order `α` (ℝ is an instance).

* `Sorted a b`: nondegenerate (`a i < b i`), left endpoints monotone, pairwise disjoint interiors.
* `Covers a b`: the union is the closed interval `[a 0, b (last)]`.
* `IsTiling a b`: both.

Results.
* A1: `IsTiling.b_eq_a_succ` (consecutive endpoints coincide) and `IsTiling.meets_iff_adj`
  (intervals `i`, `j` meet iff `|i - j| ≤ 1`).
* A2: `contact_eq_adj_on_tile`, `resolves_tile` (any observation, in particular the left-endpoint
  order or the constant observation, resolves the contact relation on the tilings),
  `contact_factor_tile` (via `Cascade.Observation.resolves_iff_factor`).
* A3: `not_resolves_sorted_leftOrder`, `not_resolves_sorted_const` (ℝ, two intervals).
* A4: `Sorted.covers_iff_localNoGap`, `Sorted.localNoGap_iff_consecutive_meet`,
  `Sorted.covers_iff_contact_eq_adj`: relative to `Sorted`, the covering premise, the local no-gap
  premise and "contact is adjacency" are equivalent.
-/

set_option linter.unusedSectionVars false

namespace Research.B023.Tiling

open Set Cascade.Observation

section General

variable {α : Type} [LinearOrder α] [DenselyOrdered α] {n : ℕ}

/-- Sorted, nondegenerate intervals with pairwise disjoint interiors. -/
structure Sorted (a b : Fin (n + 1) → α) : Prop where
  nondeg : ∀ i, a i < b i
  mono : Monotone a
  disj : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))

/-- The union of the intervals is the one closed interval `[a 0, b last]` (no gap). -/
def Covers (a b : Fin (n + 1) → α) : Prop :=
  (⋃ i, Icc (a i) (b i)) = Icc (a 0) (b (Fin.last n))

/-- Local no-gap: consecutive intervals share their endpoint. -/
def LocalNoGap (a b : Fin (n + 1) → α) : Prop :=
  ∀ i j : Fin (n + 1), i.val + 1 = j.val → b i = a j

/-- The tiling premises. -/
structure IsTiling (a b : Fin (n + 1) → α) : Prop extends Sorted a b where
  cover : Covers a b

/-- Intervals `i` and `j` meet (have a common point). -/
def Meets (a b : Fin (n + 1) → α) (i j : Fin (n + 1)) : Prop :=
  ∃ x, x ∈ Icc (a i) (b i) ∧ x ∈ Icc (a j) (b j)

/-- Index adjacency: equal or consecutive (`|i - j| ≤ 1`). -/
def Adj (i j : Fin (n + 1)) : Prop :=
  i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem meets_symm {a b : Fin (n + 1) → α} {i j : Fin (n + 1)} :
    Meets a b i j → Meets a b j i := fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩

namespace Sorted

variable {a b : Fin (n + 1) → α}

/-- Disjoint interiors plus sorted left endpoints: an earlier interval ends before a later starts. -/
theorem b_le_a (h : Sorted a b) {i j : Fin (n + 1)} (hij : i < j) : b i ≤ a j := by
  by_contra hc
  push_neg at hc
  have hm : a j < min (b i) (b j) := lt_min hc (h.nondeg j)
  obtain ⟨x, hx1, hx2⟩ := exists_between hm
  have hxi : x ∈ Ioo (a i) (b i) :=
    ⟨lt_of_le_of_lt (h.mono hij.le) hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩
  have hxj : x ∈ Ioo (a j) (b j) := ⟨hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (h.disj i j hij.ne) hxi hxj

theorem b_mono (h : Sorted a b) : Monotone b := by
  intro i j hij
  rcases hij.lt_or_eq with hlt | heq
  · exact (h.b_le_a hlt).trans (h.nondeg j).le
  · rw [heq]

/-- Non-adjacent intervals are separated (sortedness and disjoint interiors alone). -/
theorem not_meets_of_gap (h : Sorted a b) {i j : Fin (n + 1)} (hij : i.val + 2 ≤ j.val) :
    ¬ Meets a b i j := by
  rintro ⟨x, ⟨-, hx1⟩, ⟨hx2, -⟩⟩
  let m : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have him : i < m := by simp [Fin.lt_def, m]
  have hmj : m < j := by simp [Fin.lt_def, m]; omega
  have : b i < a j :=
    lt_of_le_of_lt (h.b_le_a him) (lt_of_lt_of_le (h.nondeg m) (h.b_le_a hmj))
  exact absurd (hx2.trans hx1) (not_le.mpr this)

/-- Meets implies adjacency, without the covering premise. -/
theorem adj_of_meets (h : Sorted a b) {i j : Fin (n + 1)} (hm : Meets a b i j) : Adj i j := by
  by_contra hc
  simp only [Adj, not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hne : i.val ≠ j.val := fun e => h1 (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h.not_meets_of_gap (by omega) hm
  · exact h.not_meets_of_gap (by omega) (meets_symm hm)

/-- For consecutive intervals, meeting is exactly the local no-gap equation. -/
theorem consecutive_meets_iff (h : Sorted a b) {i j : Fin (n + 1)} (hij : i.val + 1 = j.val) :
    Meets a b i j ↔ b i = a j := by
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  constructor
  · rintro ⟨x, ⟨-, hx1⟩, ⟨hx2, -⟩⟩
    exact le_antisymm (h.b_le_a hlt) (hx2.trans hx1)
  · intro e
    exact ⟨b i, ⟨(h.nondeg i).le, le_rfl⟩, ⟨e.ge, e ▸ (h.nondeg j).le⟩⟩

/-- **A4 (local form).** Under `Sorted`, the local no-gap premise says exactly that consecutive
intervals meet. -/
theorem localNoGap_iff_consecutive_meet (h : Sorted a b) :
    LocalNoGap a b ↔ ∀ i j : Fin (n + 1), i.val + 1 = j.val → Meets a b i j :=
  forall₂_congr fun _ _ => forall_congr' fun hij => (h.consecutive_meets_iff hij).symm

theorem union_subset (h : Sorted a b) :
    (⋃ i, Icc (a i) (b i)) ⊆ Icc (a 0) (b (Fin.last n)) := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact ⟨(h.mono (Fin.zero_le k)).trans hk.1, hk.2.trans (h.b_mono (Fin.le_last k))⟩

/-- **A4 (global form).** Under `Sorted`, covering is equivalent to local no-gap. -/
theorem covers_iff_localNoGap (h : Sorted a b) : Covers a b ↔ LocalNoGap a b := by
  constructor
  · intro hc i j hij
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    refine le_antisymm (h.b_le_a hlt) ?_
    by_contra hne
    push_neg at hne
    obtain ⟨x, hx1, hx2⟩ := exists_between hne
    have hx : x ∈ Icc (a 0) (b (Fin.last n)) :=
      ⟨((h.mono (Fin.zero_le i)).trans (h.nondeg i).le).trans hx1.le,
        (hx2.trans (h.nondeg j)).le.trans (h.b_mono (Fin.le_last j))⟩
    rw [← hc] at hx
    obtain ⟨k, hk1, hk2⟩ := mem_iUnion.mp hx
    by_cases hki : k.val ≤ i.val
    · exact absurd (hk2.trans (h.b_mono (Fin.le_def.mpr hki))) (not_le.mpr hx1)
    · have hjk : j ≤ k := Fin.le_def.mpr (by omega)
      exact absurd ((h.mono hjk).trans hk1) (not_le.mpr hx2)
  · intro hl
    refine le_antisymm h.union_subset ?_
    rintro x ⟨hx0, hxl⟩
    classical
    let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => a k ≤ x)
    have hs : s.Nonempty := ⟨0, by simp [s, hx0]⟩
    let k := s.max' hs
    have hk : a k ≤ x := by
      have := s.max'_mem hs
      simpa [s] using this
    refine mem_iUnion.mpr ⟨k, hk, ?_⟩
    by_cases hkl : k.val = n
    · have : k = Fin.last n := Fin.ext hkl
      rw [this]; exact hxl
    · let j : Fin (n + 1) := ⟨k.val + 1, by omega⟩
      have hj : ¬ a j ≤ x := by
        intro hjx
        have : j ≤ k := s.le_max' j (by simp [s, hjx])
        simp [Fin.le_def, j] at this
      rw [hl k j rfl]
      exact (not_le.mp hj).le

end Sorted

namespace IsTiling

variable {a b : Fin (n + 1) → α}

/-- **A1 (endpoints).** In a tiling, consecutive intervals share their endpoint. -/
theorem b_eq_a_succ (h : IsTiling a b) {i j : Fin (n + 1)} (hij : i.val + 1 = j.val) :
    b i = a j :=
  (h.toSorted.covers_iff_localNoGap.mp h.cover) i j hij

/-- **A1 (contact).** In a tiling, intervals `i` and `j` meet iff `i`, `j` are equal or
consecutive. -/
theorem meets_iff_adj (h : IsTiling a b) (i j : Fin (n + 1)) : Meets a b i j ↔ Adj i j := by
  refine ⟨h.toSorted.adj_of_meets, ?_⟩
  rintro (rfl | hij | hji)
  · exact ⟨a i, ⟨le_rfl, (h.nondeg i).le⟩, ⟨le_rfl, (h.nondeg i).le⟩⟩
  · exact (h.toSorted.consecutive_meets_iff hij).mpr (h.b_eq_a_succ hij)
  · exact meets_symm ((h.toSorted.consecutive_meets_iff hji).mpr (h.b_eq_a_succ hji))

end IsTiling

/-- **A4 (contact form).** Under `Sorted`, covering holds iff the contact relation is index
adjacency. So, relative to the sorted family, the covering premise is equivalent to the contact
conclusion it is used to derive. -/
theorem Sorted.covers_iff_contact_eq_adj {a b : Fin (n + 1) → α} (h : Sorted a b) :
    Covers a b ↔ Meets a b = Adj := by
  constructor
  · intro hc
    funext i j
    exact propext ((IsTiling.mk h hc).meets_iff_adj i j)
  · intro he
    rw [h.covers_iff_localNoGap, h.localNoGap_iff_consecutive_meet]
    intro i j hij
    rw [he]; exact Or.inr (Or.inl hij)

/-! ## A2: the contact relation factors through the index order on tilings -/

/-- Configurations: left and right endpoint functions. -/
abbrev Config (α : Type) (n : ℕ) := (Fin (n + 1) → α) × (Fin (n + 1) → α)

/-- `Γ_tile`: the tilings of length `n + 1`. -/
def GammaTile (α : Type) [LinearOrder α] (n : ℕ) : Set (Config α n) :=
  {c | IsTiling c.1 c.2}

/-- The larger family: sorted, nondegenerate, disjoint interiors, gaps allowed. -/
def GammaSorted (α : Type) [LinearOrder α] (n : ℕ) : Set (Config α n) :=
  {c | Sorted c.1 c.2}

/-! The contact relation of a configuration `c` is `Meets c.1 c.2`. -/

/-- The order of left endpoints, as an observation of a configuration. -/
def leftOrder (c : Config α n) : Fin (n + 1) → Fin (n + 1) → Prop := fun i j => c.1 i ≤ c.1 j

theorem tile_subset_sorted : GammaTile α n ⊆ GammaSorted α n := fun _ h => h.toSorted

/-- On `Γ_tile` the contact relation is the same for every member: index adjacency. -/
theorem contact_eq_adj_on_tile : ∀ c ∈ GammaTile α n, Meets c.1 c.2 = Adj := by
  intro c hc
  funext i j
  exact propext (IsTiling.meets_iff_adj hc i j)

/-- **A2.** Every observation resolves the contact relation on `Γ_tile` (it is constant there). -/
theorem resolves_tile {O : Type} (obs : Config α n → O) :
    Resolves (GammaTile α n) obs (fun c => Meets c.1 c.2) := by
  intro c hc c' hc' _
  exact (contact_eq_adj_on_tile c hc).trans (contact_eq_adj_on_tile c' hc').symm

/-- **A2, factoring form** through `Cascade.Observation.resolves_iff_factor`. -/
theorem contact_factor_tile {O : Type} (obs : Config α n → O) :
    ∃ g : O → (Fin (n + 1) → Fin (n + 1) → Prop),
      ∀ c ∈ GammaTile α n, Meets c.1 c.2 = g (obs c) :=
  resolves_iff_factor.mp (resolves_tile obs)

/-- A2 with the index order (left-endpoint order) as the observation. -/
theorem resolves_tile_leftOrder : Resolves (GammaTile α n) leftOrder (fun c => Meets c.1 c.2) :=
  resolves_tile leftOrder

/-- A2 with the constant observation, one pair `i, j` at a time. -/
theorem resolves_tile_const_pair (i j : Fin (n + 1)) :
    Resolves (GammaTile α n) (fun _ => ()) (fun c => Meets c.1 c.2 i j) := by
  intro c hc c' hc' _
  show Meets c.1 c.2 i j = Meets c'.1 c'.2 i j
  rw [contact_eq_adj_on_tile c hc, contact_eq_adj_on_tile c' hc']

/-- On the larger family, contact is still contained in adjacency (the non-adjacent separation
does not use the covering premise). -/
theorem contact_le_adj_on_sorted : ∀ c ∈ GammaSorted α n, ∀ i j, Meets c.1 c.2 i j → Adj i j :=
  fun _ hc _ _ hm => Sorted.adj_of_meets hc hm

end General

/-! ## A3: separation on the sorted family (ℝ, two intervals) -/

section Separation

/-- `[0,1]`, `[1,2]`: touching. -/
noncomputable def cTouch : Config ℝ 1 := (![0, 1], ![1, 2])

/-- `[0,1]`, `[2,3]`: separated. -/
noncomputable def cGap : Config ℝ 1 := (![0, 2], ![1, 3])

theorem cTouch_sorted : cTouch ∈ GammaSorted ℝ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [cTouch]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cTouch]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [cTouch]
      rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith [h1.2, h2.1]
    · simp only [cTouch]
      rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith [h1.1, h2.2]
    · exact absurd rfl hij

theorem cGap_sorted : cGap ∈ GammaSorted ℝ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [cGap]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cGap]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [cGap]
      rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith [h1.2, h2.1]
    · simp only [cGap]
      rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith [h1.1, h2.2]
    · exact absurd rfl hij

theorem cTouch_tile : cTouch ∈ GammaTile ℝ 1 := by
  refine ⟨cTouch_sorted, ?_⟩
  rw [Sorted.covers_iff_localNoGap cTouch_sorted]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [cTouch]

theorem cTouch_meets : Meets cTouch.1 cTouch.2 0 1 :=
  ⟨1, by norm_num [cTouch], by norm_num [cTouch]⟩

theorem cGap_not_meets : ¬ Meets cGap.1 cGap.2 0 1 := by
  rintro ⟨x, ⟨-, h1⟩, ⟨h2, -⟩⟩
  simp [cGap] at h1 h2
  linarith

theorem cGap_not_tile : cGap ∉ GammaTile ℝ 1 := fun h => cGap_not_meets
  (by rw [contact_eq_adj_on_tile _ h]; exact Or.inr (Or.inl rfl))

theorem same_leftOrder : leftOrder cTouch = leftOrder cGap := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [leftOrder, cTouch, cGap]

/-- **A3.** On the sorted family (gaps allowed), the left-endpoint order does not resolve contact
of intervals 0 and 1. -/
theorem not_resolves_sorted_leftOrder :
    ¬ Resolves (GammaSorted ℝ 1) leftOrder (fun c => Meets c.1 c.2 0 1) := by
  intro h
  have h2 : Meets cTouch.1 cTouch.2 0 1 = Meets cGap.1 cGap.2 0 1 :=
    h cTouch cTouch_sorted cGap cGap_sorted same_leftOrder
  exact cGap_not_meets (h2 ▸ cTouch_meets)

/-- **A3**, constant observation form. -/
theorem not_resolves_sorted_const :
    ¬ Resolves (GammaSorted ℝ 1) (fun _ => ()) (fun c => Meets c.1 c.2 0 1) := by
  intro h
  have h2 : Meets cTouch.1 cTouch.2 0 1 = Meets cGap.1 cGap.2 0 1 :=
    h cTouch cTouch_sorted cGap cGap_sorted rfl
  exact cGap_not_meets (h2 ▸ cTouch_meets)

end Separation

end Research.B023.Tiling
