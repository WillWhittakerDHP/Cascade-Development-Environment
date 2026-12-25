import Mathlib

/-!
# Chained unit intervals on the line and on a circle

The tiles `[i, i + 1]` for `i < n` in `ℝ`, and their images in a circle `ℝ / Lℤ`, have the same increasing left
endpoints `0, 1, …, n - 1`.  Contact of closed tiles is intersection.

* On the line, tiles `i`, `j` meet iff `i ≤ j + 1 ∧ j ≤ i + 1` (`lineTile_meet_iff`), and for `n ≥ 1` the tiles cover
  `[0, n]` (`lineTiles_cover`).
* On a circle of length `L`, arcs `i`, `j` meet iff `i - j` is within 1 of an integer multiple of `L` (`arc_meet_iff`).
  On the circle of length `n ≥ 3`, contact is contact on the line together with the pair of the first and the last tile
  (`circle_meet_iff`), so the order of the listing does not determine contact (`order_does_not_determine_contact`).
* For `L > 0` the `n` arcs have the arc from `0` to `n` as their union if `n ≥ 1` (`iUnion_arc`), and it is not the
  whole circle exactly when `n < L` (`iUnion_arc_ne_univ_iff`).  For `n ≥ 3` contact is adjacency in the chain exactly
  then (`path_contact_iff`).  The hypothesis `3 ≤ n` is needed: for `n = 2` and `L = 3 / 2` contact is adjacency
  although `n < L` fails (`path_contact_two`).
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings.Circle

/-- The `i`-th closed unit tile on the line. -/
def lineTile (i : ℕ) : Set ℝ := Set.Icc (i : ℝ) (i + 1)

/-- The `i`-th tile on the circle of length `n`: the image of the `i`-th line tile. -/
def circleTile (n i : ℕ) : Set (AddCircle (n : ℝ)) := (fun x : ℝ => (x : AddCircle (n : ℝ))) '' lineTile i

theorem lineTile_meet_iff (i j : ℕ) :
    (lineTile i ∩ lineTile j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1 := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor
    · have : (i : ℝ) ≤ j + 1 := by linarith
      exact_mod_cast this
    · have : (j : ℝ) ≤ i + 1 := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (i : ℝ) ≤ j + 1 := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ i + 1 := by exact_mod_cast h2
    refine ⟨max (i : ℝ) j, ⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
    · exact max_le (by linarith) h2'
    · exact max_le h1' (by linarith)

theorem lineTiles_cover {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) n) :
    ∃ i < n, x ∈ lineTile i := by
  obtain ⟨h0, hn'⟩ := hx
  by_cases hxn : x < n
  · refine ⟨⌊x⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
    exact (Nat.floor_lt h0).2 hxn
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hn]; push_cast; linarith
    · rw [Nat.cast_sub hn]; push_cast; linarith

/-- The unit arc from `i` on the circle of length `L`; `circleTile n` is the case `L = n`. -/
def arc (L : ℝ) (i : ℕ) : Set (AddCircle L) := (fun x : ℝ => (x : AddCircle L)) '' lineTile i

variable {L : ℝ} {n : ℕ}

theorem arc_meet_iff (i j : ℕ) : (arc L i ∩ arc L j).Nonempty ↔ ∃ k : ℤ, |(i : ℝ) - j - k * L| ≤ 1 := by
  simp only [abs_le]
  constructor
  · rintro ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, y, ⟨h3, h4⟩, e⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq (s := AddSubgroup.zmultiples L)).1 e)
    rw [zsmul_eq_mul] at hk
    exact ⟨k, by linarith, by linarith⟩
  · rintro ⟨k, h1, h2⟩
    refine ⟨_, ⟨max (i : ℝ) (j + k * L), ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩, rfl⟩,
      max (i : ℝ) (j + k * L) - k * L, ⟨?_, ?_⟩, ?_⟩
    · linarith [le_max_right (i : ℝ) (j + k * L)]
    · linarith [max_le (show (i : ℝ) ≤ j + k * L + 1 by linarith) (show (j : ℝ) + k * L ≤ j + k * L + 1 by linarith)]
    · rw [← zsmul_eq_mul]; simp [AddCircle.coe_period]

theorem circle_meet_iff {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n) :
    (circleTile n i ∩ circleTile n j).Nonempty ↔
      (lineTile i ∩ lineTile j).Nonempty ∨ (i = 0 ∧ j = n - 1) ∨ (i = n - 1 ∧ j = 0) := by
  rw [lineTile_meet_iff]
  refine (arc_meet_iff (L := n) i j).trans ⟨fun ⟨k, h⟩ => ?_, fun h => ?_⟩
  · have h' : |(i : ℤ) - j - k * n| ≤ 1 := by exact_mod_cast h
    rw [abs_le] at h'
    have h1 : k < 2 := by nlinarith
    have h2 : -2 < k := by nlinarith
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    all_goals omega
  · have : ∃ k : ℤ, |(i : ℤ) - j - k * n| ≤ 1 := by
      simp only [abs_le]
      rcases h with h | h | h
      exacts [⟨0, by omega⟩, ⟨-1, by omega⟩, ⟨1, by omega⟩]
    exact this.imp fun k hk => by exact_mod_cast hk

theorem order_does_not_determine_contact {n : ℕ} (hn : 3 ≤ n) :
    (lineTile 0 ∩ lineTile (n - 1) = ∅) ∧ (circleTile n 0 ∩ circleTile n (n - 1)).Nonempty :=
  ⟨by rw [← Set.not_nonempty_iff_eq_empty, lineTile_meet_iff]; omega,
    (circle_meet_iff hn (by omega) (by omega)).2 (by omega)⟩

/-- On the circle of length 4, tiles 0 and 2 do not meet. -/
example : ¬ (circleTile 4 0 ∩ circleTile 4 2).Nonempty := by
  rw [circle_meet_iff (by norm_num) (by norm_num) (by norm_num), lineTile_meet_iff]
  omega

theorem iUnion_arc (hn : 1 ≤ n) : ⋃ i < n, arc L i = (fun x : ℝ => (x : AddCircle L)) '' Set.Icc 0 n := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, x, ⟨h1, h2⟩, rfl⟩
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact ⟨x, ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], by linarith⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hx⟩ := lineTiles_cover hn x hx
    exact ⟨i, hi, x, hx, rfl⟩

theorem iUnion_arc_ne_univ_iff (hL : 0 < L) : ⋃ i < n, arc L i ≠ Set.univ ↔ (n : ℝ) < L := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simpa [Set.empty_ne_univ] using hL
  have : Fact (0 < L) := ⟨hL⟩
  rw [iUnion_arc hn]
  constructor
  · intro h
    by_contra! hc
    refine h (Set.eq_univ_of_univ_subset ((AddCircle.coe_image_Icc_eq L 0).symm.trans_subset ?_))
    exact Set.image_mono (Set.Icc_subset_Icc_right (by simpa using hc))
  · intro h hu
    obtain ⟨x, hx, e⟩ := hu.symm.subset (Set.mem_univ (((n + L) / 2 : ℝ) : AddCircle L))
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := L) ⟨hx.1, by linarith [hx.2]⟩
      ⟨by linarith, by linarith⟩).1 e
    linarith [hx.2]

theorem path_contact_iff (hL : 0 < L) (hn : 3 ≤ n) :
    (∀ i < n, ∀ j < n, (arc L i ∩ arc L j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1) ↔ (n : ℝ) < L := by
  simp only [arc_meet_iff]
  constructor
  · intro h
    by_contra! hc
    have key : ∃ j < n, 2 ≤ j ∧ ∃ k : ℤ, |((0 : ℕ) : ℝ) - j - k * L| ≤ 1 := by
      simp only [Nat.cast_zero, abs_le]
      by_cases h2 : L ≤ 2
      · have h1 := (div_le_iff₀ hL).1 (Int.le_ceil (1 / L))
        have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (1 / L)) hL
        rw [add_mul, div_mul_cancel₀ _ hL.ne'] at h3
        exact ⟨2, hn, le_rfl, -⌈1 / L⌉, by push_cast; linarith, by push_cast; linarith⟩
      · have h3 : 3 ≤ ⌈L⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith)
        have h4 := Nat.ceil_le.2 hc
        have h5 := Nat.le_ceil L
        have h6 := Nat.ceil_lt_add_one hL.le
        refine ⟨⌈L⌉₊ - 1, by omega, by omega, -1, ?_⟩
        rw [Nat.cast_sub (by omega)]; push_cast
        constructor <;> linarith
    obtain ⟨j, hj, h2, hk⟩ := key
    have := ((h 0 (by omega) j hj).1 hk).2
    omega
  · intro h i hi j hj
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [abs_le]
    constructor
    · rintro ⟨k, h1, h2⟩
      have hk : k = 0 := by
        have h3 : (k : ℝ) < 1 := by by_contra! hc; nlinarith
        have h4 : (-1 : ℝ) < k := by by_contra! hc; nlinarith
        have h3' : k < 1 := by exact_mod_cast h3
        have h4' : -1 < k := by exact_mod_cast h4
        omega
      subst hk
      simp only [Int.cast_zero, zero_mul, sub_zero] at h1 h2
      exact ⟨by exact_mod_cast (by linarith : (i : ℝ) ≤ j + 1), by exact_mod_cast (by linarith : (j : ℝ) ≤ i + 1)⟩
    · rintro ⟨h1, h2⟩
      have h1' : (i : ℝ) ≤ j + 1 := by exact_mod_cast h1
      have h2' : (j : ℝ) ≤ i + 1 := by exact_mod_cast h2
      exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩

theorem path_contact_two :
    (∀ i < 2, ∀ j < 2, (arc (3 / 2) i ∩ arc (3 / 2) j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1) ∧
      ¬ ((2 : ℕ) : ℝ) < 3 / 2 := by
  refine ⟨fun i hi j hj => ⟨fun _ => ⟨by omega, by omega⟩, fun _ => (arc_meet_iff i j).2 ⟨0, ?_⟩⟩, by norm_num⟩
  interval_cases i <;> interval_cases j <;> norm_num

end Cascade.Contact.Tilings.Circle
