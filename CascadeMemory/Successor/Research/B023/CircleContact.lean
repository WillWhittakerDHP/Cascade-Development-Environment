import Mathlib

/-!
# B023 Target D: the order of a listing does not determine contact (circle versus line)

Tiles `T i = [i, i+1]` for `i < n` in `ℝ`, and their images in the circle `ℝ / nℤ`
(`AddCircle (n : ℝ)`). Both tilings come from the *same* list of lifted tiles, listed by
the same strictly increasing left endpoints `0, 1, …, n-1`. Contact of closed tiles is
intersection.

* On the line, tiles `i, j` meet iff `i ≤ j + 1 ∧ j ≤ i + 1`; in particular first and last
  (`0` and `n-1`) do not meet when `n ≥ 3`.
* On the circle, first and last tiles meet (at the image of `0 = n`).
* Both families cover their space (`[0, n]`, resp. the whole circle).

A discrete stand-in (path versus cycle adjacency on `Fin n`) is included for comparison.
-/

namespace Research.B023.CircleContact

/-- The `i`-th closed unit tile on the line. -/
def lineTile (i : ℕ) : Set ℝ := Set.Icc (i : ℝ) (i + 1)

/-- The `i`-th tile on the circle of length `n`: the image of the `i`-th line tile. -/
def circleTile (n i : ℕ) : Set (AddCircle (n : ℝ)) := (fun x : ℝ => (x : AddCircle (n : ℝ))) '' lineTile i

/-- The listing data agree: left endpoints are `i` in both, strictly increasing. -/
theorem leftEndpoint_strictMono : StrictMono (fun i : ℕ => (i : ℝ)) :=
  fun a b h => show (a : ℝ) < b by exact_mod_cast h

theorem left_mem_lineTile (i : ℕ) : (i : ℝ) ∈ lineTile i := ⟨le_rfl, by linarith⟩

/-- Contact on the line is exactly the path adjacency of indices. -/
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

/-- **D, line half.** For `n ≥ 3` the first and last line tiles do not meet. -/
theorem line_first_last_disjoint {n : ℕ} (hn : 3 ≤ n) :
    lineTile 0 ∩ lineTile (n - 1) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, lineTile_meet_iff]
  omega

/-- **D, circle half.** For `n ≥ 1` the first and last circle tiles meet (at `0 = n`). -/
theorem circle_first_last_meet {n : ℕ} (hn : 1 ≤ n) :
    (circleTile n 0 ∩ circleTile n (n - 1)).Nonempty := by
  refine ⟨((0 : ℝ) : AddCircle (n : ℝ)), ⟨0, ⟨by simp, by simp⟩, rfl⟩, ⟨(n : ℝ), ?_, ?_⟩⟩
  · simp only [lineTile, Set.mem_Icc]
    rw [Nat.cast_sub hn]
    constructor <;> simp
  · simp only
    rw [AddCircle.coe_period]
    simp

/-- **D.** The combined statement: same listing, different contact of first and last tile. -/
theorem order_does_not_determine_contact {n : ℕ} (hn : 3 ≤ n) :
    (lineTile 0 ∩ lineTile (n - 1) = ∅) ∧ (circleTile n 0 ∩ circleTile n (n - 1)).Nonempty :=
  ⟨line_first_last_disjoint hn, circle_first_last_meet (by omega)⟩

/-- Consecutive tiles meet on the line (and hence on the circle). -/
theorem lineTile_succ_meet (i : ℕ) : (lineTile i ∩ lineTile (i + 1)).Nonempty :=
  (lineTile_meet_iff _ _).2 ⟨by omega, by omega⟩

theorem circleTile_succ_meet (n i : ℕ) : (circleTile n i ∩ circleTile n (i + 1)).Nonempty := by
  obtain ⟨x, h1, h2⟩ := lineTile_succ_meet i
  exact ⟨_, ⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩

/-- The line tiles with `i < n` cover `[0, n]`. -/
theorem lineTiles_cover {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) n) :
    ∃ i < n, x ∈ lineTile i := by
  obtain ⟨h0, hn'⟩ := hx
  by_cases hxn : x < n
  · refine ⟨⌊x⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
    exact (Nat.floor_lt h0).2 hxn
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hn]; push_cast; linarith
    · rw [Nat.cast_sub hn]; push_cast; linarith

/-- The circle tiles with `i < n` cover the circle. -/
theorem circleTiles_cover {n : ℕ} (hn : 1 ≤ n) (z : AddCircle (n : ℝ)) :
    ∃ i < n, z ∈ circleTile n i := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  set y := toIcoMod hp 0 x with hy
  have hmem : y ∈ Set.Ico (0 : ℝ) (0 + n) := toIcoMod_mem_Ico hp 0 x
  obtain ⟨i, hi, hyi⟩ := lineTiles_cover hn y ⟨hmem.1, by linarith [hmem.2]⟩
  refine ⟨i, hi, y, hyi, ?_⟩
  show ((y : ℝ) : AddCircle (n : ℝ)) = (x : AddCircle (n : ℝ))
  rw [hy, ← self_sub_toIcoDiv_zsmul hp 0 x]
  rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

/-- Away from the last tile, circle contact agrees with line contact: if neither tile is the
last (`i + 1 < n`, `j + 1 < n`) they meet on the circle iff they meet on the line. So the
only discrepancy between the two contacts involves the wrap at the last tile. -/
theorem circle_meet_iff_line_of_not_last {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) :
    (circleTile n i ∩ circleTile n j).Nonempty ↔ (lineTile i ∩ lineTile j).Nonempty := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : Fact ((0 : ℝ) < n) := ⟨hp⟩
  have hi' : (i : ℝ) + 1 < n := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 < n := by exact_mod_cast hj
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have hx0 : x ∈ Set.Ico (0 : ℝ) (0 + n) :=
      ⟨le_trans (Nat.cast_nonneg i) hx.1, by linarith [hx.2]⟩
    have hy0 : y ∈ Set.Ico (0 : ℝ) (0 + n) :=
      ⟨le_trans (Nat.cast_nonneg j) hy.1, by linarith [hy.2]⟩
    have : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy0 hx0).1 hxy
    subst this
    exact ⟨y, hx, hy⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨_, ⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩

/-- Example: on the circle of length 4, tiles 0 and 2 do not meet (circle contact is not
trivial; it is cyclic adjacency here, not "everything touches"). -/
example : ¬ (circleTile 4 0 ∩ circleTile 4 2).Nonempty := by
  rw [circle_meet_iff_line_of_not_last (by norm_num) (by norm_num), lineTile_meet_iff]
  omega

/-! ## Discrete stand-in -/

/-- Path adjacency on indices `Fin n` (reflexive). -/
def pathAdj {n : ℕ} (i j : Fin n) : Prop := (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1

/-- Cycle adjacency on indices `Fin n` (reflexive): path adjacency plus the wrap edge. -/
def cycAdj {n : ℕ} (i j : Fin n) : Prop :=
  pathAdj i j ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = n - 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = n - 1)

theorem discrete_first_last {n : ℕ} (hn : 3 ≤ n) :
    ¬ pathAdj (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∧
      cycAdj (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by
  refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have := h.2; simp at this; omega

/-- The discrete path adjacency is exactly line contact of the tiles. -/
theorem pathAdj_iff_line {n : ℕ} (i j : Fin n) :
    pathAdj i j ↔ (lineTile i ∩ lineTile j).Nonempty :=
  (lineTile_meet_iff _ _).symm

end Research.B023.CircleContact
