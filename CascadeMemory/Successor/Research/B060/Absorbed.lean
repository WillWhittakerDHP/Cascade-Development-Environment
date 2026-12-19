import Research.B060.Withdrawal
import Research.B060.Direction

/-!
# B060, item 4: an absorbed branch breaks the one-blocker-set hypothesis

Tree: path `L – M – R` with a branch `X` hanging off `M`.
* `L : Bool`, `lo = false`; `R : Bool`, `ro = true`; `M : Fin 3` with `a = 0`, `b = 1`, `c = 2`;
  `X : Fin m` (witnesses `x_j = j`); reports `Fin m` (`ρ_j = j`).
* `L–M` (blocker `∅`): `lo` reaches `a` and `c`, not `b`; `L = true` reaches everything.
* `M–R` (blocker `∅`): `ro` is reached from `b` and `c`, not from `a`; `R = false` from all.
* `M–X`: `(c, x_j)` has the single blocker `{ρ_j}`; `(a, x)`, `(b, x)` are free.

Every edge of the tree has one blocker set. Projecting `X` away gives a path whose `L–M`
table is available at `(lo, c)` iff `∃ j, ρ_j ∈ W`: a DNF, not of the form `B ⊆ W`.
-/

namespace Research.B060.Absorbed

open Finset Research.B060

variable {m : ℕ}

def tLM (l : Bool) (x : Fin 3) : Prop := l = true ∨ x ≠ 1
def tMR (x : Fin 3) (r : Bool) : Prop := r = false ∨ x ≠ 0
/-- The single blocker set of the `M–X` edge. -/
def mxB (x : Fin 3) (w : Fin m) : Finset (Fin m) := if x = 2 then {w} else ∅

/-- A whole of the tree under `W` (all three edges available). -/
def TreeWhole (W : Finset (Fin m)) (l : Bool) (x : Fin 3) (r : Bool) (w : Fin m) : Prop :=
  tLM l x ∧ tMR x r ∧ mxB x w ⊆ W

def TreeAvail (W : Finset (Fin m)) : Prop := ∃ x w, TreeWhole W false x true w

/-- The absorbed `L–M` table of the projected path: `X` eliminated into the transition. -/
def AbsLM (W : Finset (Fin m)) (l : Bool) (x : Fin 3) : Prop :=
  tLM l x ∧ ∃ w : Fin m, mxB x w ⊆ W

def PathAvail (W : Finset (Fin m)) : Prop := ∃ x, AbsLM W false x ∧ tMR x true

/-- Projection of wholes: a tree whole restricted to `L, M, R` is exactly a whole of the
absorbed path. -/
theorem project_whole (W : Finset (Fin m)) (l : Bool) (x : Fin 3) (r : Bool) :
    (∃ w, TreeWhole W l x r w) ↔ AbsLM W l x ∧ tMR x r := by
  unfold TreeWhole AbsLM
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨⟨h1, w, h3⟩, h2⟩
  · rintro ⟨⟨h1, w, h3⟩, h2⟩; exact ⟨w, h1, h2, h3⟩

theorem project_avail (W : Finset (Fin m)) : TreeAvail W ↔ PathAvail W :=
  exists_congr fun x => project_whole W false x true

/-- The absorbed transition `(lo, c)` is available iff some `ρ_j` is withdrawn (a DNF). -/
theorem absLM_lo_c (W : Finset (Fin m)) : AbsLM W false 2 ↔ ∃ j, j ∈ W := by
  simp [AbsLM, tLM, mxB]

/-- For `m ≥ 2`, no single blocker set describes the absorbed transition `(lo, c)`. -/
theorem absLM_not_single_blocker (hm : 2 ≤ m) :
    ¬ ∃ B : Finset (Fin m), ∀ W, AbsLM W false 2 ↔ B ⊆ W := by
  rintro ⟨B, hB⟩
  have h0 : ¬ B ⊆ ∅ := fun h => by
    obtain ⟨j, hj⟩ := (absLM_lo_c ∅).1 ((hB ∅).2 h); simp at hj
  obtain ⟨b, hb⟩ := nonempty_of_ne_empty (fun h => h0 (h ▸ subset_rfl))
  let j : Fin m := if (b : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ b := by
    intro h
    by_cases hb0 : (b : ℕ) = 0
    · have : (j : ℕ) = 1 := by simp [j, hb0]
      rw [h] at this; omega
    · have : (j : ℕ) = 0 := by simp [j, hb0]
      rw [h] at this; exact hb0 this
  have := (hB {j}).1 ((absLM_lo_c {j}).2 ⟨j, mem_singleton_self j⟩) hb
  exact hj (mem_singleton.1 this).symm

theorem pathAvail_iff (W : Finset (Fin m)) : PathAvail W ↔ ∃ j, j ∈ W := by
  constructor
  · rintro ⟨x, ⟨h1, w, h3⟩, h2⟩
    fin_cases x
    · simp [tMR] at h2
    · simp [tLM] at h1
    · simp [mxB] at h3; exact ⟨w, h3⟩
  · rintro ⟨j, hj⟩
    exact ⟨2, ⟨by simp [tLM], j, by simp [mxB, hj]⟩, by simp [tMR]⟩

/-- Path-level H1: under `∅` some whole of the absorbed path starts at `lo`. -/
theorem path_H1 (hm : 0 < m) : ∃ x r, AbsLM (m := m) ∅ false x ∧ tMR x r :=
  ⟨0, false, ⟨by simp [tLM], ⟨0, hm⟩, by simp [mxB]⟩, by simp [tMR]⟩
/-- Path-level H2: under `∅` some whole of the absorbed path ends at `ro`. -/
theorem path_H2 (hm : 0 < m) : ∃ l x, AbsLM (m := m) ∅ l x ∧ tMR x true :=
  ⟨true, 1, ⟨by simp [tLM], ⟨0, hm⟩, by simp [mxB]⟩, by simp [tMR]⟩
theorem path_H3 : ¬ PathAvail (m := m) ∅ := by simp [pathAvail_iff]

theorem tree_H1 (hm : 0 < m) : ∃ x r w, TreeWhole (m := m) ∅ false x r w :=
  ⟨0, false, ⟨0, hm⟩, by simp [tLM], by simp [tMR], by simp [mxB]⟩
theorem tree_H2 (hm : 0 < m) : ∃ l x w, TreeWhole (m := m) ∅ l x true w :=
  ⟨true, 1, ⟨0, hm⟩, by simp [tLM], by simp [tMR], by simp [mxB]⟩
theorem tree_H3 : ¬ TreeAvail (m := m) ∅ := by rw [project_avail]; exact path_H3

/-! ## Minimal withdrawals of "some report withdrawn" -/

/-! "`W` withdraws at least one report" is `W.Nonempty` (Mathlib's `Finset.Nonempty`). -/

theorem minimal_nonempty_iff {W : Finset (Fin m)} : Minimal Finset.Nonempty W ↔ ∃ j, W = {j} := by
  constructor
  · rintro ⟨⟨j, hj⟩, hmin⟩
    exact ⟨j, subset_antisymm (hmin ⟨j, mem_singleton_self j⟩ (singleton_subset_iff.2 hj))
      (singleton_subset_iff.2 hj)⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, mem_singleton_self j⟩, fun W' hW' hsub => ?_⟩
    obtain ⟨i, hi⟩ := hW'
    have : i = j := mem_singleton.1 (hsub hi)
    subst this
    exact singleton_subset_iff.2 hi

theorem minimal_nonempty_set :
    {W : Finset (Fin m) | Minimal Finset.Nonempty W} =
      (((univ : Finset (Fin m)).map ⟨fun j => ({j} : Finset (Fin m)), singleton_injective⟩ :
        Finset (Finset (Fin m))) : Set (Finset (Fin m))) := by
  ext W
  simp [minimal_nonempty_iff, eq_comm]

theorem minimal_nonempty_encard : {W : Finset (Fin m) | Minimal Finset.Nonempty W}.encard = m := by
  rw [minimal_nonempty_set, Set.encard_coe_eq_coe_finsetCard, card_map, card_univ, Fintype.card_fin]

lemma pathAvail_eq : (PathAvail : Finset (Fin m) → Prop) = Finset.Nonempty :=
  funext fun W => propext (pathAvail_iff W)

/-- The absorbed path (internal layer `{a, b, c}`, `k = 3`) has exactly the `m` singleton
minimal withdrawals. -/
theorem path_minimal_iff {W : Finset (Fin m)} : Minimal PathAvail W ↔ ∃ j, W = {j} := by
  rw [pathAvail_eq]; exact minimal_nonempty_iff

theorem path_minimal_encard : {W : Finset (Fin m) | Minimal PathAvail W}.encard = m := by
  rw [pathAvail_eq]; exact minimal_nonempty_encard

theorem tree_minimal_encard : {W : Finset (Fin m) | Minimal TreeAvail W}.encard = m := by
  have : (TreeAvail : Finset (Fin m) → Prop) = PathAvail :=
    funext fun W => propext (project_avail W)
  rw [this]; exact path_minimal_encard

/-- **The bound fails for the absorbed description**: `m > M 2 3 = 3` for `m ≥ 4`. -/
theorem path_exceeds_bound (hm : 4 ≤ m) :
    ((M 2 3 : ℕ) : ℕ∞) < {W : Finset (Fin m) | Minimal PathAvail W}.encard := by
  rw [path_minimal_encard, show M 2 3 = 3 by decide]
  exact_mod_cast (by omega : 3 < m)

/-- Consequently the absorbed path is not any one-blocker-set layered structure with
internal layer of size `≤ 3` satisfying H1–H3 (by the general bound). -/
theorem no_layered_representation (hm : 4 ≤ m) :
    ¬ ∃ S : Layered 2 (Fin m), S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 3 ∧
      ∀ W, S.Avail W ↔ PathAvail W := by
  rintro ⟨S, h1, h2, h3, hk, hS⟩
  have hb := S.minimal_encard_le 3 h1 h2 h3 hk
  have heq : S.Avail = PathAvail := funext fun W => propext (hS W)
  rw [heq] at hb
  exact absurd hb (not_le.2 (path_exceeds_bound hm))

/-! ## Keeping `X` inside `M`'s value: a one-blocker-set structure with `k = m + 2` -/

abbrev U (m : ℕ) := Bool ⊕ Fin m

/-- Merged path: middle values `a = inl false`, `b = inl true`, `(c, x_j) = inr j`.
All layers use the type `U m`; at the two valve layers only `inl _` values have possible
transitions. -/
abbrev merged (m : ℕ) : Layered 2 (Fin m) where
  V := fun _ => U m
  poss := fun i x y =>
    if (i : ℕ) = 0 then ((x = .inl false ∨ x = .inl true) ∧ (x = .inl true ∨ y ≠ .inl true))
    else ((y = .inl false ∨ y = .inl true) ∧ (y = .inl false ∨ x ≠ .inl false))
  B := fun i _ y => if (i : ℕ) = 0 then (match y with | .inr j => {j} | .inl _ => ∅) else ∅
  lo := .inl false
  ro := .inl true

theorem merged_avail_iff (W : Finset (Fin m)) : (merged m).Avail W ↔ ∃ j, j ∈ W := by
  constructor
  · rintro ⟨p, hp, h0, h2⟩
    have e0 := hp 0
    have e1 := hp 1
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at e0 e1
    have h0' : p 0 = .inl false := h0
    have h2' : p 2 = .inl true := h2
    rw [h0'] at e0
    rw [h2'] at e1
    rcases hq : p 1 with b | j
    · rw [hq] at e0 e1
      cases b <;> simp_all
    · rw [hq] at e0
      exact ⟨j, by simpa using e0.2⟩
  · rintro ⟨j, hj⟩
    refine ⟨fun l => if (l : ℕ) = 0 then .inl false else if (l : ℕ) = 1 then .inr j
      else .inl true, ?_, rfl, rfl⟩
    intro i
    fin_cases i <;> simp [hj]

theorem merged_H1 : (merged m).H1 :=
  ⟨fun _ => .inl false, fun i => by fin_cases i <;> simp, rfl⟩
theorem merged_H2 : (merged m).H2 :=
  ⟨fun _ => .inl true, fun i => by fin_cases i <;> simp, rfl⟩
theorem merged_H3 : ¬ (merged m).Avail ∅ := by simp [merged_avail_iff]

theorem merged_card : (merged m).InternalCardLe (m + 2) := by
  intro l _ _
  show Fintype.card (U m) ≤ m + 2
  simp [Fintype.card_sum]; omega

theorem merged_minimal_encard : {W : Finset (Fin m) | Minimal (merged m).Avail W}.encard = m := by
  have : (merged m).Avail = Finset.Nonempty := funext fun W => propext (merged_avail_iff W)
  rw [this]; exact minimal_nonempty_encard

theorem M_two_eq (k : ℕ) : M 2 k = 2 + (k - 2) := by simp [M, sum_range_succ]

/-- The merged description obeys the general bound: `m ≤ M 2 (m + 2) = m + 2`. -/
theorem merged_obeys_bound :
    {W : Finset (Fin m) | Minimal (merged m).Avail W}.encard ≤ M 2 (m + 2) ∧
      M 2 (m + 2) = m + 2 :=
  ⟨(merged m).minimal_encard_le (m + 2) merged_H1 merged_H2 merged_H3 merged_card,
    by rw [M_two_eq]; omega⟩

/-! ## Lengthening instead of widening: a tight one-blocker description -/

/-- The all-up binary chain of length `m` (`Direction.chain m (fun _ => true)`, report `r_j`
blocking link `j`'s change) is a one-blocker-set description with internal layers of size `2`
satisfying H1–H3, whose availability is exactly that of the absorbed path under `ρ_j ↔ r_j`,
and whose `m` minimal withdrawals meet `M m 2 = m` with equality. -/
theorem lengthened_representation (m : ℕ) :
    (Direction.chain m fun _ => true).H1 ∧ (Direction.chain m fun _ => true).H2 ∧
      ¬ (Direction.chain m fun _ => true).Avail ∅ ∧
      (Direction.chain m fun _ => true).InternalCardLe 2 ∧
      (∀ W : Finset (Fin m), (Direction.chain m fun _ => true).Avail W ↔ PathAvail W) ∧
      {W : Finset (Fin m) | Minimal (Direction.chain m fun _ => true).Avail W}.encard = M m 2 ∧
      M m 2 = m := by
  have hav : ∀ W : Finset (Fin m), (Direction.chain m fun _ => true).Avail W ↔ Finset.Nonempty W := by
    intro W; rw [Direction.avail_iff]; simp [Finset.Nonempty]
  refine ⟨⟨fun _ => false, fun i => (Direction.table_empty _ i false false).2 rfl, rfl⟩,
    ⟨fun _ => true, fun i => (Direction.table_empty _ i true true).2 rfl, rfl⟩,
    fun h => by obtain ⟨j, hj⟩ := (hav ∅).1 h; simp at hj, ?_,
    fun W => (hav W).trans (pathAvail_iff W).symm, ?_, M_two m⟩
  · intro l _ _
    show Fintype.card Bool ≤ 2
    simp
  · have : (Direction.chain m fun _ => true).Avail = Finset.Nonempty := funext fun W => propext (hav W)
    rw [this, minimal_nonempty_encard, M_two]

end Research.B060.Absorbed
