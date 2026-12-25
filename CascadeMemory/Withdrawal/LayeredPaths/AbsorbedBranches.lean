import CascadeMemory.Withdrawal.LayeredPaths.MinimalWithdrawals
import CascadeMemory.Withdrawal.LayeredPaths.Messages

/-!
# An absorbed branch breaks the one-blocker-set hypothesis

Tree: path `L – M – R` with a branch `X` hanging off `M`.
* `L : Bool`, `lo = false`; `R : Bool`, `ro = true`; `M : Fin 3` with `a = 0`, `b = 1`, `c = 2`;
  `X : Fin m` (witnesses `x_j = j`); reports `Fin m` (`ρ_j = j`).
* `L–M` (blocker `∅`): `lo` reaches `a` and `c`, not `b`; `L = true` reaches everything.
* `M–R` (blocker `∅`): `ro` is reached from `b` and `c`, not from `a`; `R = false` from all.
* `M–X`: `(c, x_j)` has the single blocker `{ρ_j}`; `(a, x)`, `(b, x)` are free.

Every edge of the tree has one blocker set. Projecting `X` away gives a path whose `L–M` table is available at `(lo, c)`
iff `∃ j, ρ_j ∈ W`: a DNF, for `m ≥ 2` not of the form `B ⊆ W`. The path has `m` minimal withdrawals
(`path_minimal_encard`), more than `M 2 3 = 3` for `m ≥ 4`, so it is then no layered path with one blocker set per
transition, internal layer of at most `3` values and H1–H3 (`no_layered_representation`). It has such descriptions with
a wider internal layer (`merged`) and with more links (`lengthened_representation`).
-/

namespace Cascade.Withdrawal.LayeredPaths.AbsorbedBranches

open Finset LayeredPaths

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

theorem project_whole (W : Finset (Fin m)) (l : Bool) (x : Fin 3) (r : Bool) :
    (∃ w, TreeWhole W l x r w) ↔ AbsLM W l x ∧ tMR x r := by
  unfold TreeWhole AbsLM
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨⟨h1, w, h3⟩, h2⟩
  · rintro ⟨⟨h1, w, h3⟩, h2⟩; exact ⟨w, h1, h2, h3⟩

theorem project_avail (W : Finset (Fin m)) : TreeAvail W ↔ PathAvail W :=
  exists_congr fun x => project_whole W false x true

theorem absLM_lo_c (W : Finset (Fin m)) : AbsLM W false 2 ↔ ∃ j, j ∈ W := by
  simp [AbsLM, tLM, mxB]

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

theorem path_H1 (hm : 0 < m) : ∃ x r, AbsLM (m := m) ∅ false x ∧ tMR x r :=
  ⟨0, false, ⟨by simp [tLM], ⟨0, hm⟩, by simp [mxB]⟩, by simp [tMR]⟩
theorem path_H2 (hm : 0 < m) : ∃ l x, AbsLM (m := m) ∅ l x ∧ tMR x «true» :=
  ⟨true, 1, ⟨by simp [tLM], ⟨0, hm⟩, by simp [mxB]⟩, by simp [tMR]⟩
theorem path_H3 : ¬ PathAvail (m := m) ∅ := by simp [pathAvail_iff]

theorem tree_H1 (hm : 0 < m) : ∃ x r w, TreeWhole (m := m) ∅ false x r w :=
  ⟨0, false, ⟨0, hm⟩, by simp [tLM], by simp [tMR], by simp [mxB]⟩
theorem tree_H2 (hm : 0 < m) : ∃ l x w, TreeWhole (m := m) ∅ l x true w :=
  ⟨true, 1, ⟨0, hm⟩, by simp [tLM], by simp [tMR], by simp [mxB]⟩
theorem tree_H3 : ¬ TreeAvail (m := m) ∅ := by rw [project_avail]; exact path_H3

/-! ## Minimal withdrawals of "some report withdrawn" -/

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

theorem path_minimal_encard : {W : Finset (Fin m) | Minimal PathAvail W}.encard = m := by
  rw [pathAvail_eq]; exact minimal_nonempty_encard

theorem tree_minimal_encard : {W : Finset (Fin m) | Minimal TreeAvail W}.encard = m := by
  have : (TreeAvail : Finset (Fin m) → Prop) = PathAvail :=
    funext fun W => propext (project_avail W)
  rw [this]; exact path_minimal_encard

theorem path_exceeds_bound (hm : 4 ≤ m) :
    ((M 2 3 : ℕ) : ℕ∞) < {W : Finset (Fin m) | Minimal PathAvail W}.encard := by
  rw [path_minimal_encard, show M 2 3 = 3 by decide]
  exact_mod_cast (by omega : 3 < m)

theorem no_layered_representation (hm : 4 ≤ m) :
    ¬ ∃ S : Layered 2 (Fin m), S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 3 ∧
      ∀ W, S.Avail W ↔ PathAvail W := by
  rintro ⟨S, h1, h2, h3, hk, hS⟩
  have hb := S.minimal_encard_le 3 h1 h2 h3 hk
  have heq : S.Avail = PathAvail := funext fun W => propext (hS W)
  rw [heq] at hb
  exact absurd hb (not_le.2 (path_exceeds_bound hm))

/-! ## Keeping `X` inside `M`'s value: a one-blocker-set structure with `k = m + 2` -/

/-- Merged path: middle values `a = inl false`, `b = inl true`, `(c, x_j) = inr j`.
All layers use the type `Bool ⊕ Fin m`; at the two valve layers only `inl _` values have possible
transitions. -/
abbrev merged (m : ℕ) : Layered 2 (Fin m) where
  V := fun _ => Bool ⊕ Fin m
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
    have h0' : p 0 = .inl «false» := h0
    have h2' : p 2 = .inl «true» := h2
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
  show Fintype.card (Bool ⊕ Fin m) ≤ m + 2
  simp [Fintype.card_sum]; omega

theorem M_two_eq (k : ℕ) : M 2 k = 2 + (k - 2) := by simp [M, sum_range_succ]

/-! ## A description with `m` links and internal layers of two values

The chain `Messages.chain m (fun _ => true)`, whose report `j` blocks the change at link `j`, is available exactly when
the absorbed path is, report `j` standing for `ρ_j`, and its `m` minimal withdrawals attain `M m 2 = m`. -/

theorem lengthened_representation (m : ℕ) :
    (Messages.chain m fun _ => true).H1 ∧ (Messages.chain m fun _ => true).H2 ∧
      ¬ (Messages.chain m fun _ => true).Avail ∅ ∧
      (Messages.chain m fun _ => true).InternalCardLe 2 ∧
      (∀ W : Finset (Fin m), (Messages.chain m fun _ => true).Avail W ↔ PathAvail W) ∧
      {W : Finset (Fin m) | Minimal (Messages.chain m fun _ => true).Avail W}.encard = M m 2 ∧
      M m 2 = m := by
  have hav : ∀ W : Finset (Fin m), (Messages.chain m fun _ => true).Avail W ↔ Finset.Nonempty W := by
    intro W; rw [Messages.avail_iff]; simp [Finset.Nonempty]
  refine ⟨⟨fun _ => false, fun i => (Messages.table_empty _ i false false).2 rfl, rfl⟩,
    ⟨fun _ => true, fun i => (Messages.table_empty _ i true true).2 rfl, rfl⟩,
    fun h => by obtain ⟨j, hj⟩ := (hav ∅).1 h; simp at hj, ?_,
    fun W => (hav W).trans (pathAvail_iff W).symm, ?_, M_two m⟩
  · intro l _ _
    show Fintype.card Bool ≤ 2
    simp
  · have : (Messages.chain m fun _ => true).Avail = Finset.Nonempty := funext fun W => propext (hav W)
    rw [this, minimal_nonempty_encard, M_two]

end Cascade.Withdrawal.LayeredPaths.AbsorbedBranches
