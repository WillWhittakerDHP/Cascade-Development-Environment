import Mathlib

/-!
# Coarsest sufficient partition (B053, item 2)

`X`: selectors (finite where needed); `Mv`: moves; `H m`: the selectors move `m` handles.
A partition of `X` (a `Setoid X`) is *sufficient* iff every block lies inside some `H m`.
Under the hypothesis that every selector is handled by some move, a coarsest sufficient
partition exists iff any two moves with overlapping handled sets are jointly dominated by a
third move.
-/

namespace CoarsestSufficientPartition

section General

variable {X Mv : Type*} (H : Mv → Set X)

/-- Every block `{y | s x y}` is handled by a single move. -/
def Sufficient (s : Setoid X) : Prop := ∀ x, ∃ m, {y | s x y} ⊆ H m

/-- `s` is sufficient and every sufficient partition refines it. -/
def IsCoarsestSufficient (s : Setoid X) : Prop :=
  Sufficient H s ∧ ∀ t, Sufficient H t → t ≤ s

/-- Moves with intersecting handled sets are jointly dominated by a third move. -/
def UnionClosed : Prop :=
  ∀ m m', (H m ∩ H m').Nonempty → ∃ m'', H m ∪ H m' ⊆ H m''

/-- A set of selectors is handled iff some single move handles all of it (down-closure). -/
def Handled (A : Set X) : Prop := ∃ m, A ⊆ H m

/-- The move condition is the same as: the down-closed family of handled sets is closed
under unions of intersecting members. -/
theorem unionClosed_iff :
    UnionClosed H ↔ ∀ A B, Handled H A → Handled H B → (A ∩ B).Nonempty → Handled H (A ∪ B) := by
  constructor
  · rintro h A B ⟨m, hm⟩ ⟨m', hm'⟩ ⟨z, hzA, hzB⟩
    obtain ⟨m'', h''⟩ := h m m' ⟨z, hm hzA, hm' hzB⟩
    exact ⟨m'', Set.union_subset_union hm hm' |>.trans h''⟩
  · intro h m m' hne
    exact h (H m) (H m') ⟨m, le_rfl⟩ ⟨m', le_rfl⟩ hne

/-- Partition with one block `A` and singletons elsewhere. -/
def blockSetoid (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

theorem blockSetoid_sufficient (hsing : ∀ x, ∃ m, x ∈ H m) {A : Set X} {m : Mv}
    (hA : A ⊆ H m) : Sufficient H (blockSetoid A) := by
  intro x
  by_cases hx : x ∈ A
  · refine ⟨m, fun y hy => ?_⟩
    change x = y ∨ (x ∈ A ∧ y ∈ A) at hy
    rcases hy with rfl | ⟨_, hy⟩
    · exact hA hx
    · exact hA hy
  · obtain ⟨m', hm'⟩ := hsing x
    refine ⟨m', fun y hy => ?_⟩
    change x = y ∨ (x ∈ A ∧ y ∈ A) at hy
    rcases hy with rfl | ⟨hx', _⟩
    · exact hm'
    · exact absurd hx' hx

/-- "Share a move" relation; an equivalence relation under `UnionClosed`. -/
def shareSetoid (hsing : ∀ x, ∃ m, x ∈ H m) (hU : UnionClosed H) : Setoid X where
  r x y := ∃ m, x ∈ H m ∧ y ∈ H m
  iseqv := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hsing x
      exact ⟨m, hm, hm⟩
    · rintro x y ⟨m, hx, hy⟩
      exact ⟨m, hy, hx⟩
    · rintro x y z ⟨m, hx, hy⟩ ⟨m', hy', hz⟩
      obtain ⟨m'', h''⟩ := hU m m' ⟨y, hy, hy'⟩
      exact ⟨m'', h'' (Or.inl hx), h'' (Or.inr hz)⟩

/-- Under `UnionClosed` and finiteness, among the moves handling `x` there is one whose
handled set contains all the others'. -/
theorem exists_greatest_move [Finite X] (hU : UnionClosed H) (x : X) (hx : ∃ m, x ∈ H m) :
    ∃ m, x ∈ H m ∧ ∀ m', x ∈ H m' → H m' ⊆ H m := by
  let T := {A : Set X // ∃ m, x ∈ H m ∧ H m = A}
  have : Nonempty T := by
    obtain ⟨m, hm⟩ := hx
    exact ⟨⟨H m, m, hm, rfl⟩⟩
  obtain ⟨⟨A, m, hxm, rfl⟩, hmax⟩ := Finite.exists_max (fun A : T => A.1.ncard)
  refine ⟨m, hxm, fun m' hxm' => ?_⟩
  obtain ⟨m'', h''⟩ := hU m m' ⟨x, hxm, hxm'⟩
  have hle : (H m'').ncard ≤ (H m).ncard := hmax ⟨H m'', m'', h'' (Or.inl hxm), rfl⟩
  have heq : H m = H m'' :=
    Set.eq_of_subset_of_ncard_le (Set.subset_union_left.trans h'') hle (Set.toFinite _)
  rw [heq]
  exact Set.subset_union_right.trans h''

/-- Main theorem: with every selector handled and `X` finite, a coarsest sufficient partition
exists iff `UnionClosed H`. -/
theorem exists_coarsest_iff [Finite X] (hsing : ∀ x, ∃ m, x ∈ H m) :
    (∃ s, IsCoarsestSufficient H s) ↔ UnionClosed H := by
  constructor
  · rintro ⟨s, hs, hmax⟩ m m' ⟨z, hzm, hzm'⟩
    have hle : ∀ n, z ∈ H n → ∀ x ∈ H n, s z x := fun n hz x hx =>
      hmax _ (blockSetoid_sufficient H hsing (le_refl (H n))) (Or.inr ⟨hz, hx⟩)
    obtain ⟨m'', hm''⟩ := hs z
    refine ⟨m'', ?_⟩
    rintro x (hx | hx)
    · exact hm'' (hle m hzm x hx)
    · exact hm'' (hle m' hzm' x hx)
  · intro hU
    refine ⟨shareSetoid H hsing hU, ?_, ?_⟩
    · intro x
      obtain ⟨m, hxm, hgr⟩ := exists_greatest_move H hU x (hsing x)
      refine ⟨m, fun y hy => ?_⟩
      obtain ⟨n, hxn, hyn⟩ := hy
      exact hgr n hxn hyn
    · intro t ht x y hxy
      obtain ⟨m, hm⟩ := ht x
      exact ⟨m, hm (t.refl x), hm hxy⟩

/-- The forward direction needs no finiteness. -/
theorem unionClosed_of_exists_coarsest (hsing : ∀ x, ∃ m, x ∈ H m)
    (h : ∃ s, IsCoarsestSufficient H s) : UnionClosed H := by
  obtain ⟨s, hs, hmax⟩ := h
  rintro m m' ⟨z, hzm, hzm'⟩
  have hle : ∀ n, z ∈ H n → ∀ x ∈ H n, s z x := fun n hz x hx =>
    hmax _ (blockSetoid_sufficient H hsing (le_refl (H n))) (Or.inr ⟨hz, hx⟩)
  obtain ⟨m'', hm''⟩ := hs z
  refine ⟨m'', ?_⟩
  rintro x (hx | hx)
  · exact hm'' (hle m hzm x hx)
  · exact hm'' (hle m' hzm' x hx)

end General

/-! ## Counterexample: three selectors, moves = the three 2-element subsets

Selectors `0, 1, 2` stand for `A, B, C`; move `i` handles `{i}ᶜ`
(move 0 = {B,C}, move 1 = {A,C}, move 2 = {A,B}). -/

namespace Triangle

/-- Move `i` handles every selector except `i`. -/
def H : Fin 3 → Set (Fin 3) := fun i => {i}ᶜ

theorem hsing : ∀ x, ∃ m, x ∈ H m := by
  intro x; fin_cases x
  · exact ⟨1, by simp [H]⟩
  · exact ⟨0, by simp [H]⟩
  · exact ⟨0, by simp [H]⟩

/-- Every pair of selectors shares a move. -/
theorem pairs_share : ∀ x y : Fin 3, ∃ m, x ∈ H m ∧ y ∈ H m := by
  simp only [H, Set.mem_compl_iff, Set.mem_singleton_iff]
  decide

/-- No move handles all three selectors. -/
theorem no_move_all : ¬ ∃ m, (Set.univ : Set (Fin 3)) ⊆ H m := by
  rintro ⟨m, hm⟩
  exact hm (Set.mem_univ m) rfl

/-- `AB|C`. -/
def sAB : Setoid (Fin 3) := Setoid.ker (fun x : Fin 3 => decide (x = 2))
/-- `AC|B`. -/
def sAC : Setoid (Fin 3) := Setoid.ker (fun x : Fin 3 => decide (x = 1))

theorem sAB_sufficient : Sufficient H sAB := by
  intro x
  fin_cases x
  · exact ⟨2, fun y hy => by
      change decide ((0 : Fin 3) = 2) = decide (y = 2) at hy
      fin_cases y <;> simp_all [H]⟩
  · exact ⟨2, fun y hy => by
      change decide ((1 : Fin 3) = 2) = decide (y = 2) at hy
      fin_cases y <;> simp_all [H]⟩
  · exact ⟨0, fun y hy => by
      change decide ((2 : Fin 3) = 2) = decide (y = 2) at hy
      fin_cases y <;> simp_all [H]⟩

theorem sAC_sufficient : Sufficient H sAC := by
  intro x
  fin_cases x
  · exact ⟨1, fun y hy => by
      change decide ((0 : Fin 3) = 1) = decide (y = 1) at hy
      fin_cases y <;> simp_all [H]⟩
  · exact ⟨0, fun y hy => by
      change decide ((1 : Fin 3) = 1) = decide (y = 1) at hy
      fin_cases y <;> simp_all [H]⟩
  · exact ⟨1, fun y hy => by
      change decide ((2 : Fin 3) = 1) = decide (y = 1) at hy
      fin_cases y <;> simp_all [H]⟩

theorem sAB_ne_sAC : sAB ≠ sAC := by
  intro h
  have h01 : sAB (0 : Fin 3) 1 := by change decide _ = decide _; decide
  rw [h] at h01
  change decide ((0 : Fin 3) = 1) = decide ((1 : Fin 3) = 1) at h01
  exact absurd h01 (by decide)

theorem not_unionClosed : ¬ UnionClosed H := by
  intro hU
  obtain ⟨m, hm⟩ := hU 0 1 ⟨2, by simp [H]⟩
  apply no_move_all
  refine ⟨m, fun x _ => ?_⟩
  fin_cases x
  · exact hm (Or.inr (by simp [H]))
  · exact hm (Or.inl (by simp [H]))
  · exact hm (Or.inl (by simp [H]))

/-- No coarsest sufficient partition exists. -/
theorem no_coarsest : ¬ ∃ s, IsCoarsestSufficient H s := by
  rw [exists_coarsest_iff H hsing]
  exact not_unionClosed

/-- Direct reason: any sufficient partition above both `AB|C` and `AC|B` puts all three
selectors in one block, which no move handles. -/
theorem no_sufficient_above_both (s : Setoid (Fin 3)) (hAB : sAB ≤ s) (hAC : sAC ≤ s) :
    ¬ Sufficient H s := by
  intro hs
  have h01 : s 0 1 := hAB (by change decide _ = decide _; decide)
  have h02 : s 0 2 := hAC (by change decide _ = decide _; decide)
  obtain ⟨m, hm⟩ := hs 0
  apply no_move_all
  refine ⟨m, fun x _ => ?_⟩
  fin_cases x
  · exact hm (s.refl 0)
  · exact hm h01
  · exact hm h02

end Triangle

end CoarsestSufficientPartition
