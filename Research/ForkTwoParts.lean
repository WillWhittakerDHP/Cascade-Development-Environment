import Research.AdaptiveChoice
import Research.AdaptiveRounds
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Powerset

/-!
# A fork splits into two solvable parts

In `AdaptiveChoice.Model`, the union position `part D e S` collects the branches
of `D` under test `e` for the readings in `S`. A list separates `part D e S`
exactly when it separates every branch with reading in `S`.

With finitely many readings, a fork at `D` (no fixed list for `D`, but every
branch after some test `e` has one) yields a minimal set `S` of readings with
no common list; removing one reading `j` leaves a set `P` with a common list,
and `{j}` has one too. So the fork's indispensable choice is already a choice
between two parts `P` and `{j}`, each fixed-solvable, whose union is not.

We prove the version with `P ∪ Q = S` (the minimal set), not with `P ∪ Q`
covering every reading: readings outside `S` cannot in general be added to `P`
while keeping `P` solvable.
-/

namespace AdaptiveChoice
namespace Model

variable {X E Y : Type} (M : Model X E Y)

/-- The union position: branches of `D` under `e` for readings in `S`. -/
def part (D : Pairs X) (e : E) (S : Set Y) : Pairs X :=
  fun u v => ∃ y ∈ S, M.branch D e y u v

theorem separates_part_iff {Z : Type} (D : Pairs X) (e : E) (S : Set Y) (r : X → Z) :
    separates (M.part D e S) r ↔ ∀ y ∈ S, separates (M.branch D e y) r := by
  constructor
  · intro h y hy u v huv
    exact h u v ⟨y, hy, huv⟩
  · rintro h u v ⟨y, hy, huv⟩
    exact h y hy u v huv

theorem fixed_part_iff (D : Pairs X) (e : E) (S : Set Y) :
    M.fixed (M.part D e S) ↔
      ∃ w : List E, ∀ y ∈ S, separates (M.branch D e y) (M.run (preset w)) := by
  unfold fixed
  simp only [M.separates_part_iff]

theorem part_univ (D : Pairs X) (e : E) : M.part D e Set.univ = M.pooled D e := by
  funext u v
  simp [part, pooled]

theorem part_singleton (D : Pairs X) (e : E) (y : Y) :
    M.part D e {y} = M.branch D e y := by
  funext u v
  simp [part]

theorem fixed_part_empty (D : Pairs X) (e : E) : M.fixed (M.part D e ∅) :=
  ⟨[], fun _ _ h => by obtain ⟨y, hy, _⟩ := h; exact False.elim hy⟩

theorem fixed_part_mono (D : Pairs X) (e : E) {S T : Set Y} (hST : S ⊆ T)
    (h : M.fixed (M.part D e T)) : M.fixed (M.part D e S) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun u v ⟨y, hy, huv⟩ => hw u v ⟨y, hST hy, huv⟩⟩

/-- If `D` has no fixed list, then for every test `e` the pooled position
`part D e univ` has none either. -/
theorem not_fixed_part_univ {D : Pairs X} (hn : ¬ M.fixed D) (e : E) :
    ¬ M.fixed (M.part D e Set.univ) := by
  rintro ⟨w, hw⟩
  rw [part_univ] at hw
  exact hn ⟨e :: w, (M.preset_cons_iff _ _ _).mpr hw⟩

/-- A fork splits into two fixed-solvable parts whose union is not fixed-solvable.
`Q` is a single reading; `P ∪ Q` is a minimal unsolvable set of readings:
every proper subset of it has a common fixed list. -/
theorem fork_two_parts [Finite Y] {D : Pairs X} (h : M.fork D) :
    ∃ e : E, (∀ y, M.fixed (M.branch D e y)) ∧
      ∃ (P : Set Y) (j : Y), j ∉ P ∧
        M.fixed (M.part D e P) ∧ M.fixed (M.part D e {j}) ∧
        ¬ M.fixed (M.part D e (P ∪ {j})) ∧
        ∀ T, T ⊂ P ∪ {j} → M.fixed (M.part D e T) := by
  obtain ⟨hn, e, he⟩ := h
  refine ⟨e, he, ?_⟩
  obtain ⟨S, hS, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Set Y))
    {S : Set Y | ¬ M.fixed (M.part D e S)} ⟨Set.univ, M.not_fixed_part_univ hn e⟩
  have hmin' : ∀ T, T ⊂ S → M.fixed (M.part D e T) := fun T hT =>
    Classical.byContradiction fun hT' => hmin T hT' hT
  obtain ⟨j, hj⟩ : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hS (M.fixed_part_empty D e)
  have hSeq : S \ {j} ∪ {j} = S := by
    simp [Set.insert_eq_of_mem hj]
  refine ⟨S \ {j}, j, fun h => h.2 rfl, ?_, ?_, ?_, ?_⟩
  · apply hmin'
    exact Set.sdiff_singleton_ssubset.mpr hj
  · rw [part_singleton]; exact he j
  · rw [hSeq]; exact hS
  · rw [hSeq]; exact hmin'

/-- The last indispensable choice splits into two parts. -/
theorem last_choice_two_parts [Finite Y] {D : Pairs X}
    (ha : M.adaptive D) (hf : ¬ M.fixed D) :
    ∃ C, M.Reached D C ∧ M.fork C ∧
      ∃ e : E, (∀ y, M.fixed (M.branch C e y)) ∧
        ∃ (P : Set Y) (j : Y), j ∉ P ∧
          M.fixed (M.part C e P) ∧ M.fixed (M.part C e {j}) ∧
          ¬ M.fixed (M.part C e (P ∪ {j})) ∧
          ∀ T, T ⊂ P ∪ {j} → M.fixed (M.part C e T) := by
  obtain ⟨C, hC, hfork⟩ := M.last_choice ha hf
  exact ⟨C, hC, hfork, M.fork_two_parts hfork⟩

end Model

/-! ## Infinitely many readings: the two-part split can fail

State: a mode `i : ℕ` and a bit `b`. `M` reads the mode and changes nothing.
`T j` reads `b` when the mode is below `j` (otherwise it reads `false`) and clears
`b`. Target: the bit. Every list collapses all modes from some point on, so no
fixed list exists; after `M`, mode `i` is settled by `T (i + 1)`. A set of mode
readings has a common list exactly when it is bounded, so adding one reading to a
solvable set never makes it unsolvable: `fork_two_parts` fails without `Finite Y`. -/

namespace Thresholds

inductive Test where
  | M
  | T (j : ℕ)

def inst : Model (ℕ × Bool) Test (ℕ ⊕ Bool) where
  read
    | .M, x => .inl x.1
    | .T j, x => .inr (if j ≤ x.1 then false else x.2)
  effect
    | .M, x => x
    | .T _, x => (x.1, false)

def Dm : Pairs (ℕ × Bool) := disagreements (fun _ => True) (fun x => x.2)

theorem Dm_pair (i : ℕ) : Dm (i, true) (i, false) := ⟨trivial, trivial, by simp⟩

/-- Every list collapses the two bits of every mode from some point on. -/
theorem collapse_above (w : List Test) :
    ∃ N, ∀ i, N ≤ i → inst.run (preset w) (i, true) = inst.run (preset w) (i, false) := by
  induction w with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons e w ih =>
    cases e with
    | M =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N, fun i hi => ?_⟩
      rw [Model.run_preset_cons, Model.run_preset_cons]
      change (Sum.inl i : ℕ ⊕ Bool) :: inst.run (preset w) (i, true) =
        Sum.inl i :: inst.run (preset w) (i, false)
      rw [hN i hi]
    | T j =>
      refine ⟨j, fun i hi => ?_⟩
      rw [Model.run_preset_cons, Model.run_preset_cons]
      simp [inst, hi]

theorem not_fixed : ¬ inst.fixed Dm := by
  rintro ⟨w, hw⟩
  obtain ⟨N, hN⟩ := collapse_above w
  exact hw _ _ (Dm_pair N) (hN N le_rfl)

/-- After reading the mode, each branch has a fixed list. -/
theorem fork : inst.fork Dm := by
  refine ⟨not_fixed, .M, fun y => ?_⟩
  rcases y with i | b
  · refine ⟨[.T (i + 1)], ?_⟩
    rintro u v ⟨⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, h1, h2, rfl, rfl⟩ heq
    simp only [inst, Sum.inl.injEq] at h1 h2
    subst h1 h2
    simp [inst, Model.run, preset] at heq
    exact hq heq
  · refine ⟨[], ?_⟩
    rintro u v ⟨x, x', -, h1, -⟩
    simp [inst] at h1

theorem branch_T_reading {k : ℕ} {y : ℕ ⊕ Bool} {u v : ℕ × Bool}
    (h : inst.branch Dm (.T k) y u v) : y = .inr false := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, h1, h2, -, -⟩ := h
  subst h1
  change Sum.inr (if k ≤ a' then false else b') = Sum.inr (if k ≤ a then false else b) at h2
  change b ≠ b' at hq
  rcases b <;> rcases b' <;> by_cases ha : k ≤ a <;> by_cases ha' : k ≤ a' <;>
    simp_all [inst]

theorem branch_T_diag (k : ℕ) : inst.branch Dm (.T k) (.inr false) (k, false) (k, false) :=
  ⟨(k, true), (k, false), Dm_pair k, by simp [inst], by simp [inst], rfl, rfl⟩

/-- For every test, adding one solvable reading to a solvable set of readings
keeps it solvable. -/
theorem no_two_parts (e : Test) (P : Set (ℕ ⊕ Bool)) (j : ℕ ⊕ Bool)
    (hP : inst.fixed (inst.part Dm e P)) (hj : inst.fixed (inst.part Dm e {j})) :
    inst.fixed (inst.part Dm e (P ∪ {j})) := by
  cases e with
  | M =>
    obtain ⟨w, hw⟩ := hP
    obtain ⟨N, hN⟩ := collapse_above w
    have hbound : ∀ i, Sum.inl i ∈ P → i < N := by
      intro i hi
      by_contra hlt
      exact hw _ _ ⟨_, hi, _, _, Dm_pair i, rfl, rfl, rfl, rfl⟩ (hN i (not_lt.mp hlt))
    let B := N + Sum.elim (fun n => n + 1) (fun _ => 0) j
    refine ⟨[.T B], ?_⟩
    rintro u v ⟨y, hy, ⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, h1, h2, rfl, rfl⟩ heq
    change Sum.inl a = y at h1
    change Sum.inl a' = y at h2
    subst h1
    have h2' : a = a' := (Sum.inl.inj h2).symm
    subst h2'
    have haB : a < B := by
      rcases hy with hy | hy
      · have := hbound a hy
        omega
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        simp only [B, Sum.elim_inl]
        omega
    have hnot : ¬ B ≤ a := not_le.mpr haB
    simp [inst, Model.run, preset] at heq
    simp [hnot] at heq
    exact hq heq
  | T k =>
    by_cases hin : (Sum.inr false : ℕ ⊕ Bool) ∈ P ∪ {j}
    · exfalso
      rcases hin with hin | hin
      · obtain ⟨w, hw⟩ := hP
        exact hw _ _ ⟨_, hin, branch_T_diag k⟩ rfl
      · obtain ⟨w, hw⟩ := hj
        exact hw _ _ ⟨_, hin, branch_T_diag k⟩ rfl
    · refine ⟨[], ?_⟩
      rintro u v ⟨y, hy, hb⟩
      exact absurd (branch_T_reading hb ▸ hy) hin

/-- The conclusion of `fork_two_parts` fails here, though `Dm` is a fork. -/
theorem fork_two_parts_fails :
    inst.fork Dm ∧
    ¬ ∃ e : Test, (∀ y, inst.fixed (inst.branch Dm e y)) ∧
      ∃ (P : Set (ℕ ⊕ Bool)) (j : ℕ ⊕ Bool), j ∉ P ∧
        inst.fixed (inst.part Dm e P) ∧ inst.fixed (inst.part Dm e {j}) ∧
        ¬ inst.fixed (inst.part Dm e (P ∪ {j})) := by
  refine ⟨fork, ?_⟩
  rintro ⟨e, -, P, j, -, hP, hj, hn⟩
  exact hn (no_two_parts e P j hP hj)

end Thresholds
end AdaptiveChoice
