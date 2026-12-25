import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Powerset

/-!
# A fork splits into two solvable parts

In `Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model`, the union position `part D e S` collects the branches
of `D` under test `e` for the readings in `S`. A list separates `part D e S`
exactly when it separates every branch with reading in `S` (`separates_part_iff`).

With finitely many readings, a fork at `D` (no fixed list for `D`, but every branch after some test `e` has one)
yields a minimal set of readings with no common list. Removing one reading `j` leaves a set `P` with a common list,
and `{j}` has one too (`fork_two_parts`). If a strategy settles `D` and no fixed list does, a position reached from `D`
splits in this way (`last_choice_two_parts`). Readings outside `P ∪ {j}` cannot in general be added to `P` while
keeping a common list (`FourModes.no_cover`).
-/

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans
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

theorem not_fixed_part_univ {D : Pairs X} (hn : ¬ M.fixed D) (e : E) :
    ¬ M.fixed (M.part D e Set.univ) := by
  rintro ⟨w, hw⟩
  rw [part_univ] at hw
  exact hn ⟨e :: w, (M.preset_cons_iff _ _ _).mpr hw⟩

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

A state is a mode `i : ℕ` and a bit `b`. `M` reads the mode and changes nothing.
`T j` reads `b` when the mode is below `j` (otherwise it reads `false`) and clears
`b`. The target is the bit. Every list collapses the two bits of every mode from some mode on (`collapse_above`), so no
fixed list exists; after `M`, mode `i` is settled by `T (i + 1)`. A set of mode
readings has a common list exactly when it is bounded (`fixed_part_M_iff`), and for every
test the union of two solvable sets is solvable (`fixed_part_union`). So the conclusion of `fork_two_parts` fails
without `Finite Y` (`fork_two_parts_fails`). -/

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
    (h : inst.branch Dm (.T k) y u v) : y = .inr «false» := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, h1, h2, -, -⟩ := h
  subst h1
  change Sum.inr (if k ≤ a' then false else b') = Sum.inr (if k ≤ a then false else b) at h2
  change b ≠ b' at hq
  rcases b <;> rcases b' <;> by_cases ha : k ≤ a <;> by_cases ha' : k ≤ a' <;>
    simp_all [inst]

theorem branch_T_diag (k : ℕ) : inst.branch Dm (.T k) (.inr false) (k, false) (k, false) :=
  ⟨(k, true), (k, false), Dm_pair k, by simp [inst], by simp [inst], rfl, rfl⟩

theorem fixed_part_M_iff (P : Set (ℕ ⊕ Bool)) : inst.fixed (inst.part Dm .M P) ↔ BddAbove (Sum.inl ⁻¹' P) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨N, hN⟩ := collapse_above w
    refine ⟨N, fun i hi => le_of_not_ge fun h => ?_⟩
    exact hw _ _ ⟨_, hi, _, _, Dm_pair i, rfl, rfl, rfl, rfl⟩ (hN i h)
  · rintro ⟨B, hB⟩
    refine ⟨[.T (B + 1)], ?_⟩
    rintro _ _ ⟨_, hy, ⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, rfl, h, rfl, rfl⟩ he
    obtain rfl : a' = a := Sum.inl.inj h
    have : ¬ B + 1 ≤ a' := by have := hB hy; omega
    exact hq (by simpa [inst, Model.run, preset, this] using he)

theorem fixed_part_union {e : Test} {P Q : Set (ℕ ⊕ Bool)} (hP : inst.fixed (inst.part Dm e P))
    (hQ : inst.fixed (inst.part Dm e Q)) : inst.fixed (inst.part Dm e (P ∪ Q)) := by
  cases e with
  | M =>
    rw [fixed_part_M_iff] at *
    exact hP.union hQ
  | T k =>
    have key {S} (h : inst.fixed (inst.part Dm (.T k) S)) : .inr false ∉ S := fun hS =>
      h.elim fun _ hw => hw _ _ ⟨_, hS, branch_T_diag k⟩ rfl
    refine ⟨[], ?_⟩
    rintro u v ⟨y, hy, hb⟩
    exact ((branch_T_reading hb ▸ hy).elim (key hP) (key hQ)).elim

theorem fork_two_parts_fails :
    inst.fork Dm ∧
    ¬ ∃ e : Test, (∀ y, inst.fixed (inst.branch Dm e y)) ∧
      ∃ (P : Set (ℕ ⊕ Bool)) (j : ℕ ⊕ Bool), j ∉ P ∧
        inst.fixed (inst.part Dm e P) ∧ inst.fixed (inst.part Dm e {j}) ∧
        ¬ inst.fixed (inst.part Dm e (P ∪ {j})) := by
  refine ⟨fork, ?_⟩
  rintro ⟨e, -, P, j, -, hP, hj, hn⟩
  exact hn (fixed_part_union hP hj)

end Thresholds
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
