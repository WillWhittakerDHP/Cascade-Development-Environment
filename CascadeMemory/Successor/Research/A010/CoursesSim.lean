import Research.A010.Courses

open CascadeResearch.Histories (LTS Run Run.cons Run.nil)

/-!
# A010 · Which return re-permits a witnessed passage

Nothing here is adopted.

* Under a total deterministic law, every condition-respecting simulation is contained in future
  equivalence with respect to the condition (`FutC`), and `FutC` is itself one (`futC_isSim`,
  `isSim_le_futC`).  So for deterministic laws the re-permission card (resq4et5) and the
  observed-repetition card (n32bbdpc) concern one notion of state.
* Under a relation, simulation is sufficient but not necessary for re-permission: a passage
  witnessed from `0` is permitted again from `1`, although `1` does not simulate `0` respecting the
  condition (`Branch.both_permit`, `Branch.no_sim_0_1`).
-/

set_option autoImplicit false

namespace Research.A010.Courses

section Det
variable {X L : Type}

def Total (S : LTS X L) : Prop := ∀ x a, ∃ y, S.step x a y

/-- Future equivalence with respect to the condition: after every word, the two presents agree on
`C`. -/
def FutC (S : LTS X L) (C : X → Prop) (x z : X) : Prop :=
  ∀ w x' z', Run S x w x' → Run S z w z' → (C x' ↔ C z')

theorem futC_isSim {S : LTS X L} (hT : Total S) (C : X → Prop) :
    IsSim S C (FutC S C) := by
  refine ⟨fun x z h => h [] x z (Run.nil x) (Run.nil z), fun x z a x' hxz hs => ?_⟩
  obtain ⟨z', hz'⟩ := hT z a
  refine ⟨z', hz', fun w x'' z'' hx hz => ?_⟩
  exact hxz (a :: w) x'' z'' (Run.cons hs hx) (Run.cons hz' hz)

theorem isSim_le_futC {S : LTS X L} (hD : Deterministic S) {C : X → Prop} {r : X → X → Prop}
    (hr : IsSim S C r) {x z : X} (hxz : r x z) : FutC S C x z := by
  intro w x' z' hx hz
  obtain ⟨z'', hz'', hr''⟩ := sim_run hr hxz hx
  rw [run_unique hD hz hz'']
  exact hr.1 _ _ hr''

end Det

/-! Choosing late versus choosing early.  `0`: a, then b or c (via `4`); `1`: a to `2` (then only b)
or to `3` (then only c).  b leads out of the condition to `5`, d leads back to `6`, c to `7`.  The
condition is `≠ 5`.  Labels: 0 = a, 1 = b, 2 = c, 3 = d. -/
namespace Branch

def edges : List (Fin 8 × Fin 4 × Fin 8) :=
  [(0, 0, 4), (4, 1, 5), (4, 2, 7), (1, 0, 2), (1, 0, 3), (2, 1, 5), (3, 2, 7), (5, 3, 6)]

def S : LTS (Fin 8) (Fin 4) := ⟨fun x l y => (x, l, y) ∈ edges⟩
def C : Fin 8 → Prop := fun x => x ≠ 5

instance (x : Fin 8) (l : Fin 4) (y : Fin 8) : Decidable (S.step x l y) :=
  inferInstanceAs (Decidable ((x, l, y) ∈ edges))

theorem succ_1_a : ∀ z : Fin 8, (1, (0 : Fin 4), z) ∈ edges → z = 2 ∨ z = 3 := by decide
theorem no_c_from_2 : ∀ y : Fin 8, ((2 : Fin 8), (2 : Fin 4), y) ∉ edges := by decide
theorem no_b_from_3 : ∀ y : Fin 8, ((3 : Fin 8), (1 : Fin 4), y) ∉ edges := by decide

/-- `1` does not simulate `0` respecting `C`: after `a`, `0` can still do `b` and `c`; each
`a`-successor of `1` can do only one. -/
theorem no_sim_0_1 : ¬ ∃ r, IsSim S C r ∧ r 0 1 := by
  rintro ⟨r, hr, h01⟩
  obtain ⟨z, hz, h4z⟩ := hr.2 0 1 0 4 h01 (by decide)
  rcases succ_1_a z hz with rfl | rfl
  · obtain ⟨y, hy, -⟩ := hr.2 4 2 2 7 h4z (by decide)
    exact no_c_from_2 y hy
  · obtain ⟨y, hy, -⟩ := hr.2 4 3 1 5 h4z (by decide)
    exact no_b_from_3 y hy

/-- Both presents permit the passage out of `C` and back along `a b d`. -/
theorem both_permit : Permits S C 0 [0, 1, 3] ∧ Permits S C 1 [0, 1, 3] := by
  refine ⟨⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 4) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩,
    ⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 2) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩⟩

end Branch

end Research.A010.Courses
