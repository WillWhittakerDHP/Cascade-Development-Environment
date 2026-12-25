import CascadeMemory.MinimalFailure.Fit.ConvexConstraints

/-!
# Tolerance intervals

`C p i = Icc (d i p - 1) (d i p + 1)` in `ℝ`.  A record fits under `p` exactly when its intervals meet in pairs
(`tol_pfits_iff`); the witness size is 2 (Helly's theorem on the line, `convex_helly`).  Minimal failures under `m`
hypotheses have at most `2 m` rounds (`tol_minFail_card_le`), attained for every `m` (`tol_sharp`).
-/

namespace Cascade.MinimalFailure

open Finset

variable {ι P : Type*} [DecidableEq ι]

/-- Tolerance constraints in `ℝ`: `Icc (d i p - 1) (d i p + 1)`. -/
def tolC (d : ι → P → ℝ) : P → ι → Set ℝ := fun p i => Set.Icc (d i p - 1) (d i p + 1)

omit [DecidableEq ι] in
theorem tol_pfits_iff (d : ι → P → ℝ) (p : P) (S : Finset ι) :
    PFits (tolC d) p S ↔ ∀ i ∈ S, ∀ j ∈ S, d i p - 1 ≤ d j p + 1 := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    exact (hx i hi).1.trans (hx j hj).2
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    obtain ⟨a, ha, hamax⟩ := S.exists_max_image (fun i => d i p) hne
    exact ⟨d a p - 1, fun i hi => ⟨by linarith [hamax i hi], h a ha i hi⟩⟩

theorem tol_minFail_card_le [Fintype P] (d : ι → P → ℝ) {S : Finset ι}
    (h : MinFail (tolC d) S) : S.card ≤ 2 * Fintype.card P := by
  rw [mul_comm]
  exact card_le_card_mul_helly 2 (fun p => by simpa using convex_helly (C := tolC d) (p := p) fun _ => convex_Icc _ _) h

/-- On rounds `Fin m × Bool`: under hypothesis `j` the centre is `2` at `(j, true)`,
`-2` at `(j, false)` and `0` elsewhere. -/
def tolSharp (m : ℕ) : Fin m × Bool → Fin m → ℝ :=
  fun r j => if r.1 = j then (if r.2 then 2 else -2) else 0

theorem tol_sharp (m : ℕ) :
    MinFail (tolC (tolSharp m)) (Finset.univ : Finset (Fin m × Bool)) ∧
      (Finset.univ : Finset (Fin m × Bool)).card = 2 * m := by
  refine ⟨⟨?_, ?_⟩, by simp [mul_comm]⟩
  · rintro ⟨j, x, hx⟩
    have h1 := hx (j, true) (Finset.mem_univ _)
    have h2 := hx (j, false) (Finset.mem_univ _)
    simp only [tolC, tolSharp, ite_true, Set.mem_Icc] at h1 h2
    norm_num at h1 h2
    linarith [h1.1, h2.2]
  · rintro ⟨j, b⟩ _
    refine ⟨j, if b then -1 else 1, ?_⟩
    rintro ⟨k, c⟩ hi
    have hne : (k, c) ≠ (j, b) := (Finset.mem_erase.1 hi).1
    simp only [tolC, tolSharp, Set.mem_Icc]
    by_cases hk : k = j
    · subst hk
      have hcb : c ≠ b := fun h => hne (by rw [h])
      cases b <;> cases c <;> simp_all <;> norm_num
    · cases b <;> simp [hk]

end Cascade.MinimalFailure
