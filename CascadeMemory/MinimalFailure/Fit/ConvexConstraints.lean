import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# Convex constraints

When every round leaves a hypothesis a convex set in dimension `d`, Helly's theorem gives the hypothesis witness size
`d + 1`.  A common unknown rate error, read with tolerance, leaves strips in the plane of rate and offset, so a minimal
failure under `m` hypotheses has at most `3m` rounds, and `strips_sharp` attains this for every `m`.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Module Finset

variable {ι P E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem convex_helly {C : P → ι → Set E} {p : P} (hC : ∀ i, Convex ℝ (C p i)) :
    HellyWitness C p (finrank ℝ E + 1) := by
  intro S hS
  by_contra! h
  obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := S) (fun i _ => hC i) fun T hT hc => by
    obtain ⟨x, hx⟩ := h T hT hc
    exact ⟨x, by simpa using hx⟩
  exact hS ⟨x, by simpa using hx⟩

/-- The rates and offsets that place the start `a i p` within the tolerance of the reading `b i`. -/
def stripC (a : ι → P → ℝ) (b : ι → ℝ) : P → ι → Set (ℝ × ℝ) := fun p i => {x | |b i - x.2 - x.1 * a i p| ≤ 1}

variable [DecidableEq ι] [Fintype P]

theorem strips_minFail_card_le (a : ι → P → ℝ) (b : ι → ℝ) {S : Finset ι} (h : MinFail (stripC a b) S) :
    S.card ≤ 3 * Fintype.card P := by
  have hC p i : Convex ℝ (stripC a b p i) := by
    intro x hx y hy s t hs ht hst
    simp only [stripC, Set.mem_setOf_eq, abs_le, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    obtain rfl := eq_sub_of_add_eq hst
    constructor <;> nlinarith
  simpa [mul_comm] using card_le_card_mul_helly 3 (fun p => by simpa using convex_helly (hC p)) h

theorem strips_sharp [DecidableEq P] :
    ∃ (a : P × Fin 3 → P → ℝ) (b : P × Fin 3 → ℝ), MinFail (stripC a b) univ := by
  let A : Fin 3 → ℝ := ![-4, 0, 4]
  let B : Fin 3 → ℝ := ![-21/4, 5/4, 11/4]
  refine ⟨fun i p => if i.1 = p then A i.2 else B i.2, fun i => B i.2, ?_, ?_⟩
  · rintro ⟨p, x, hx⟩
    have h j := hx (p, j) (mem_univ _)
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [stripC, A, B, abs_le] at h0 h1 h2
    linarith [h0.1, h1.2, h2.1]
  · rintro ⟨p, j⟩ -
    refine ⟨p, ![(7/8, 1/4), (1, -1/4), (9/8, 1/4)] j, fun ⟨q, k⟩ hk => ?_⟩
    have hk : q = p → k ≠ j := by rintro rfl rfl; simp at hk
    by_cases hq : q = p
    · have := hk hq
      fin_cases j <;> fin_cases k <;> simp_all [stripC, A, B, abs_le] <;> norm_num
    · fin_cases j <;> fin_cases k <;> simp [stripC, A, B, abs_le, hq] <;> norm_num

end Cascade.MinimalFailure
