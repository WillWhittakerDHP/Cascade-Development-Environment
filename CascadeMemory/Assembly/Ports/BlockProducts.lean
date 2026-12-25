import CascadeMemory.Assembly.Ports.Translation

/-!
# Linear questions about several blocks of nonnegative drops

When the totals of several nonempty blocks are fixed and the drops are nonnegative, a linear question about all the
drops has one value iff its coefficients are equal within each block of positive total (`linear_constant_blocks_iff`).
On a block of total `0` all drops are zero (`blockSimplex_zero`).
If the drops may have either sign, the coefficients must be equal within every block
(`Observation.Recovery.PotentialReadings.path_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

theorem blockSimplex_zero (ι : Type*) [Fintype ι] : blockSimplex ι 0 = {0} := by
  ext d
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; simp [blockSimplex]⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h.1 i).1 h.2 i (Finset.mem_univ i)

theorem linear_constant_blocks_iff {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    {T : κ → ℝ} (hT : ∀ k, 0 ≤ T k) (c : ∀ k, ι k → ℝ) :
    let D := Set.univ.pi fun k => blockSimplex (ι k) (T k)
    (∀ d ∈ D, ∀ e ∈ D, ∑ k, ∑ i, c k i * d k i = ∑ k, ∑ i, c k i * e k i) ↔
      ∀ k, 0 < T k → ∀ i j, c k i = c k j := by
  classical
  intro D
  constructor
  · intro h k hk
    refine (linear_constant_iff _ hk (c k)).1 fun d hd e he => ?_
    have b : ∀ l, (Pi.single (Classical.arbitrary (ι l)) (T l) : ι l → ℝ) ∈ blockSimplex (ι l) (T l) := fun l =>
      ⟨fun i => by by_cases hi : i = Classical.arbitrary (ι l) <;> simp [hi, hT l], by simp⟩
    have mem : ∀ x ∈ blockSimplex (ι k) (T k), Function.update (fun l => Pi.single (Classical.arbitrary (ι l)) (T l))
        k x ∈ D := fun x hx l _ => by
      rcases eq_or_ne l k with rfl | hl
      · simpa using hx
      · simpa [hl] using b l
    have := h _ (mem d hd) _ (mem e he)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)] at this
    simpa [sub_eq_zero] using this
  · intro h d hd e he
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hT k).eq_or_lt with h0 | hk
    · have z : ∀ x ∈ blockSimplex (ι k) (T k), ∀ i, x i = 0 := fun x hx i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx.1 i).1 (hx.2.trans h0.symm) i (Finset.mem_univ i)
      simp [z _ (hd k trivial), z _ (he k trivial)]
    · exact (linear_constant_iff _ hk (c k)).2 (h k hk) _ (hd k trivial) _ (he k trivial)

end Cascade.Assembly.Ports
