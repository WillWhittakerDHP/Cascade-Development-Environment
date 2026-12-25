import CascadeMemory.Assembly.Ports.Translation

/-!
# What a passive partner can test

Against passive partners admitting `(0, 0)`, the hold set of a passive member that admits it decides zero total flow
(`SeriesParallel.passive_parallel_hold`), and is all that they can tell apart (`passive_partners_agree_iff`).  A
passive partner without `(0, 0)` can separate passive members with equal hold sets (`passive_partner_separates`).  The
proportional partners `i = c v`, passive or not, tell apart any two laws that differ at a nonzero drop, and at drop
`0` read only whether zero flow is allowed (`proportional_partners_agree_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open SeriesParallel

theorem passive_partner_separates :
    let L : SeriesParallel.Law := fun v i => v = 0 ∨ i = v
    let S : SeriesParallel.Law := fun v i => v = 0 ∧ i = 1
    (passive L1 ∧ passive L ∧ passive S) ∧ {v | L1 v 0} = {0} ∧ {v | L v 0} = {0} ∧
      (¬ ∃ i, L1 0 i ∧ S 0 (-i)) ∧ ∃ i, L 0 i ∧ S 0 (-i) := by
  refine ⟨⟨L1_passive, ?_, ?_⟩, ?_, ?_, ?_, -1, .inl rfl, rfl, by norm_num⟩
  · rintro v i (rfl | rfl)
    · simp
    · exact mul_self_nonneg _
  · rintro v i ⟨rfl, -⟩
    simp
  · ext v; simp [L1, eq_comm]
  · ext v; simp [eq_comm]
  · rintro ⟨i, rfl : i = 0, -, h⟩
    norm_num at h

theorem passive_partners_agree_iff {L L' : SeriesParallel.Law} (hL : passive L) (hL' : passive L') (h0 : L 0 0)
    (h0' : L' 0 0) (v : ℝ) :
    (∀ S : SeriesParallel.Law, passive S → S 0 0 → ((∃ i, L v i ∧ S v (-i)) ↔ ∃ i, L' v i ∧ S v (-i))) ↔
      (L v 0 ↔ L' v 0) := by
  constructor
  · intro h
    simpa using h (fun _ i => i = 0) (by rintro v i rfl; simp) rfl
  · intro h S hS hS0
    rw [passive_parallel_hold L S hL hS h0 hS0, passive_parallel_hold L' S hL' hS h0' hS0, h]

theorem proportional_partners_agree_iff {K : Type*} [Field K] {L L' : K → K → Prop} :
    (∀ c v, (∃ i, L v i ∧ -i = c * v) ↔ ∃ i, L' v i ∧ -i = c * v) ↔
      (∀ v ≠ 0, ∀ i, L v i ↔ L' v i) ∧ (L 0 0 ↔ L' 0 0) := by
  simp only [neg_eq_iff_eq_neg, exists_eq_right]
  refine ⟨fun h => ⟨fun v hv i => ?_, by simpa using h 0 0⟩, fun ⟨h, h0⟩ c v => ?_⟩
  · simpa [hv] using h (-i / v) v
  · rcases eq_or_ne v 0 with rfl | hv
    · simpa using h0
    · exact h v hv _

end Cascade.Assembly.Ports
