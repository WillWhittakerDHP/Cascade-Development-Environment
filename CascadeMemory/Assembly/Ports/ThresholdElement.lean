import CascadeMemory.Assembly.Ports.MonotoneRelations

/-!
# A one-way element with a threshold on a series path

The element `threshold θ` passes no flow at a drop up to `θ`, and any positive flow at the drop `θ`
(`threshold_flows`); it is a nondecreasing law (`nondecreasing_threshold`).

It stands in series with members that have no drop at zero flow and none below zero at positive flow, and `V` is the
total of all drops.  The flow is not negative.  It is positive if `V` exceeds `θ`, and the element's drop is then `θ`.
At zero flow the element takes the whole of `V` (`threshold_path`).  If some member has a positive drop at any positive
flow, the path conducts exactly when `V` exceeds `θ` (`threshold_path_conducts_iff`).  With a resistance `R > 0` the
state is `i = max (V - θ) 0 / R` (`threshold_resistance_iff`).  If the other members never have a drop, the element
meets `V` alone: at `V = θ` every nonnegative flow is a state, and above `θ` there is none (`threshold_flows`).

Around a loop in which no drop opposes the sign of the flow and one member has a nonzero drop at every nonzero flow,
nothing flows (`loop_flow_eq_zero`).  The other members may be lossless, or thresholds `θ ≥ 0`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

section Law
variable {V I : Type*} [LinearOrder V] [LinearOrder I] [Zero I] {θ : V}

/-- No flow at a drop up to `θ`, or a positive flow at the drop `θ`. -/
def threshold (θ : V) : Set (V × I) := {p | p.2 = 0 ∧ p.1 ≤ θ ∨ 0 < p.2 ∧ p.1 = θ}

theorem threshold_flows (v : V) :
    {i : I | (v, i) ∈ threshold θ} = if v < θ then {0} else if v = θ then Set.Ici 0 else ∅ := by
  ext i
  simp only [threshold, Set.mem_setOf_eq]
  split_ifs with h h'
  · simp [h.le, h.ne]
  · simp [h', le_iff_eq_or_lt, eq_comm]
  · simp [h', lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')]

theorem nondecreasing_threshold : Nondecreasing (threshold θ : Set (V × I)) := by
  rintro p (⟨hp, -⟩ | ⟨-, hp⟩) q (⟨hq, hq'⟩ | ⟨hq, hq'⟩) hv
  · exact (hp.trans hq.symm).le
  · exact hp.trans_le hq.le
  · exact absurd (hp ▸ hv) hq'.not_gt
  · exact absurd (hp.trans hq'.symm) hv.ne

end Law

section Path
variable {V I κ : Type*} [Fintype κ] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [LinearOrder I] [Zero I]
  {θ w : V} {i : I} {d : κ → V}

theorem threshold_path (hw : (w, i) ∈ threshold θ) (h0 : i = 0 → ∀ k, d k = 0) (hd : 0 < i → ∀ k, 0 ≤ d k) :
    0 ≤ i ∧ (θ < w + ∑ k, d k → 0 < i) ∧ (i = 0 → w = w + ∑ k, d k ∧ w + ∑ k, d k ≤ θ) ∧
      (0 < i → w = θ ∧ θ ≤ w + ∑ k, d k) := by
  have hz (hi : i = 0) : ∑ k, d k = 0 := Finset.sum_eq_zero fun k _ => h0 hi k
  rcases hw with ⟨hi, hw⟩ | ⟨hi, hw⟩ <;> dsimp only at hi hw
  · rw [hz hi, add_zero]
    exact ⟨hi.ge, fun h => absurd h hw.not_gt, fun _ => ⟨rfl, hw⟩, fun h => absurd hi h.ne'⟩
  · exact ⟨hi.le, fun _ => hi, fun h => absurd h hi.ne',
      fun _ => ⟨hw, hw ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hd hi k)⟩⟩

theorem threshold_path_conducts_iff (hw : (w, i) ∈ threshold θ) (h0 : i = 0 → ∀ k, d k = 0)
    (hd : 0 < i → ∀ k, 0 ≤ d k) {k₀ : κ} (h : 0 < i → 0 < d k₀) : 0 < i ↔ θ < w + ∑ k, d k := by
  obtain ⟨-, h1, -, h3⟩ := threshold_path hw h0 hd
  refine ⟨fun hi => ?_, h1⟩
  rw [(h3 hi).1]
  exact lt_add_of_pos_right _ (Finset.sum_pos' (fun k _ => hd hi k) ⟨k₀, Finset.mem_univ _, h hi⟩)

theorem loop_flow_eq_zero (hsum : ∑ k, d k = 0) (hpos : 0 < i → ∀ k, 0 ≤ d k) (hneg : i < 0 → ∀ k, d k ≤ 0)
    {k₀ : κ} (h : i ≠ 0 → d k₀ ≠ 0) : i = 0 := by
  by_contra hi
  refine h hi ?_
  rcases lt_or_gt_of_ne hi with hi' | hi'
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hneg hi' k).1 hsum k₀ (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos hi' k).1 hsum k₀ (Finset.mem_univ _)

end Path

theorem threshold_resistance_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {θ R V w i : K}
    (hR : 0 < R) : (w, i) ∈ threshold θ ∧ w + R * i = V ↔ i = max (V - θ) 0 / R ∧ w = min V θ := by
  constructor
  · rintro ⟨⟨hi, hw⟩ | ⟨hi, hw⟩, rfl⟩ <;> dsimp only at hi hw
    · simp [hi, hw]
    · have : 0 < R * i := mul_pos hR hi
      subst hw
      simp [this.le, hR.ne']
  · rintro ⟨rfl, rfl⟩
    rcases le_or_gt V θ with h | h
    · simp [threshold, h]
    · have : 0 < V - θ := sub_pos.2 h
      simp only [threshold, max_eq_left this.le, min_eq_right h.le, Set.mem_setOf_eq]
      exact ⟨.inr ⟨div_pos this hR, trivial⟩, by field_simp; ring⟩

end Cascade.Assembly.Ports
