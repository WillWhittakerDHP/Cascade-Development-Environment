import CascadeMemory.Inquiry.CommonExperiment.Affine.FeedbackCriterion

/-!
# Linear laws with hidden initial states

A law allows the readings `a + D u + V`: a base record, the causal forced response to the commands `u`,
and the subspace swept by a hidden initial state.  Two such laws have a flat obstruction (`both_flat`), and the
quotient by `V + V'` decides separation: once for a preset course (`avoidsPreset_iff`), and for feedback at each round
modulo what the common readings have not yet fixed (`avoids_iff`).  A course drawn from a density separates almost
surely against each hidden state that the rival does not imitate under every command word
(`random_course_separates`).  The obstruction need not be flat when a gain is hidden (`hidden_gain_not_flat`), and
with two command components a flat one can answer two commands and not all (`vector_commands_no_dichotomy`).
-/

set_option autoImplicit false

open scoped MeasureTheory

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

/-- A linear law over `n` rounds with one real command each.  `hidden` is the subspace of readings swept
by the initial state, and `causal` says that a reading does not respond to later commands. -/
structure LinearLaw (Y : Type) [AddCommGroup Y] [Module ℝ Y] (n : ℕ) where
  base : Fin (n + 1) → Y
  forced : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → Y)
  hidden : Submodule ℝ (Fin (n + 1) → Y)
  causal : ∀ u j, (∀ i : Fin n, i.castSucc < j → u i = 0) → forced u j = 0

namespace LinearLaw

variable (L L' : LinearLaw Y n)

/-- Under the commands `u` the readings `y` occur from some initial state. -/
def Allows (u : Fin n → ℝ) (y : Fin (n + 1) → Y) : Prop := y - (L.base + L.forced u) ∈ L.hidden

/-- The records that both laws allow. -/
def Both (r : Hist Y n) : Prop :=
  L.Allows (commands r) (readings r) ∧ L'.Allows (commands r) (readings r)

/-- The hidden readings that vanish up to the reading before command `k`. -/
def unfixed (k : Fin n) : Submodule ℝ (Fin (n + 1) → Y) :=
  L.hidden ⊓ Submodule.pi {j | j ≤ k.castSucc} fun _ => ⊥

theorem both_flat : Flat (L.Both L') := by
  have key (L : LinearLaw Y n) (r s : Hist Y n) (t : ℝ) (hr : L.Allows (commands r) (readings r))
      (hs : L.Allows (commands s) (readings s)) :
      L.Allows (commands (blend n t r s)) (readings (blend n t r s)) := by
    unfold Allows at *
    convert L.hidden.add_mem (L.hidden.smul_mem (1 - t) hr) (L.hidden.smul_mem t hs) using 1
    rw [commands_blend, readings_blend, map_add, map_smul, map_smul]
    module
  exact fun r s hr hs t => ⟨key L r s t hr.1 hs.1, key L' r s t hr.2 hs.2⟩

theorem exists_both_iff (u : Fin n → ℝ) : (∃ r, L.Both L' r ∧ commands r = u) ↔
    L.base - L'.base + (L.forced - L'.forced) u ∈ L.hidden ⊔ L'.hidden := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨r, ⟨h, h'⟩, rfl⟩
    exact ⟨_, neg_mem h, _, h', by simp only [LinearMap.sub_apply]; abel⟩
  · rintro ⟨v, hv, v', hv', e⟩
    obtain ⟨r, hc, hr⟩ := exists_hist u (L'.base + L'.forced u + v')
    refine ⟨r, ⟨?_, ?_⟩, hc⟩ <;> unfold Allows <;> rw [hc, hr]
    · convert neg_mem hv using 1
      rw [LinearMap.sub_apply] at e
      rw [← eq_sub_iff_add_eq'] at e
      rw [e]; abel
    · simpa using hv'

theorem avoidsPreset_iff : AvoidsPreset Set.univ (L.Both L') ↔
    ∃ u, L.base - L'.base + (L.forced - L'.forced) u ∉ L.hidden ⊔ L'.hidden := by
  refine exists_congr fun u => ?_
  rw [← exists_both_iff]
  simp

theorem answered_subsingleton_iff (k : Fin n) (ne : ∃ r, L.Both L' r) :
    (∀ r, (answered (L.Both L') k r).Subsingleton) ↔ ∀ u : Fin n → ℝ, (∀ j < k, u j = 0) →
      (L.forced - L'.forced) u ∈ L.unfixed k ⊔ L'.unfixed k → u k = 0 := by
  have zero (L : LinearLaw Y n) {u : Fin n → ℝ} (hu : ∀ j < k, u j = 0) (j) (hj : j ≤ k.castSucc) :
      L.forced u j = 0 :=
    L.causal u j fun i hi => hu i (Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le hj))
  constructor
  · intro H u hu hm
    obtain ⟨r, hr, hr'⟩ := ne
    obtain ⟨v, ⟨hv, hv0⟩, v', ⟨hv', hv0'⟩, e⟩ := Submodule.mem_sup.1 hm
    obtain ⟨s, hc, hs⟩ := exists_hist (commands r + u) (readings r + (L'.forced u + v'))
    have e' : L'.forced u + v' = L.forced u - v := by
      rw [LinearMap.sub_apply] at e; rw [← eq_sub_iff_add_eq'] at e; rw [e]; abel
    have hP : L.Both L' s := by
      constructor <;> unfold Allows <;> rw [hc, hs, map_add]
      · rw [e']; convert sub_mem hr hv using 1; abel
      · convert add_mem hr' hv' using 1; abel
    have := H r ⟨r, ⟨hr, hr'⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩ ⟨s, hP, ⟨fun j hj => ?_, fun j hj => ?_⟩, rfl⟩
    · simpa [hc] using this
    · simp [hc, hu j hj]
    · have h0 : v' j = 0 := hv0' j hj
      simp [hs, zero L' hu j hj, h0]
  · rintro H r _ ⟨s, ⟨hs, hs'⟩, ps, rfl⟩ _ ⟨t, ⟨ht, ht'⟩, pt, rfl⟩
    have hu : ∀ j < k, (commands s - commands t) j = 0 := fun j hj => by
      simp [← ps.1 j hj, ← pt.1 j hj]
    have hy : ∀ j ≤ k.castSucc, (readings s - readings t) j = 0 := fun j hj => by
      simp [← ps.2 j hj, ← pt.2 j hj]
    refine sub_eq_zero.1 (H (commands s - commands t) hu (Submodule.mem_sup.2
      ⟨_, ⟨sub_mem ht hs, fun j hj => ?_⟩, _, ⟨sub_mem hs' ht', fun j hj => ?_⟩, ?_⟩))
    · have a := hy j hj
      have b := zero L hu j hj
      rw [map_sub] at b
      simp only [Pi.sub_apply, Pi.add_apply] at a b ⊢
      change _ = (0 : Y)
      rw [← sub_eq_zero.1 a, ← sub_eq_zero.1 b]; abel
    · have a := hy j hj
      have b := zero L' hu j hj
      rw [map_sub] at b
      simp only [Pi.sub_apply, Pi.add_apply] at a b ⊢
      change _ = (0 : Y)
      rw [← sub_eq_zero.1 a, ← sub_eq_zero.1 b]; abel
    · simp only [LinearMap.sub_apply, map_sub]; abel

theorem avoids_iff : Avoids Set.univ (L.Both L') ↔
    (∀ u, L.base - L'.base + (L.forced - L'.forced) u ∉ L.hidden ⊔ L'.hidden) ∨
    ∃ k : Fin n, ∀ u : Fin n → ℝ, (∀ j < k, u j = 0) →
      (L.forced - L'.forced) u ∈ L.unfixed k ⊔ L'.unfixed k → u k = 0 := by
  have empty : (∀ r, ¬ L.Both L' r) ↔
      ∀ u, L.base - L'.base + (L.forced - L'.forced) u ∉ L.hidden ⊔ L'.hidden := by
    simp only [← exists_both_iff]
    exact ⟨fun H _ ⟨r, hr, _⟩ => H r hr, fun H r hr => H _ ⟨r, hr, rfl⟩⟩
  rw [avoids_iff_answered_subsingleton (L.both_flat L'), ← empty]
  by_cases ne : ∃ r, L.Both L' r
  · simp only [L.answered_subsingleton_iff L' _ ne]
  · exact iff_of_true (.inl (not_exists.1 ne)) (.inl (not_exists.1 ne))

theorem exists_always_imitated_iff :
    (∃ v ∈ L.hidden, ∀ u, L'.Allows u (L.base + L.forced u + v)) ↔
      L.base - L'.base ∈ L.hidden ⊔ L'.hidden ∧ ∀ u, (L.forced - L'.forced) u ∈ L'.hidden := by
  constructor
  · rintro ⟨v, hv, H⟩
    refine ⟨Submodule.mem_sup.2 ⟨_, neg_mem hv, _, H 0, by simp; abel⟩, fun u => ?_⟩
    convert sub_mem (H u) (H 0) using 1
    simp; abel
  · rintro ⟨h, H⟩
    obtain ⟨v, hv, v', hv', e⟩ := Submodule.mem_sup.1 h
    refine ⟨-v, neg_mem hv, fun u => ?_⟩
    unfold Allows
    convert add_mem hv' (H u) using 1
    rw [← eq_sub_iff_add_eq'] at e
    rw [e, LinearMap.sub_apply]; abel

theorem random_course_separates (μ : MeasureTheory.Measure (Fin n → ℝ))
    (hμ : μ ≪ MeasureTheory.volume) (v : Fin (n + 1) → Y)
    (h : ∃ u, ¬ L'.Allows u (L.base + L.forced u + v)) :
    μ {u | L'.Allows u (L.base + L.forced u + v)} = 0 := by
  obtain ⟨u₁, h₁⟩ := h
  obtain he | ⟨u₀, h₀⟩ := {u | L'.Allows u (L.base + L.forced u + v)}.eq_empty_or_nonempty
  · rw [he, MeasureTheory.measure_empty]
  let A := AffineSubspace.mk' u₀ (L'.hidden.comap (L.forced - L'.forced))
  have hA : {u | L'.Allows u (L.base + L.forced u + v)} = A := by
    ext u
    simp only [A, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_comap, vsub_eq_sub]
    refine (Submodule.sub_mem_iff_left _ h₀).symm.trans (iff_of_eq (congrArg (· ∈ L'.hidden) ?_))
    simp only [LinearMap.sub_apply, map_sub]; abel
  rw [hA]
  refine hμ (MeasureTheory.Measure.addHaar_affineSubspace _ A fun e => h₁ ?_)
  have : u₁ ∈ (A : Set (Fin n → ℝ)) := by rw [e]; trivial
  rwa [← hA] at this

end LinearLaw

theorem hidden_gain_not_flat :
    ¬ Flat (Y := ℝ) (n := 1) fun r : ℝ × ℝ × ℝ => (∃ θ, r.2.2 = θ * r.2.1) ∧ r.2.2 = 1 := by
  intro h
  obtain ⟨⟨θ, hθ⟩, h1⟩ := h ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ((0 : ℝ), (-1 : ℝ), (1 : ℝ))
    ⟨⟨1, by norm_num⟩, rfl⟩ ⟨⟨-1, by norm_num⟩, rfl⟩ (1 / 2)
  rw [blend_one] at hθ h1
  norm_num at hθ

theorem vector_commands_no_dichotomy : ∃ P : Submodule ℝ (ℝ × (ℝ × ℝ) × ℝ),
    (∃ y, (0, (0, 0), y) ∈ P) ∧ (∃ y, (0, (0, 1), y) ∈ P) ∧ ¬ ∃ y, (0, (1, 0), y) ∈ P :=
  ⟨LinearMap.ker (.fst ℝ ℝ ℝ ∘ₗ .fst ℝ (ℝ × ℝ) ℝ ∘ₗ .snd ℝ ℝ _), ⟨0, by simp⟩, ⟨0, by simp⟩, by simp⟩

end Cascade.Inquiry.CommonExperiment.Affine
