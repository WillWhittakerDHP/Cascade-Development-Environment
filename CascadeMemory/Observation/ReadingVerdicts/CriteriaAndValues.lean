import CascadeMemory.Observation.ReadingVerdicts.Settlement

/-!
# A criterion, its value, and the evidence

Evidence settles every criterion of a class that separates points, such as the equalities, the thresholds or the bands
of a line, only by settling the value (`settledAt_all_iff_subsingleton`).

* A nonempty interval of possible values is accepted by a band iff it lies inside (`band_accept_iff`), and is open for
  the band when only its upper end lies above (`band_open`).  If more than one value is possible, equality with a
  nominal value is open iff that value is possible (`nominal_open_iff`).
* The convex hull of a set of reals answers all band questions as the set itself does iff the set is convex
  (`band_fields_agree_iff`).
* With values that differ in kind from one organization to another, a criterion is settled iff it is settled in each
  organization and with the same answer (`settledAt_sigma_iff`).
* Without a common regime or a common subject two readings leave every change between two dates possible, and so they do
  without a common unit when both are positive (`change_free`).
* Among the pairs `(p, q)` with `q` true, the law `¬ q` leaves none, and the narrower law `p → ¬ q` leaves those with
  `¬ p` (`inconsistent_then_accept`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts

open Set

theorem settledAt_all_iff_subsingleton {X W V : Type*} {Γ : Set X} {P : X → W → Prop} {f : X → V} {w : W}
    {𝒞 : Set (Set V)} (h𝒞 : ∀ a b, a ≠ b → ∃ C ∈ 𝒞, ¬ (a ∈ C ↔ b ∈ C)) :
    (∀ C ∈ 𝒞, SettledAt Γ P f C w) ↔ (values Γ P f w).Subsingleton := by
  refine ⟨fun h a ha b hb => by_contra fun hab => ?_, fun h C _ => ?_⟩
  · obtain ⟨C, hC, hn⟩ := h𝒞 a b hab
    exact hn ((h C hC).elim (fun h => iff_of_true (h ha) (h hb)) fun h => iff_of_false (h ha) (h hb))
  · rcases h.eq_empty_or_singleton with e | ⟨v, e⟩ <;> simp [SettledAt, e, em]

/-! ## Bands and nominal values -/

theorem band_accept_iff {a b L U : ℝ} (hab : a ≤ b) : IsAccept (Icc a b) (Icc L U) ↔ L ≤ a ∧ b ≤ U := by
  simp [IsAccept, hab, Icc_subset_Icc_iff hab]

theorem band_open {a b L U : ℝ} (hL : L ≤ a) (haU : a ≤ U) (hU : U < b) :
    ReadingVerdicts.IsOpen (Icc a b) (Icc L U) :=
  ⟨⟨a, ⟨le_rfl, haU.trans hU.le⟩, hL, haU⟩, b, ⟨haU.trans hU.le, le_rfl⟩, fun h => hU.not_ge h.2⟩

theorem nominal_open_iff {V : Type*} {S : Set V} (hS : S.Nontrivial) {n : V} :
    ReadingVerdicts.IsOpen S {n} ↔ n ∈ S := by
  refine ⟨fun ⟨⟨_, h, e⟩, _⟩ => e ▸ h, fun h => ⟨⟨n, h, rfl⟩, ?_⟩⟩
  obtain ⟨m, hm, hne⟩ := hS.exists_ne n
  exact ⟨m, hm, hne⟩

theorem band_fields_agree_iff {S : Set ℝ} :
    (∀ L U, answerField (convexHull ℝ S) (Icc L U) = answerField S (Icc L U)) ↔ Convex ℝ S := by
  refine ⟨fun h => ?_, fun h L U => by rw [h.convexHull_eq]⟩
  refine convexHull_eq_self.1 ((subset_convexHull ℝ S).antisymm' fun c hc => ?_)
  obtain ⟨s, hs, e⟩ := (h c c ▸ ⟨c, hc, rfl⟩ : (c ∈ Icc c c) ∈ answerField S (Icc c c))
  have hsc : s ∈ Icc c c := e.mpr ⟨le_rfl, le_rfl⟩
  exact le_antisymm hsc.2 hsc.1 ▸ hs

/-! ## Values of different kinds -/

theorem settledAt_sigma_iff {ι W : Type*} {X V : ι → Type*} {Γ : Set (Σ i, X i)} {P : (Σ i, X i) → W → Prop}
    {f : ∀ i, X i → V i} {C : ∀ i, Set (V i)} {w : W} :
    SettledAt Γ P (Sigma.map id f) {v | v.2 ∈ C v.1} w ↔
      (∀ i, values (Sigma.mk i ⁻¹' Γ) (fun x => P ⟨i, x⟩) (f i) w ⊆ C i) ∨
        ∀ i, values (Sigma.mk i ⁻¹' Γ) (fun x => P ⟨i, x⟩) (f i) w ⊆ (C i)ᶜ := by
  simp only [SettledAt, values, image_subset_iff]
  exact or_congr ⟨fun h i x hx => h hx, fun h x hx => h x.1 hx⟩ ⟨fun h i x hx => h hx, fun h x hx => h x.1 hx⟩

/-! ## Comparisons across dates

In the second clause of `change_free`, `x j i` is the value of body `j` at date `i`, body `i` is read at date `i`, and
both bodies change by `d`.  In the third the units are unknown positive gains `a i`. -/

theorem change_free (w : Fin 2 → ℝ) (d : ℝ) :
    (∃ v e : Fin 2 → ℝ, (∀ i, v i + e i = w i) ∧ v 1 - v 0 = d) ∧
      (∃ x : Fin 2 → Fin 2 → ℝ, (∀ i, x i i = w i) ∧ ∀ j, x j 1 - x j 0 = d) ∧
      ((∀ i, 0 < w i) → ∃ v a : Fin 2 → ℝ, (∀ i, 0 < a i ∧ a i * v i = w i) ∧ v 1 - v 0 = d) := by
  refine ⟨⟨![0, d], ![w 0, w 1 - d], by simp [Fin.forall_fin_two], by simp⟩,
    ⟨![![w 0, w 0 + d], ![w 1 - d, w 1]], by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two]⟩, fun hw => ?_⟩
  have h0 : 0 < |d| + 1 := by positivity
  have h1 : 0 < |d| + 1 + d := by linarith [neg_abs_le d]
  exact ⟨![|d| + 1, |d| + 1 + d], ![w 0 / (|d| + 1), w 1 / (|d| + 1 + d)],
    by simp [Fin.forall_fin_two, hw, h0, h1, h0.ne', h1.ne'], by simp⟩

/-! ## A narrowed law -/

theorem inconsistent_then_accept :
    IsInconsistent {x : Bool × Bool | x.2 = true ∧ x.2 = false} ∧
      IsAccept {x : Bool × Bool | x.2 = true ∧ (x.1 = true → x.2 = false)} {x | x.1 = false} := by
  refine ⟨?_, ⟨(false, true), by simp⟩, ?_⟩
  · ext ⟨p, q⟩; cases q <;> simp
  · rintro ⟨p, q⟩ ⟨rfl, h⟩; cases p <;> simp_all

end Cascade.Observation.ReadingVerdicts
