import CascadeMemory.RankedRuns.Field.ReadingDiagnoses
import CascadeMemory.RankedRuns.ChangeVersusError.Threshold

/-!
# Change, error or re-addressing: the threshold for two reports

Each of two dated reports can be kept, rejected, or re-addressed, at a price of its own, to another content about the
same time. When staying is free and both declared contents can be true, change is of least cost iff the cheapest
reconciling change is at most both error costs and the cheapest re-addressing (`changed_least_iff`), and every
explanation of least cost re-addresses some report iff re-addressing is strictly cheaper than the other three
(`readdress_forced_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.TwoReport

open Field.Readings

variable {W : Type*} (c : W → W → ℕ∞) (ψ ψ' φ φ' : Set W) (e r : Bool → ℕ∞)

/-- What a report says when kept as declared (`none`), re-addressed (`some true`) or rejected (`some false`). -/
def readAs (A A' : Set W) : Option Bool → Set W
  | none => A
  | some true => A'
  | some false => Set.univ

/-- Cost of a run with a reading of each report: `false` is the report about time `0`, with declared content `ψ` and
re-addressed content `ψ'`, and `true` the one about time `1`, with `φ` and `φ'`. -/
noncomputable def readdressedCost : Run W 1 × (Bool → Option Bool) → ℕ∞ :=
  readingsCost (stepCost (law c)) (modePrice
    (fun | false, k => {h | h 0 ∈ readAs ψ ψ' k} | true, k => {h | h 1 ∈ readAs φ φ' k})
    fun j m => if m then r j else e j)

/-- Least cost of an explanation that re-addresses some report and rejects none. -/
noncomputable def readdressGap : ℕ∞ :=
  min (r false + gap c ψ' φ) (min (r true + gap c ψ φ') (r false + r true + gap c ψ' φ'))

variable {c ψ ψ' φ φ' e r}

theorem iInf_readdressedCost (σ : Bool → Option Bool) :
    ⨅ h, readdressedCost c ψ ψ' φ φ' e r (h, σ) =
      (σ false).elim 0 (fun m => if m then r false else e false) +
        (σ true).elim 0 (fun m => if m then r true else e true) +
        gap c (readAs ψ ψ' (σ false)) (readAs φ φ' (σ true)) := by
  have hs (h : Run W 1) : stepCost (law c) h = c (h 0) (h 1) := by simp [stepCost, law]
  apply le_antisymm
  · rcases gap_cases (c := c) (readAs ψ ψ' (σ false)) (readAs φ φ' (σ true)) with h | ⟨a, ha, b, hb, h⟩
    · simp [h]
    · refine (iInf_le _ (run2 a b)).trans (le_of_eq ?_)
      rw [← h]
      simp [readdressedCost, readingsCost, modePrice, hs, run2, ha, hb]
      ac_rfl
  · refine le_iInf fun h => ?_
    simp only [readdressedCost, readingsCost, modePrice, hs, Fintype.sum_bool, Set.mem_ofPred_eq]
    by_cases h0 : h 0 ∈ readAs ψ ψ' (σ false) <;> by_cases h1 : h 1 ∈ readAs φ φ' (σ true) <;> simp only [h0, h1,
      if_true, if_false, add_top, top_add, le_top]
    exact (add_le_add le_rfl (gap_le h0 h1)).trans_eq (by ac_rfl)

theorem exists_least_reading_iff [Nonempty W] (D : Set (Bool → Option Bool)) :
    (∃ x, x.2 ∈ D ∧ ∀ y, readdressedCost c ψ ψ' φ φ' e r x ≤ readdressedCost c ψ ψ' φ φ' e r y) ↔
      ∃ σ ∈ D, ∀ τ, ⨅ h, readdressedCost c ψ ψ' φ φ' e r (h, σ) ≤ ⨅ h, readdressedCost c ψ ψ' φ φ' e r (h, τ) := by
  constructor
  · rintro ⟨⟨h, σ⟩, hD, H⟩
    exact ⟨σ, hD, fun τ => (iInf_le _ h).trans (le_iInf fun h' => H (h', τ))⟩
  · rintro ⟨σ, hD, H⟩
    obtain ⟨h, hh⟩ := ciInf_mem fun h => readdressedCost c ψ ψ' φ φ' e r (h, σ)
    exact ⟨(h, σ), hD, fun y => hh.le.trans ((H y.2).trans (iInf_le _ y.1))⟩

theorem min_le_iInf_readdressedCost (σ : Bool → Option Bool) :
    min (gap c ψ φ) (min (e false) (min (e true) (readdressGap c ψ ψ' φ φ' r))) ≤
      ⨅ h, readdressedCost c ψ ψ' φ φ' e r (h, σ) := by
  rw [iInf_readdressedCost]
  rcases σ false with _ | _ | _ <;> rcases σ true with _ | _ | _ <;> simp [readAs, readdressGap, add_assoc]
  exact .inr (.inr (.inl (le_add_self.trans' le_self_add)))

theorem gap_univ_left (hc : ∀ w, c w w = 0) (hφ : φ.Nonempty) : gap c Set.univ φ = 0 :=
  let ⟨_, h⟩ := hφ; gap_eq_zero_of_refl hc (Set.mem_univ _) h

theorem gap_univ_right (hc : ∀ w, c w w = 0) (hψ : ψ.Nonempty) : gap c ψ Set.univ = 0 :=
  let ⟨_, h⟩ := hψ; gap_eq_zero_of_refl hc h (Set.mem_univ _)

section Free

variable (hc : ∀ w, c w w = 0) (hψ : ψ.Nonempty) (hφ : φ.Nonempty)

include hc hψ hφ

theorem changed_least_iff :
    (∃ h, ∀ y, readdressedCost c ψ ψ' φ φ' e r (h, fun _ => none) ≤ readdressedCost c ψ ψ' φ φ' e r y) ↔
      gap c ψ φ ≤ min (e false) (min (e true) (readdressGap c ψ ψ' φ φ' r)) := by
  have : Nonempty W := ⟨hψ.some⟩
  refine Iff.trans ⟨fun ⟨h, H⟩ => ⟨(h, _), rfl, H⟩, fun ⟨⟨h, _⟩, rfl, H⟩ => ⟨h, H⟩⟩
    ((exists_least_reading_iff {fun _ => none}).trans ?_)
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [show ⨅ h, readdressedCost c ψ ψ' φ φ' e r (h, fun _ => none) = gap c ψ φ by simp [iInf_readdressedCost, readAs]]
  constructor
  · intro H
    simp only [iInf_readdressedCost] at H
    have h1 := H fun b => if b then none else some false
    have h2 := H fun b => if b then some false else none
    have h3 := H fun b => if b then none else some true
    have h4 := H fun b => if b then some true else none
    have h5 := H fun _ => some true
    simp only [readAs, if_true, Bool.false_eq_true, if_false, Option.elim_none, Option.elim_some, zero_add, add_zero,
      gap_univ_left hc hφ, gap_univ_right hc hψ] at h1 h2 h3 h4 h5
    exact le_min h1 (le_min h2 (le_min h3 (le_min h4 h5)))
  · exact fun H τ => (le_min le_rfl H).trans (min_le_iInf_readdressedCost τ)

theorem readdress_forced_iff :
    (∀ x, (∀ y, readdressedCost c ψ ψ' φ φ' e r x ≤ readdressedCost c ψ ψ' φ φ' e r y) → ∃ j, x.2 j = some true) ↔
      readdressGap c ψ ψ' φ φ' r < min (gap c ψ φ) (min (e false) (e true)) := by
  have : Nonempty W := ⟨hψ.some⟩
  have hD := exists_least_reading_iff (c := c) (ψ := ψ) (ψ' := ψ') (φ := φ) (φ' := φ') (e := e) (r := r)
    {σ | ∀ j, σ j ≠ some true}
  rw [← not_iff_not, not_lt]
  push Not
  refine Iff.trans ⟨fun ⟨x, h, h'⟩ => ⟨x, h', h⟩, fun ⟨x, h, h'⟩ => ⟨x, h', h⟩⟩ (hD.trans ?_)
  simp only [iInf_readdressedCost]
  constructor
  · rintro ⟨σ, hσ, H⟩
    have h3 := H fun b => if b then none else some true
    have h4 := H fun b => if b then some true else none
    have h5 := H fun _ => some true
    simp only [readAs, if_true, Bool.false_eq_true, if_false, Option.elim_none, Option.elim_some, zero_add, add_zero]
      at h3 h4 h5
    refine le_trans ?_ (le_min h3 (le_min h4 h5))
    have h0 := hσ false
    have h1 := hσ true
    revert h0 h1
    rcases σ false with _ | _ | _ <;> rcases σ true with _ | _ | _ <;> simp [add_assoc]
  · intro hle
    have key τ := min_le_iInf_readdressedCost (c := c) (ψ := ψ) (ψ' := ψ') (φ := φ) (φ' := φ') (e := e) (r := r) τ
    simp only [iInf_readdressedCost] at key
    have key' τ := (le_min (min_le_left _ _) (le_min ((min_le_right _ _).trans (min_le_left _ _))
      (le_min ((min_le_right _ _).trans (min_le_right _ _)) hle))).trans (key τ)
    rcases min_choice (gap c ψ φ) (min (e false) (e true)) with h | h <;> [skip;
      rcases min_choice (e false) (e true) with h' | h']
    · exact ⟨fun _ => none, by simp, fun τ => by have := key' τ; rw [h] at this; simpa [readAs] using this⟩
    · exact ⟨fun b => if b then none else some false, by simp, fun τ => by
        have := key' τ; rw [h, h'] at this; simpa [readAs, gap_univ_left hc hφ] using this⟩
    · exact ⟨fun b => if b then some false else none, by simp, fun τ => by
        have := key' τ; rw [h, h'] at this; simpa [readAs, gap_univ_right hc hψ] using this⟩

end Free

end Cascade.RankedRuns.TwoReport
