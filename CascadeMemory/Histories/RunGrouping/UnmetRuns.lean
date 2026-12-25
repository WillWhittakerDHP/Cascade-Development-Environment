import CascadeMemory.Histories.RunGrouping.Runs

/-!
# Runs that no observation met

If every off stretch is at most `M` long, a run lies between any two off times further apart than `M`
(`exists_run_between`).  Length here is the difference of the end times, so in slots a stretch of `k` slots has length
`k - 1`: "at most `K` slots off" is the hypothesis with `M = K - 1`, and then more than `K` slots between two runs force
a run between them.  Observations further apart than `M` need not have an unmet run between them, even when the gap is
interrupted: a history on at every slot but 5, observed at 0 and 10, has two runs, both met
(`long_interrupted_gap_all_met`).  In slots, a gap with `L ≥ 1` interior slots contains at most
`⌈(L - 2) / 2⌉ = (L - 1) / 2` runs (`encard_runs_between_le`), and this many is possible
(`exists_encard_runs_between_eq`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

theorem exists_run_between {T : Type*} [LinearOrder T] [Sub T] {U : Set T} {M p q : T}
    (hM : ∀ a b, a ≤ b → Icc a b ⊆ Uᶜ → b - a ≤ M) (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≤ q) (hl : M < q - p) :
    ∃ r ∈ runs U, r ⊆ Ioo p q := by
  obtain ⟨x, hx, hxU⟩ : ∃ x ∈ Icc p q, x ∈ U := by
    by_contra h
    push Not at h
    exact (hM p q hpq h).not_gt hl
  refine ⟨_, ⟨x, hxU, rfl⟩, fun y hy => ⟨?_, ?_⟩⟩ <;> by_contra h
  · exact hp (hy (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, hx.1⟩)))
  · exact hq (hy (mem_uIcc.2 (Or.inl ⟨hx.2, not_lt.1 h⟩)))

theorem long_interrupted_gap_all_met :
    (∀ a b : ℕ, a ≤ b → Icc a b ⊆ {x | x ≠ 5}ᶜ → b - a ≤ 0) ∧
      gaps {x : ℕ | x ≠ 5} ![0, 10] = univ ∧ runs {x : ℕ | x ≠ 5} = met {x : ℕ | x ≠ 5} ![0, 10] := by
  refine ⟨fun a b hab h => ?_, ?_, Subset.antisymm ?_ ?_⟩
  · have ha := h (left_mem_Icc.2 hab)
    have hb := h (right_mem_Icc.2 hab)
    simp at ha hb
    omega
  · ext i
    fin_cases i
    simp only [gaps, mem_univ, iff_true]
    exact ⟨5, ⟨by simp, by simp⟩, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx : x ≠ 5 := hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨0, ⟨0, rfl⟩, ordConnectedComponent_eq fun y hy => ?_⟩
      simp only [mem_uIcc, mem_ofPred_eq] at *; omega
    · refine ⟨10, ⟨1, rfl⟩, ordConnectedComponent_eq fun y hy => ?_⟩
      simp only [mem_uIcc, mem_ofPred_eq] at *; omega
  · exact image_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)

theorem encard_runs_between_le {U : Set ℕ} {a L : ℕ} (ha : a ∈ U) (hb : a + L + 1 ∈ U) :
    {r ∈ runs U | r ⊆ Ioo a (a + L + 1)}.encard ≤ ((L - 1) / 2 : ℕ) := by
  -- A run in the gap starts after an off slot and ends before one; two runs start at least two slots apart.
  have start : ∀ r ∈ {r ∈ runs U | r ⊆ Ioo a (a + L + 1)},
      r = U.ordConnectedComponent (sInf r) ∧ a + 2 ≤ sInf r ∧ sInf r < a + L ∧ sInf r ∈ U ∧ sInf r - 1 ∉ U := by
    rintro _ ⟨⟨x, hx, rfl⟩, hr⟩
    set r := U.ordConnectedComponent x with hrd
    have hm : sInf r ∈ r := Nat.sInf_mem ⟨x, self_mem_ordConnectedComponent.2 hx⟩
    have hrm : r = U.ordConnectedComponent (sInf r) := ordConnectedComponent_eq hm
    have hmU := ordConnectedComponent_subset hm
    have h1 := hr hm
    rw [mem_Ioo] at h1
    have grow : ∀ y ∈ U, (y + 1 = sInf r ∨ y = sInf r + 1) → y ∈ r := fun y hy h => by
      rw [hrm]
      intro z hz
      obtain rfl | rfl : z = y ∨ z = sInf r := by rw [mem_uIcc] at hz; omega
      exacts [hy, hmU]
    have h2 : sInf r - 1 ∉ U := fun h => by
      have := Nat.sInf_le (grow _ h (Or.inl (by omega)))
      omega
    refine ⟨hrm, ?_, ?_, hmU, h2⟩
    · by_contra h
      exact h2 (by rwa [show sInf r - 1 = a by omega])
    · by_contra h
      have := hr (grow (a + L + 1) hb (Or.inr (by omega)))
      exact lt_irrefl _ this.2
  calc _ ≤ (Finset.Icc 1 ((L - 1) / 2) : Set ℕ).encard := by
        refine encard_le_encard_of_injOn (f := fun r => (sInf r - a) / 2) (fun r hr => ?_) fun r hr s hs e => ?_
        · obtain ⟨-, h1, h2, -⟩ := start r hr
          simp only [Finset.coe_Icc, mem_Icc]
          omega
        · obtain ⟨er, h1, -, h2, h3⟩ := start r hr
          obtain ⟨es, h4, -, h5, h6⟩ := start s hs
          have : sInf r = sInf s := by
            by_contra hne
            dsimp only at e
            rcases lt_or_gt_of_ne hne with h | h
            · exact h6 (by rwa [show sInf s - 1 = sInf r by omega])
            · exact h3 (by rwa [show sInf r - 1 = sInf s by omega])
          rw [er, es, this]
    _ = _ := by rw [encard_coe_eq_coe_finsetCard]; simp

theorem exists_encard_runs_between_eq (L : ℕ) : ∃ U : Set ℕ, 0 ∈ U ∧ 0 + L + 1 ∈ U ∧
    {r ∈ runs U | r ⊆ Ioo 0 (0 + L + 1)}.encard = ((L - 1) / 2 : ℕ) := by
  let U : Set ℕ := {x | (x % 2 = 0 ∧ x < L) ∨ x = L + 1 ∨ x = 0}
  have h0 : 0 ∈ U := Or.inr (Or.inr rfl)
  have hL : 0 + L + 1 ∈ U := Or.inr (Or.inl (by omega))
  refine ⟨U, h0, hL, le_antisymm (encard_runs_between_le h0 hL) ?_⟩
  calc _ = ((fun k : ℕ => ({2 * k} : Set ℕ)) '' (Finset.Icc 1 ((L - 1) / 2) : Set ℕ)).encard := by
        rw [Function.Injective.encard_image fun i j h => by simpa using h, encard_coe_eq_coe_finsetCard]; simp
    _ ≤ _ := encard_le_encard ?_
  rintro _ ⟨k, hk, rfl⟩
  simp only [Finset.coe_Icc, mem_Icc] at hk
  refine ⟨⟨2 * k, Or.inl (by omega), ?_⟩, by rintro _ rfl; rw [mem_Ioo]; omega⟩
  refine Subset.antisymm (fun y hy => ?_) (by rintro _ rfl; simp [U]; omega)
  by_contra hne
  have hne : y ≠ 2 * k := hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hy (mem_uIcc.2 (Or.inr ⟨(by omega : y ≤ 2 * k - 1), by omega⟩))
    simp only [U, mem_ofPred_eq] at this; omega
  · have := hy (mem_uIcc.2 (Or.inl ⟨by omega, (by omega : 2 * k + 1 ≤ y)⟩))
    simp only [U, mem_ofPred_eq] at this; omega

end Cascade.Histories.RunGrouping
