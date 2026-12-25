import CascadeMemory.Histories.RunGrouping.Realization
import CascadeMemory.Inquiry.Wanted

/-!
# Gap sets left by a pattern with a known number of runs and an unknown offset

In a pattern of two runs the same off stretch makes the split at every offset, so if it can split gap `i` and gap `k`,
it can split any gap between them that is at least as long as the shorter of the two (`pattern_split_between`).  With
observations at 0, 2, 4 and 6, no pattern of at most two runs leaves exactly the splits at the first and the last gap
(`no_pattern_first_last`), though some pattern of unrestricted form does (`exists_pattern_offsets`).
`pattern_total_bounded` states that every family left by a pattern of `N` runs is left by one of bounded extent.
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {n : ℕ}

theorem mem_of_two_runs {T : Type*} [LinearOrder T] {P : Set T} (hP : (runs P).encard ≤ 2) {x u y p z : T} (hx : x ∈ P)
    (hy : y ∈ P) (hz : z ∈ P) (hp : p ∉ P) (hxu : x < u) (huy : u < y) (hyp : y < p) (hpz : p < z) : u ∈ P := by
  by_contra hu
  have hs : StrictMono ![x, y, z] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exacts [hxu.trans huy, hyp.trans hpz]
  have hg : gaps P ![x, y, z] = univ := by
    ext i
    simp only [mem_univ, iff_true]
    fin_cases i
    exacts [⟨u, ⟨hxu, huy⟩, hu⟩, ⟨p, ⟨hyp, hpz⟩, hp⟩]
  have h := encard_runs hs (U := P) (by intro i; fin_cases i <;> assumption)
  rw [hg, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  have h3 : ((3 : ℕ) : ℕ∞) ≤ (2 : ℕ) := le_trans (by rw [h]; exact le_trans (by norm_num) le_self_add) hP
  exact absurd (ENat.natCast_le_natCast.1 h3) (by norm_num)

theorem pattern_split_between {t : Fin (n + 1) → ℤ} (ht : StrictMono t) {P : Set ℤ} (hP : (runs P).encard ≤ 2)
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (hl : min (t i.succ - t i.castSucc) (t k.succ - t k.castSucc) ≤ t j.succ - t j.castSucc)
    (hi : ∃ o : ℤ, (∀ h, t h + o ∈ P) ∧ gaps {x | x + o ∈ P} t = {i})
    (hk : ∃ o : ℤ, (∀ h, t h + o ∈ P) ∧ gaps {x | x + o ∈ P} t = {k}) :
    ∃ o : ℤ, (∀ h, t h + o ∈ P) ∧ gaps {x | x + o ∈ P} t = {j} := by
  obtain ⟨o₁, h₁, g₁⟩ := hi
  obtain ⟨o₂, h₂, g₂⟩ := hk
  obtain ⟨p, hp, hpP⟩ : i ∈ gaps {x | x + o₁ ∈ P} t := g₁ ▸ rfl
  obtain ⟨q, hq, hqP⟩ : k ∈ gaps {x | x + o₂ ∈ P} t := g₂ ▸ rfl
  rw [mem_Ioo] at hp hq
  simp only [mem_ofPred_eq] at hpP hqP
  have hi1 := h₁ i.castSucc
  have hi2 := h₁ i.succ
  have hk1 := h₂ k.castSucc
  have hk2 := h₂ k.succ
  -- The two offsets have the same off stretch at the split: no time of `P` lies between `p` and `q`.
  have pq : ∀ y ∈ P, y < p + o₁ ↔ y < q + o₂ := by
    intro y hy
    have h1 : y ≠ p + o₁ := fun e => hpP (e ▸ hy)
    have h2 : y ≠ q + o₂ := fun e => hqP (e ▸ hy)
    constructor <;> intro h <;> by_contra hh
    · exact hqP (mem_of_two_runs hP hk1 hy hi2 hpP (by omega) (by omega) h (by omega))
    · exact hpP (mem_of_two_runs hP hi1 hy hk2 hqP (by omega) (by omega) h (by omega))
  obtain ⟨l, ⟨hlP, hlp⟩, hlm⟩ := Int.exists_greatest_of_bdd (P := fun y => y ∈ P ∧ y < p + o₁)
    ⟨p + o₁, fun y hy => hy.2.le⟩ ⟨_, hi1, by omega⟩
  obtain ⟨r, ⟨hrP, hrp⟩, hrm⟩ := Int.exists_least_of_bdd (P := fun y => y ∈ P ∧ p + o₁ < y)
    ⟨p + o₁, fun y hy => hy.2.le⟩ ⟨_, hi2, by omega⟩
  have a1 := hlm _ ⟨hi1, by omega⟩
  have a2 := hrm _ ⟨hi2, by omega⟩
  have a3 := hlm _ ⟨hk1, (pq _ hk1).2 (by omega)⟩
  have a4 := hrm _ ⟨hk2, by
    have := (pq _ hk2).not.2 (by omega)
    exact lt_of_le_of_ne (not_lt.1 this) fun e => hpP (e ▸ hk2)⟩
  have m1 : t i.succ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have m2 : t j.succ ≤ t k.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hjk)
  have m3 : t j.castSucc < t j.succ := ht j.castSucc_lt_succ
  have hrl : r - l ≤ t j.succ - t j.castSucc := le_trans (le_min (by omega) (by omega)) hl
  obtain ⟨o, b1, b2, b3, b4⟩ : ∃ o, o₂ ≤ o ∧ r ≤ t j.succ + o ∧ o ≤ o₁ ∧ t j.castSucc + o ≤ l :=
    ⟨max o₂ (r - t j.succ), le_max_left _ _, by have := le_max_right o₂ (r - t j.succ); omega,
      max_le (by omega) (by omega), by have := max_le (a := o₂) (b := r - t j.succ) (c := l - t j.castSucc)
                                        (by omega) (by omega); omega⟩
  have left : ∀ x, t 0 ≤ x → x ≤ t j.castSucc → x + o ∈ P := by
    intro x hx hxj
    have h0 := h₂ 0
    rcases eq_or_ne (x + o) (t 0 + o₂) with e | e
    · rwa [e]
    rcases eq_or_ne (x + o) l with e' | e'
    · rwa [e']
    exact mem_of_two_runs hP h0 hlP hrP hpP (by omega) (by omega) hlp hrp
  have right : ∀ x, t j.succ ≤ x → x ≤ t (Fin.last n) → x + o ∈ P := by
    intro x hx hxj
    have h0 := h₁ (Fin.last n)
    rcases eq_or_ne (x + o) (t (Fin.last n) + o₁) with e | e
    · rwa [e]
    rcases eq_or_ne (x + o) r with e' | e'
    · rwa [e']
    by_contra hu
    exact hpP (mem_of_two_runs hP hlP hrP h0 hu hlp hrp (by omega) (by omega))
  refine ⟨o, fun h => ?_, Subset.antisymm ?_ ?_⟩
  · rcases le_or_gt h j.castSucc with hh | hh
    · exact left _ (ht.monotone (Fin.zero_le _)) (ht.monotone hh)
    · exact right _ (ht.monotone (Fin.castSucc_lt_iff_succ_le.1 hh)) (ht.monotone (Fin.le_last _))
  · rintro g ⟨x, hx, hxP⟩
    rcases lt_trichotomy g j with hg | hg | hg
    · exact absurd (left x ((ht.monotone (Fin.zero_le _)).trans hx.1.le)
        (hx.2.le.trans (ht.monotone (Fin.succ_le_castSucc_iff.2 hg)))) hxP
    · exact hg
    · exact absurd (right x ((ht.monotone (Fin.succ_le_castSucc_iff.2 hg)).trans hx.1.le)
        (hx.2.le.trans (ht.monotone (Fin.le_last _)))) hxP
  · rintro _ rfl
    exact ⟨p + o₁ - o, ⟨by omega, by omega⟩, by simpa using hpP⟩

theorem no_pattern_first_last : ¬∃ P : Set ℤ, (runs P).encard ≤ 2 ∧
    {G : Set (Fin 3) | ∃ o : ℤ, (∀ h, (![0, 2, 4, 6] : Fin 4 → ℤ) h + o ∈ P) ∧
      gaps {x | x + o ∈ P} ![0, 2, 4, 6] = G} = {{0}, {2}} := by
  rintro ⟨P, hP, h⟩
  have ht : StrictMono (![0, 2, 4, 6] : Fin 4 → ℤ) := by decide
  have h1 := pattern_split_between ht hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    (h.ge (.inl rfl)) (h.ge (.inr rfl))
  have h1 : ({1} : Set (Fin 3)) ∈ ({{0}, {2}} : Set (Set (Fin 3))) := h.le h1
  simp at h1

/-- `Q` fits in `N * (2 s + 2)` slots, where `s` is the time from the first observation to the last. -/
def pattern_total_bounded : Cascade.Wanted :=
  ⟨∀ (n N : ℕ) (t : Fin (n + 1) → ℤ) (P : Set ℤ), StrictMono t → (runs P).encard = N →
    ∃ Q ⊆ Ico 0 (N * (2 * (t (Fin.last n) - t 0) + 2)), (runs Q).encard = N ∧
      {G | ∃ o : ℤ, (∀ i, t i + o ∈ Q) ∧ gaps {x | x + o ∈ Q} t = G} =
        {G | ∃ o : ℤ, (∀ i, t i + o ∈ P) ∧ gaps {x | x + o ∈ P} t = G}⟩

end Cascade.Histories.RunGrouping
