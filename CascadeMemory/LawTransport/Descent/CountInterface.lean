import Mathlib
import CascadeMemory.LawTransport.Descent.Basic

/-!
# Counting the marked constituents of the groups

Constituents `C` (finite) are partitioned into groups by `γ : C → G`; a configuration `x : C → Bool` marks some of
them. The law `AtMostOne` says at most one constituent is marked; it is a condition on the counts
`cnt γ x g = #{c | γ c = g ∧ x c}` (`atMostOne_iff_sum_cnt`). `truncCount` and `occurs` are two summaries of the counts.

On configurations `c : G → ℕ` of group counts the law is `∑ c ≤ 1`, and each count is read through one summary `s`.  On
a background that need only contain the two-group configurations with counts `≤ 2` at one group and `≤ 1` at another,
descent forces `s` to be injective on `{0, 1, 2}` (`separates_of_descends`); such is the background of counts up to a
cap that is at least 2 at one group and at least 1 at another (`separates_of_descends_capped`).  With a single group the
law descends along `n ↦ decide (2 ≤ n)`, which identifies `0` and `1` (`countLaw_descends_one_group`).
-/

namespace Cascade.LawTransport

open Set

namespace Counts

/-! ## Constituent level -/

section Constituents

variable {C G : Type*} [Fintype C] [DecidableEq G]

/-- Number of marked constituents in group `g`. -/
def cnt (γ : C → G) (x : C → Bool) (g : G) : ℕ :=
  (Finset.univ.filter fun c => γ c = g ∧ x c = true).card

/-- At most one constituent is marked. -/
def AtMostOne : Set (C → Bool) := {x | (Finset.univ.filter fun c => x c = true).card ≤ 1}

theorem card_eq_sum_cnt [Fintype G] (γ : C → G) (x : C → Bool) :
    (Finset.univ.filter fun c => x c = true).card = ∑ g, cnt γ x g := by
  rw [Finset.card_eq_sum_card_fiberwise (f := γ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold cnt
  rw [Finset.filter_filter]
  congr 1
  ext c
  simp [and_comm]

theorem atMostOne_iff_sum_cnt [Fintype G] (γ : C → G) (x : C → Bool) :
    x ∈ AtMostOne ↔ ∑ g, cnt γ x g ≤ 1 := by
  show _ ≤ 1 ↔ _
  rw [card_eq_sum_cnt γ x]

/-- Per-group count truncated at 2. -/
def truncCount (γ : C → G) (x : C → Bool) : G → ℕ := fun g => min (cnt γ x g) 2

/-- Per-group occurrence flag. -/
def occurs (γ : C → G) (x : C → Bool) : G → Bool := fun g => decide (0 < cnt γ x g)

theorem occurs_eq_true_iff (γ : C → G) (x : C → Bool) (g : G) :
    occurs γ x g = true ↔ ∃ c, γ c = g ∧ x c = «true» := by
  simp [occurs, cnt, Finset.card_pos, Finset.filter_nonempty_iff]

theorem cnt_indicator [DecidableEq C] (γ : C → G) (T : Finset C) (g : G) :
    cnt γ (fun e => decide (e ∈ T)) g = (T.filter fun e => γ e = g).card := by
  unfold cnt
  congr 1
  ext e
  simp [and_comm]

end Constituents

/-! ## Count level -/

section CountLevel

variable {G : Type*} [Fintype G] [DecidableEq G] {S : Type*}

/-- The law on group counts: total at most one. -/
def CountLaw (G : Type*) [Fintype G] : Set (G → ℕ) := {c | ∑ g, c g ≤ 1}

/-- Backgrounds in which group `g` can reach counts up to `cap g`. -/
def capped (cap : G → ℕ) : Set (G → ℕ) := {c | ∀ g, c g ≤ cap g}

/-- Two-group configuration: `a` at `g₁`, `b` at `g₂`, `0` elsewhere. -/
def pair (g₁ g₂ : G) (a b : ℕ) : G → ℕ :=
  fun g => if g = g₁ then a else if g = g₂ then b else 0

theorem sum_pair {g₁ g₂ : G} (h : g₁ ≠ g₂) (a b : ℕ) : ∑ g, pair g₁ g₂ a b g = a + b := by
  have : pair g₁ g₂ a b = fun g => (if g = g₁ then a else 0) + (if g = g₂ then b else 0) := by
    funext g
    unfold pair
    by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂
    · exact absurd (h1.symm.trans h2) h
    · simp [h1, h2, h, Ne.symm h]
    · simp [h1, h2, h, Ne.symm h]
    · simp [h1, h2, h, Ne.symm h]
  rw [this, Finset.sum_add_distrib]
  simp

theorem pair_mem_capped {cap : G → ℕ} {g₁ g₂ : G} {a m : ℕ} (ha : a ≤ cap g₁)
    (hm : m ≤ cap g₂) : pair g₁ g₂ a m ∈ capped cap := by
  intro g
  unfold pair
  by_cases h1 : g = g₁
  · rw [if_pos h1, h1]; exact ha
  · rw [if_neg h1]
    by_cases h2 : g = g₂
    · rw [if_pos h2, h2]; exact hm
    · rw [if_neg h2]; exact Nat.zero_le _

theorem separates_iff (s : ℕ → S) :
    (∀ a b, s a = s b → min a 2 = min b 2) ↔
      s 0 ≠ s 1 ∧ ∀ n, 2 ≤ n → s 0 ≠ s n ∧ s 1 ≠ s n := by
  constructor
  · intro H
    refine ⟨fun e => by have := H 0 1 e; omega, fun n hn => ⟨fun e => ?_, fun e => ?_⟩⟩
    · have := H 0 n e; omega
    · have := H 1 n e; omega
  · rintro ⟨h01, h2⟩ a b hab
    have cls : ∀ n, n = 0 ∨ n = 1 ∨ 2 ≤ n := by intro n; omega
    rcases cls a with rfl | rfl | ha <;> rcases cls b with rfl | rfl | hb
    · rfl
    · exact absurd hab h01
    · exact absurd hab (h2 _ hb).1
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab (h2 _ hb).2
    · exact absurd hab.symm (h2 _ ha).1
    · exact absurd hab.symm (h2 _ ha).2
    · omega

theorem min_two_eq_of_descends {Γ : Set (G → ℕ)} {s : ℕ → S} {g₁ g₂ : G} (hg : g₁ ≠ g₂)
    (hd : Descends Γ (fun c => s ∘ c) (CountLaw G)) {a b : ℕ}
    (hmem : ∀ m, m ≤ 1 → pair g₁ g₂ a m ∈ Γ ∧ pair g₁ g₂ b m ∈ Γ) (hs : s a = s b) :
    min a 2 = min b 2 := by
  obtain ⟨L', hL'⟩ := hd
  have key : ∀ m, m ≤ 1 → (a + m ≤ 1 ↔ b + m ≤ 1) := by
    intro m hm
    have e : s ∘ pair g₁ g₂ a m = s ∘ pair g₁ g₂ b m := by
      funext g
      simp only [Function.comp, pair]
      by_cases h1 : g = g₁
      · simp only [if_pos h1]; exact hs
      · simp only [if_neg h1]
    have k1 := hL' _ (hmem m hm).1
    have k2 := hL' _ (hmem m hm).2
    simp only [CountLaw, mem_setOf_eq, sum_pair hg] at k1 k2
    rw [k1, k2, e]
  have k0 := key 0 (by omega)
  have k1 := key 1 le_rfl
  have e0 : (a = 0 ↔ b = 0) :=
    ⟨fun h => by have := k1.1 (by omega); omega, fun h => by have := k1.2 (by omega); omega⟩
  have e1 : (a ≤ 1 ↔ b ≤ 1) :=
    ⟨fun h => by have := k0.1 (by omega); omega, fun h => by have := k0.2 (by omega); omega⟩
  by_cases ha0 : a = 0
  · have := e0.1 ha0; omega
  · have hb0 : b ≠ 0 := fun h => ha0 (e0.2 h)
    by_cases ha1 : a ≤ 1
    · have := e1.1 ha1; omega
    · have : ¬ b ≤ 1 := fun h => ha1 (e1.2 h)
      omega

theorem separates_of_descends {Γ : Set (G → ℕ)} {s : ℕ → S} {g₁ g₂ : G} (hg : g₁ ≠ g₂)
    (hreal : ∀ a, a ≤ 2 → ∀ m, m ≤ 1 → pair g₁ g₂ a m ∈ Γ)
    (hd : Descends Γ (fun c => s ∘ c) (CountLaw G)) :
    s 0 ≠ s 1 ∧ s 0 ≠ s 2 ∧ s 1 ≠ s 2 := by
  have H : ∀ a b, a ≤ 2 → b ≤ 2 → s a = s b → min a 2 = min b 2 := fun a b ha hb =>
    min_two_eq_of_descends hg hd fun m hm => ⟨hreal a ha m hm, hreal b hb m hm⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := H 0 1 (by omega) (by omega) e; omega
  · have := H 0 2 (by omega) (by omega) e; omega
  · have := H 1 2 (by omega) (by omega) e; omega

theorem separates_of_descends_capped {s : ℕ → S} {cap : G → ℕ} {g₁ g₂ : G} (hg : g₁ ≠ g₂)
    (hc₁ : 2 ≤ cap g₁) (hc₂ : 1 ≤ cap g₂)
    (hd : Descends (capped cap) (fun c => s ∘ c) (CountLaw G)) :
    s 0 ≠ s 1 ∧ s 0 ≠ s 2 ∧ s 1 ≠ s 2 :=
  separates_of_descends hg
    (fun _ ha _ hm => pair_mem_capped (ha.trans hc₁) (hm.trans hc₂)) hd

theorem countLaw_descends_one_group :
    Descends univ (fun c : Unit → ℕ => (fun n => decide (2 ≤ n)) ∘ c) (CountLaw Unit) ∧
      (fun n : ℕ => decide (2 ≤ n)) 0 = (fun n : ℕ => decide (2 ≤ n)) 1 := by
  refine ⟨⟨{t | t () = false}, fun c _ => ?_⟩, rfl⟩
  show ∑ g, c g ≤ 1 ↔ decide (2 ≤ c ()) = false
  simp only [Fintype.univ_unit, Finset.sum_singleton, decide_eq_false_iff_not, not_le]
  constructor <;> intro h <;> omega

end CountLevel

end Counts

end Cascade.LawTransport
