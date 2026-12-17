import Mathlib
import Research.LawTransport.Basic
import Research.LawTransport.PipesOutlets

/-!
# The minimal count interface for "at most one" (B025, target B)

Constituents `C` (finite) are partitioned into groups by `γ : C → G`; a configuration
`x : C → Bool` marks which constituents satisfy the predicate. The law `AtMostOne` says at most
one constituent is marked. Each group is summarized by a uniform summary `s` of its count
`cnt γ x g = #{c | γ c = g ∧ x c}`.

* B1 `atMostOne_descends_truncCount`: the law descends along `g ↦ min (cnt g) 2`.
* B2 `not_descends_occurs`: it does not descend along the occurrence flag `g ↦ (0 < cnt g)`
  when some group has two constituents; `descends_occurs_of_injective`: it does when every
  group has at most one.
* B3, count level (`countLaw_descends_iff`, `countLaw_descends_iff_separates`): on
  configurations `c : G → ℕ` of group counts with at least two groups, the law `∑ c ≤ 1`
  descends along `c ↦ s ∘ c` iff `min (·) 2` factors through `s`, iff `s 0 ≠ s 1` and
  `s 0 ≠ s n`, `s 1 ≠ s n` for all `n ≥ 2`.
  `separates_of_descends` (any background realizing the two-group configurations with counts
  `≤ 2` at one group and `≤ 1` at another): descent forces `s` injective on `{0, 1, 2}`;
  `separates_of_descends_capped` is the capped-count instance.
* B3, constituent level (`separates_of_descends_constituents`): if one group has at least two
  constituents and another at least one, descent along `x ↦ s ∘ cnt γ x` forces
  `s 0 ≠ s 1`, `s 0 ≠ s 2`, `s 1 ≠ s 2`; `descends_of_factor_constituents` is the converse
  (any `s` through which `min (·) 2` factors).
-/

namespace LawTransport

open Set

namespace Counts

/-- Truncating each term at 2 does not change whether a sum of naturals is at most one. -/
theorem sum_min_two_le_one_iff {G : Type*} (s : Finset G) (c : G → ℕ) :
    ∑ g ∈ s, min (c g) 2 ≤ 1 ↔ ∑ g ∈ s, c g ≤ 1 := by
  constructor
  · intro h
    have hle : ∀ g ∈ s, c g ≤ 1 := fun g hg => by
      have h1 : min (c g) 2 ≤ ∑ g ∈ s, min (c g) 2 :=
        Finset.single_le_sum (f := fun g => min (c g) 2) (fun _ _ => Nat.zero_le _) hg
      omega
    calc ∑ g ∈ s, c g = ∑ g ∈ s, min (c g) 2 :=
          Finset.sum_congr rfl fun g hg => by have := hle g hg; omega
      _ ≤ 1 := h
  · intro h
    exact (Finset.sum_le_sum fun g _ => min_le_left _ _).trans h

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

/-- **B1.** At-most-one descends along the per-group truncated count. -/
theorem atMostOne_descends_truncCount [Fintype G] (γ : C → G) :
    Descends univ (truncCount γ) (AtMostOne : Set (C → Bool)) :=
  ⟨{t | ∑ g, t g ≤ 1}, fun x _ => by
    rw [atMostOne_iff_sum_cnt γ x]
    show _ ↔ ∑ g, min (cnt γ x g) 2 ≤ 1
    exact (sum_min_two_le_one_iff _ _).symm⟩

/-- Per-group occurrence flag. -/
def occurs (γ : C → G) (x : C → Bool) : G → Bool := fun g => decide (0 < cnt γ x g)

theorem occurs_eq_true_iff (γ : C → G) (x : C → Bool) (g : G) :
    occurs γ x g = true ↔ ∃ c, γ c = g ∧ x c = true := by
  simp [occurs, cnt, Finset.card_pos, Finset.filter_nonempty_iff]

/-- **B2.** If some group contains two distinct constituents, at-most-one does not descend
along the occurrence flags. Witnesses: only `c₁` marked (lawful) and `c₁, c₂` marked
(unlawful) give the same flags. -/
theorem not_descends_occurs [DecidableEq C] (γ : C → G) {c₁ c₂ : C} (hc : c₁ ≠ c₂)
    (hγ : γ c₁ = γ c₂) : ¬ Descends univ (occurs γ) (AtMostOne : Set (C → Bool)) := by
  rintro ⟨L', h⟩
  have hx₁ : (fun c => decide (c = c₁)) ∈ (AtMostOne : Set (C → Bool)) := by
    show (Finset.univ.filter fun c => decide (c = c₁) = true).card ≤ 1
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha hb
    rw [ha, hb]
  have hx₂ : (fun c => decide (c = c₁ ∨ c = c₂)) ∉ (AtMostOne : Set (C → Bool)) := by
    show ¬ (Finset.univ.filter fun c => decide (c = c₁ ∨ c = c₂) = true).card ≤ 1
    have : (Finset.univ.filter fun c => decide (c = c₁ ∨ c = c₂) = true) = {c₁, c₂} := by
      ext c; simp
    rw [this, Finset.card_pair hc]
    omega
  have heq : occurs γ (fun c => decide (c = c₁)) = occurs γ (fun c => decide (c = c₁ ∨ c = c₂)) := by
    funext g
    apply Bool.eq_iff_iff.2
    rw [occurs_eq_true_iff, occurs_eq_true_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c, hg, hc'⟩; exact ⟨c, hg, Or.inl hc'⟩
    · rintro ⟨c, hg, hc' | hc'⟩
      · exact ⟨c, hg, hc'⟩
      · exact ⟨c₁, by rw [hγ, ← hc']; exact hg, rfl⟩
  have := (h _ trivial).1 hx₁
  rw [heq] at this
  exact hx₂ ((h _ trivial).2 this)

/-- Boundary of B2: if every group has at most one constituent, the flags suffice. -/
theorem descends_occurs_of_injective [Fintype G] (γ : C → G) (hγ : Function.Injective γ) :
    Descends univ (occurs γ) (AtMostOne : Set (C → Bool)) := by
  refine (atMostOne_descends_truncCount γ).of_factor
    (fun b g => if b g then 1 else 0) (fun x _ => ?_)
  funext g
  have hle : cnt γ x g ≤ 1 := by
    unfold cnt
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    exact hγ (ha.2.1.trans hb.2.1.symm)
  simp only [truncCount, occurs]
  by_cases h0 : 0 < cnt γ x g <;> simp [h0] <;> omega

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

/-- `min (·) 2` factors through `s` iff `s` never identifies counts with different
truncations. -/
theorem factor_iff (s : ℕ → S) :
    (∃ h : S → ℕ, ∀ n, h (s n) = min n 2) ↔ ∀ a b, s a = s b → min a 2 = min b 2 := by
  constructor
  · rintro ⟨h, hh⟩ a b e
    rw [← hh a, ← hh b, e]
  · intro H
    classical
    refine ⟨fun y => if hy : ∃ n, s n = y then min (Classical.choose hy) 2 else 0,
      fun n => ?_⟩
    have hy : ∃ m, s m = s n := ⟨n, rfl⟩
    dsimp only
    rw [dif_pos hy]
    exact H _ _ (Classical.choose_spec hy)

/-- The same condition as explicit separations of `0`, `1` and `n ≥ 2`. -/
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

/-- **B3 key step.** On any background containing the two-group configurations
`(a, m)` and `(b, m)` for `m ∈ {0, 1}` (at distinct groups `g₁`, `g₂`), descent along a uniform
summary `s` allows `s a = s b` only when `min a 2 = min b 2`. -/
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

/-- **B3 (any background realizing small two-group counts).** If the background contains every
two-group configuration with count `≤ 2` at `g₁` and `≤ 1` at `g₂ ≠ g₁`, descent forces `s` to
separate `0`, `1`, `2`. -/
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

/-- **B3 (capped counts).** With one group able to reach counts up to 2 and another up to 1,
descent over the capped background forces `s` to separate `0`, `1`, `2`. -/
theorem separates_of_descends_capped {s : ℕ → S} {cap : G → ℕ} {g₁ g₂ : G} (hg : g₁ ≠ g₂)
    (hc₁ : 2 ≤ cap g₁) (hc₂ : 1 ≤ cap g₂)
    (hd : Descends (capped cap) (fun c => s ∘ c) (CountLaw G)) :
    s 0 ≠ s 1 ∧ s 0 ≠ s 2 ∧ s 1 ≠ s 2 :=
  separates_of_descends hg
    (fun _ ha _ hm => pair_mem_capped (ha.trans hc₁) (hm.trans hc₂)) hd

/-- **B3 (count level).** On unrestricted group counts with at least two groups, the law
`∑ c ≤ 1` descends along `c ↦ s ∘ c` iff `min (·) 2` factors through `s`. -/
theorem countLaw_descends_iff (s : ℕ → S) {g₁ g₂ : G} (hg : g₁ ≠ g₂) :
    Descends univ (fun c : G → ℕ => s ∘ c) (CountLaw G) ↔
      ∃ h : S → ℕ, ∀ n, h (s n) = min n 2 := by
  constructor
  · intro hd
    rw [factor_iff]
    intro a b e
    exact min_two_eq_of_descends hg hd (fun _ _ => ⟨trivial, trivial⟩) e
  · rintro ⟨h, hh⟩
    refine ⟨{t | ∑ g, h (t g) ≤ 1}, fun c _ => ?_⟩
    show ∑ g, c g ≤ 1 ↔ ∑ g, h (s (c g)) ≤ 1
    simp only [hh]
    exact (sum_min_two_le_one_iff _ _).symm

/-- **B3 (count level, separations).** The same, stated as separations. -/
theorem countLaw_descends_iff_separates (s : ℕ → S) {g₁ g₂ : G} (hg : g₁ ≠ g₂) :
    Descends univ (fun c : G → ℕ => s ∘ c) (CountLaw G) ↔
      s 0 ≠ s 1 ∧ ∀ n, 2 ≤ n → s 0 ≠ s n ∧ s 1 ≠ s n := by
  rw [countLaw_descends_iff s hg, factor_iff, separates_iff]

/-- Boundary: with a single group the separation of `0` from `1` is not needed;
the summary `n ↦ decide (2 ≤ n)` makes the law descend but identifies `0` and `1`. -/
theorem countLaw_descends_one_group :
    Descends univ (fun c : Unit → ℕ => (fun n => decide (2 ≤ n)) ∘ c) (CountLaw Unit) ∧
      (fun n : ℕ => decide (2 ≤ n)) 0 = (fun n : ℕ => decide (2 ≤ n)) 1 := by
  refine ⟨⟨{t | t () = false}, fun c _ => ?_⟩, rfl⟩
  show ∑ g, c g ≤ 1 ↔ decide (2 ≤ c ()) = false
  simp only [Fintype.univ_unit, Finset.sum_singleton, decide_eq_false_iff_not, not_le]
  constructor <;> intro h <;> omega

end CountLevel

/-! ## B3 at the constituent level -/

section ConstituentsB3

variable {C G : Type*} [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G] {S : Type*}

theorem cnt_indicator (γ : C → G) (T : Finset C) (g : G) :
    cnt γ (fun e => decide (e ∈ T)) g = (T.filter fun e => γ e = g).card := by
  unfold cnt
  congr 1
  ext e
  simp [and_comm]

/-- Two constituents in `g₁` and one in `g₂` realize every two-group count vector with count
`≤ 2` at `g₁` and `≤ 1` at `g₂`. -/
theorem pair_mem_range_cnt (γ : C → G) {g₁ g₂ : G} (hg : g₁ ≠ g₂) {c₁ c₂ d : C}
    (hc : c₁ ≠ c₂) (h₁ : γ c₁ = g₁) (h₂ : γ c₂ = g₁) (hd₂ : γ d = g₂) {a m : ℕ} (ha : a ≤ 2)
    (hm : m ≤ 1) : pair g₁ g₂ a m ∈ range (cnt γ) := by
  have key : ∀ T : Finset C, (∀ g, (T.filter fun e => γ e = g).card = pair g₁ g₂ a m g) →
      pair g₁ g₂ a m ∈ range (cnt γ) :=
    fun T hT => ⟨fun e => decide (e ∈ T), funext fun g => (cnt_indicator γ T g).trans (hT g)⟩
  interval_cases a <;> interval_cases m
  · exact key ∅ fun g => by
      by_cases e1 : g = g₁
      · subst e1; simp [pair]
      · by_cases e2 : g = g₂
        · subst e2; simp [pair, e1]
        · simp [pair, e1, e2]
  · exact key {d} fun g => by
      by_cases e1 : g = g₁
      · subst e1; simp [pair, Finset.filter_singleton, hd₂, hg.symm]
      · by_cases e2 : g = g₂
        · subst e2; simp [pair, Finset.filter_singleton, hd₂, e1]
        · simp [pair, Finset.filter_singleton, hd₂, e1, e2, Ne.symm e2]
  · exact key {c₁} fun g => by
      by_cases e1 : g = g₁
      · subst e1; simp [pair, Finset.filter_singleton, h₁]
      · by_cases e2 : g = g₂
        · subst e2; simp [pair, Finset.filter_singleton, h₁, e1, Ne.symm e1]
        · simp [pair, Finset.filter_singleton, h₁, e1, e2, Ne.symm e1]
  · exact key {c₁, d} fun g => by
      by_cases e1 : g = g₁
      · subst e1
        simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, hd₂, hg.symm]
      · by_cases e2 : g = g₂
        · subst e2
          simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, hd₂, e1, Ne.symm e1]
        · simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, hd₂, e1, e2,
            Ne.symm e1, Ne.symm e2]
  · exact key {c₁, c₂} fun g => by
      by_cases e1 : g = g₁
      · subst e1
        simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hc]
      · by_cases e2 : g = g₂
        · subst e2
          simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, e1, Ne.symm e1]
        · simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, e1, e2,
            Ne.symm e1, Ne.symm e2]
  · exact key {c₁, c₂, d} fun g => by
      have hd1 : d ≠ c₁ := fun e => hg (by rw [← h₁, ← e, hd₂])
      have hd2 : d ≠ c₂ := fun e => hg (by rw [← h₂, ← e, hd₂])
      by_cases e1 : g = g₁
      · subst e1
        simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hd₂, hg.symm, hc]
      · by_cases e2 : g = g₂
        · subst e2
          simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hd₂, e1,
            Ne.symm e1]
        · simp [pair, Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hd₂, e1, e2,
            Ne.symm e1, Ne.symm e2]

/-- **B3 (constituents).** If group `g₁` has two distinct constituents and another group `g₂`
at least one, and at-most-one descends along `x ↦ s ∘ cnt γ x` (a uniform summary of each
group's count), then `s` separates `0`, `1`, `2`. -/
theorem separates_of_descends_constituents (γ : C → G) {s : ℕ → S} {g₁ g₂ : G}
    (hg : g₁ ≠ g₂) {c₁ c₂ d : C} (hc : c₁ ≠ c₂) (h₁ : γ c₁ = g₁) (h₂ : γ c₂ = g₁)
    (hd₂ : γ d = g₂)
    (hd : Descends univ (fun x => s ∘ cnt γ x) (AtMostOne : Set (C → Bool))) :
    s 0 ≠ s 1 ∧ s 0 ≠ s 2 ∧ s 1 ≠ s 2 := by
  have hL : (AtMostOne : Set (C → Bool)) = cnt γ ⁻¹' CountLaw G := by
    ext x; exact atMostOne_iff_sum_cnt γ x
  have hd' : Descends (cnt γ '' univ) (fun c => s ∘ c) (CountLaw G) := by
    rw [← descends_comp_preimage_iff, ← hL]; exact hd
  rw [image_univ] at hd'
  exact separates_of_descends hg
    (fun _ ha _ hm => pair_mem_range_cnt γ hg hc h₁ h₂ hd₂ ha hm) hd'

/-- **B3 converse (constituents).** If `min (·) 2` factors through `s`, at-most-one descends
along `x ↦ s ∘ cnt γ x`. -/
theorem descends_of_factor_constituents (γ : C → G) {s : ℕ → S}
    (hs : ∃ h : S → ℕ, ∀ n, h (s n) = min n 2) :
    Descends univ (fun x => s ∘ cnt γ x) (AtMostOne : Set (C → Bool)) := by
  obtain ⟨h, hh⟩ := hs
  exact (atMostOne_descends_truncCount γ).of_factor (fun t g => h (t g))
    (fun x _ => funext fun g => (hh _).symm)

end ConstituentsB3

end Counts

end LawTransport
