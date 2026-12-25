import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Remedies.ReportSufficiency
import CascadeMemory.Settling.Obstructions.AccessWitnessBound
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Least sufficient reports and least supplies of tests are covering problems

With no readings left and a response available, the least number of outcomes that a sufficient report takes on `Γ` is
the least number of responses covering `Γ` (`exists_report_zero_iff_cover`).  Conversely, any set cover instance is a
choice of tests: with the elements and one extra point as situations, "is it the extra point?" as demand and membership
in the sets as tests, a choice is sufficient iff its sets cover (`sufficient_isNone_iff_cover`).

A list of tests is `Greedy` when each separates the most pairs left by those before it, and at least one. For a
question on a finite `Γ` with `n` unordered pairs of different answers (`confusedPairs`), a greedy list is at
most `1 + log n` times as long as any finite sufficient choice (`Greedy.length_le_of_sufficient`), and if some
choice is sufficient every greedy list extends to a greedy list that is sufficient
(`Greedy.exists_sufficient_append`).

When a response is available, a joint report of the sources in `J` suffices with no readings left exactly when `J` is a
sufficient choice (`reportSuffices_zero_iff_sufficient`).  For parity of two bits the reports of `x` and of `y` both
suffice with one reading left (`Settling.Remedies.Examples.TwoSwitchParity.reportX_suffices`, `reportY_suffices`), and
neither refines the other (`parity_reports_incomparable`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Settling Settling.Remedies

theorem exists_report_zero_iff_cover {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (Γ : Set X) (k : ℕ∞) :
    (∃ (β : Type) (f : X → β), ReportSuffices R t A 0 Γ f ∧ (f '' Γ).encard ≤ k) ↔
      ∃ S : Set Y, S.encard ≤ k ∧ ∀ x ∈ Γ, ∃ y ∈ S, R x y := by
  classical
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using fun b => (settleable_zero_iff R t A _).1 (hf b)
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk,
      fun x hx => ⟨y (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hy (f x) x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose y hyS hy using hS
    let f : X → Y := fun x => if hx : x ∈ Γ then y x hx else Classical.arbitrary Y
    refine ⟨Y, f, fun b => (settleable_zero_iff R t A _).2 ⟨b, ?_⟩, (Set.encard_le_encard ?_).trans hk⟩
    · rintro x ⟨hx, rfl⟩
      simpa [f, hx] using hy x hx
    · rintro _ ⟨x, hx, rfl⟩
      simpa [f, hx] using hyS x hx

theorem sufficient_isNone_iff_cover {U ι : Type} (S : ι → Set U) (B : Set ι) :
    Sufficient (partIssue Option.isNone) (fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j) B Set.univ ↔
      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_partIssue_iff]
  constructor
  · intro h u
    obtain ⟨j, hj, hne⟩ := h none trivial (some u) trivial (by simp)
    exact ⟨j, hj, by_contra fun hu => hne (by simp [hu])⟩
  · intro h x _ x' _ hxx'
    have key : ∀ u, ∃ j ∈ B,
        (∃ v, (none : Option U) = some v ∧ v ∈ S j) ≠ ∃ v, some u = some v ∧ v ∈ S j :=
      fun u => (h u).imp fun j ⟨hj, hu⟩ => ⟨hj, by simp [hu]⟩
    cases x <;> cases x'
    · exact absurd rfl hxx'
    · exact key _
    · exact (key _).imp fun j ⟨hj, hne⟩ => ⟨hj, Ne.symm hne⟩
    · exact absurd rfl hxx'

/-! ## Greedy choices -/

open Classical in
/-- Each member of the list contains the most points of `P` outside the members before it, among all the sets `S j`,
and at least one. -/
def Greedy {α ι : Type*} (S : ι → Set α) : Finset α → List ι → Prop
  | _, [] => True
  | P, i :: l => (∃ a ∈ P, a ∈ S i) ∧ (∀ j, (P.filter (· ∈ S j)).card ≤ (P.filter (· ∈ S i)).card) ∧
      Greedy S (P.filter (· ∉ S i)) l

theorem Greedy.length_le {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) :
    (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card := by
  classical
  suffices h : (l.length : ℚ) ≤ harmonic P.card * B.card by
    have h' : (l.length : ℝ) ≤ (harmonic P.card : ℝ) * B.card := by exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_right (harmonic_le_one_add_log _) (Nat.cast_nonneg _))
  have drop : ∀ m c : ℕ, 0 < m + c → (c : ℚ) / (m + c : ℕ) ≤ harmonic (m + c) - harmonic m := by
    intro m c hpos
    rw [harmonic, harmonic, Finset.sum_range_add, add_sub_cancel_left, div_eq_mul_inv, ← nsmul_eq_mul]
    nth_rw 1 [← Finset.card_range c]
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + k + 1 ≤ m + c))
  induction l generalizing P with
  | nil =>
    have : (0 : ℚ) ≤ harmonic P.card := Finset.sum_nonneg fun _ _ => by positivity
    simpa using mul_nonneg this (Nat.cast_nonneg B.card)
  | cons i l ih =>
    obtain ⟨⟨a, ha, -⟩, hmax, hl⟩ := hl
    have ih := ih hl fun a ha => hB a (Finset.mem_filter.1 ha).1
    have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ S i)
    have hcov : P.card ≤ B.card * (P.filter (· ∈ S i)).card := by
      refine (Finset.card_le_card (t := B.biUnion fun j => P.filter (· ∈ S j)) fun a ha => ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hmax j)
      obtain ⟨j, hj, h⟩ := hB a ha
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ha, h⟩⟩
    have hP : 0 < P.card := Finset.card_pos.2 ⟨a, ha⟩
    generalize (P.filter (· ∈ S i)).card = c at *
    generalize (P.filter (· ∉ S i)).card = m at *
    generalize P.card = n at *
    obtain rfl : n = m + c := by omega
    have h1 : (1 : ℚ) ≤ c / (m + c : ℕ) * B.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hP), one_mul, mul_comm]
      exact_mod_cast hcov
    have h2 := mul_le_mul_of_nonneg_right (drop m c hP) (Nat.cast_nonneg (α := ℚ) B.card)
    push_cast [List.length_cons] at *
    linarith

theorem Greedy.exists_append {α ι : Type*} {S : ι → Set α} {l : List ι} {P : Finset α} (hl : Greedy S P l)
    (hS : ∀ a ∈ P, ∃ j, a ∈ S j) : ∃ l', Greedy S P (l ++ l') ∧ ∀ a ∈ P, ∃ j ∈ l ++ l', a ∈ S j := by
  classical
  induction l generalizing P with
  | cons i l ih =>
    obtain ⟨h1, h2, hl⟩ := hl
    obtain ⟨l', hg, hc⟩ := ih hl fun a ha => hS a (Finset.mem_filter.1 ha).1
    refine ⟨l', ⟨h1, h2, hg⟩, fun a ha => ?_⟩
    by_cases h : a ∈ S i
    · exact ⟨i, by simp, h⟩
    · obtain ⟨j, hj, hja⟩ := hc a (Finset.mem_filter.2 ⟨ha, h⟩)
      exact ⟨j, List.mem_cons_of_mem _ hj, hja⟩
  | nil =>
    clear hl
    induction P using Finset.strongInduction with
    | H P ih =>
      obtain rfl | ⟨a, ha⟩ := P.eq_empty_or_nonempty
      · exact ⟨[], trivial, by simp⟩
      obtain ⟨j, hj⟩ := hS a ha
      have hb : BddAbove (Set.range fun j => (P.filter (· ∈ S j)).card) :=
        ⟨P.card, by rintro _ ⟨j, rfl⟩; exact Finset.card_filter_le _ _⟩
      obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty_iff_nonempty.2 ⟨j⟩) hb
      have hmax : ∀ k, (P.filter (· ∈ S k)).card ≤ (P.filter (· ∈ S i)).card :=
        fun k => (le_csSup hb ⟨k, rfl⟩).trans hi.ge
      obtain ⟨b, hb⟩ := Finset.card_pos.1
        ((Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hj⟩⟩).trans_le (hmax j))
      obtain ⟨hbP, hbi⟩ := Finset.mem_filter.1 hb
      obtain ⟨l', hg, hc⟩ := ih (P.filter (· ∉ S i)) (Finset.filter_ssubset.2 ⟨b, hbP, by simpa using hbi⟩)
        fun a ha => hS a (Finset.mem_filter.1 ha).1
      refine ⟨i :: l', ⟨⟨b, hbP, hbi⟩, hmax, hg⟩, fun a ha => ?_⟩
      by_cases h : a ∈ S i
      · exact ⟨i, by simp, h⟩
      · obtain ⟨j, hj, hja⟩ := hc a (Finset.mem_filter.2 ⟨ha, h⟩)
        exact ⟨j, List.mem_cons_of_mem _ hj, hja⟩

/-- The unordered pairs of situations on which `f` takes two different values. -/
def separatedPairs {X O : Type} (f : X → O) : Set (Sym2 X) := {z | ¬ (z.map f).IsDiag}

open Classical in
/-- The unordered pairs in `Γ` with different answers to `q`. -/
noncomputable def confusedPairs {X A : Type} (q : X → A) (Γ : Finset X) : Finset (Sym2 X) :=
  Γ.sym2.filter (· ∈ separatedPairs q)

theorem sufficient_iff_confusedPairs {X A ι O : Type} [Nonempty A] (q : X → A) (t : ι → X → O) (J : Set ι)
    (Γ : Finset X) :
    Sufficient (partIssue q) t J Γ ↔ ∀ z ∈ confusedPairs q Γ, ∃ i ∈ J, z ∈ separatedPairs (t i) := by
  classical
  have sep : ∀ {O : Type} (f : X → O) x y, s(x, y) ∈ separatedPairs f ↔ f x ≠ f y := fun f x y => by
    simp [separatedPairs]
  have mem : ∀ x y, s(x, y) ∈ confusedPairs q Γ ↔ (x ∈ Γ ∧ y ∈ Γ) ∧ q x ≠ q y := fun x y => by
    rw [confusedPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, sep]
  rw [sufficient_partIssue_iff]
  constructor
  · intro h z
    induction z with | _ x y =>
    simpa only [mem, sep] using fun hz => h x hz.1.1 y hz.1.2 hz.2
  · intro h x hx y hy hq
    simpa only [sep] using h s(x, y) ((mem x y).2 ⟨⟨hx, hy⟩, hq⟩)

theorem Greedy.length_le_of_sufficient {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι} (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {B : Finset ι}
    (hB : Sufficient (partIssue q) t B Γ) :
    (l.length : ℝ) ≤ (1 + Real.log (confusedPairs q Γ).card) * B.card :=
  hl.length_le ((sufficient_iff_confusedPairs q t B Γ).1 hB)

theorem Greedy.exists_sufficient_append {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X}
    {l : List ι} (hl : Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) l) {J : Set ι}
    (hJ : Sufficient (partIssue q) t J Γ) :
    ∃ l', Greedy (fun i => separatedPairs (t i)) (confusedPairs q Γ) (l ++ l') ∧
      Sufficient (partIssue q) t {i | i ∈ l ++ l'} Γ := by
  obtain ⟨l', hg, hc⟩ := hl.exists_append fun z hz =>
    ((sufficient_iff_confusedPairs q t J Γ).1 hJ z hz).imp fun _ h => h.2
  exact ⟨l', hg, (sufficient_iff_confusedPairs q t _ Γ).2 hc⟩

/-! ## Joint reports -/

theorem reportSuffices_zero_iff_sufficient {X Y ι O κ Q : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (s : κ → X → Q) (J : Set κ) (Γ : Set X) :
    ReportSuffices R t A 0 Γ (fun x (j : J) => s j x) ↔ Sufficient (mentionSome R) s J Γ := by
  rw [sufficient_iff_cells (Settling.Obstructions.AccessWitness.empty_mem_mentionSome R)]
  exact forall_congr' fun c => settleable_zero_iff R t A _

theorem parity_reports_incomparable :
    open Examples.TwoSwitchParity in
    ¬ (∀ c c', t readX c = t readX c' → t readY c = t readY c') ∧
      ¬ (∀ c c', t readY c = t readY c' → t readX c = t readX c') := by
  simp only [Examples.TwoSwitchParity.t, Examples.TwoSwitchParity.readX, Examples.TwoSwitchParity.readY]
  decide

end Cascade.Choice.Transversal
