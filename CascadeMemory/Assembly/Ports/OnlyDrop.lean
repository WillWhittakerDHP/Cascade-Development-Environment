import CascadeMemory.Answer.Coarse.CoarseRecordFields
import CascadeMemory.Withdrawal.Partners.Equivalence

/-!
# Verdicts on a whole parallel composite

The questions whether a law and its partner in parallel meet a total `t` at some drop, or at exactly one, quantify over
the drop that they share.

For any class of partners, two laws get the same verdicts on "some drop" iff they have the same hitting profile on the
partners taken whole, as sets of pairs of a drop and a flow (`some_drop_agree_iff_profileEq`).

If the class contains the restriction of each partner to any single drop, agreement of two laws on either verdict is
agreement at every drop (`some_or_only_drop_agree_iff`).  In general neither verdict determines the other: against one
partner, "some drop" does not tell one drop from two, and "exactly one" does not tell two from none
(`some_only_drop_independent`).

Agreement on "exactly one" is not equality of hitting profiles, on any tests, already for one partner
(`only_drop_not_profile`).  Every family `ℋ` of nonempty sets of natural numbers gives a class of partners whose
verdicts on "exactly one" decide that for one further partner exactly when `ℋ` has no two-colouring without a set of one
colour (`only_drop_forced_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse Withdrawal.Partners

theorem some_drop_agree_iff_profileEq {K : Type} [CommRing K] (P : Set (K → K → Prop)) (t : K) (L L' : K → K → Prop) :
    (∀ S ∈ P, (∃ v, parallel L S v t) ↔ ∃ v, parallel L' S v t) ↔
      ProfileEq ((fun S => {p : K × K | S p.1 (t - p.2)}) '' P) (fun (_ : Unit) p => L p.1 p.2)
        (fun _ p => L' p.1 p.2) := by
  have e (M S : K → K → Prop) : (∃ v, parallel M S v t) ↔
      Hits (fun (_ : Unit) (p : K × K) => M p.1 p.2) () {p | S p.1 (t - p.2)} := by
    constructor
    · rintro ⟨v, i, j, h, a, b⟩; exact ⟨(v, i), a, by simpa [h] using b⟩
    · rintro ⟨⟨v, i⟩, a, b⟩; exact ⟨v, i, t - i, by ring, a, b⟩
  simp only [e]
  exact ⟨fun h _ => Set.forall_mem_image.2 h, fun h => Set.forall_mem_image.1 (h ())⟩

theorem some_or_only_drop_agree_iff {K : Type} [CommRing K] {P : Set (K → K → Prop)}
    (hP : ∀ S ∈ P, ∀ v, (fun w j => w = v ∧ S w j) ∈ P) (t : K) (L L' : K → K → Prop) :
    [∀ S ∈ P, ∀ v, parallel L S v t ↔ parallel L' S v t,
      ∀ S ∈ P, (∃ v, parallel L S v t) ↔ ∃ v, parallel L' S v t,
      ∀ S ∈ P, (∃! v, parallel L S v t) ↔ ∃! v, parallel L' S v t].TFAE := by
  have cut (M S : K → K → Prop) (v w : K) : parallel M (fun w j => w = v ∧ S w j) w t ↔ w = v ∧ parallel M S w t := by
    simp only [parallel]; grind
  tfae_have 1 → 2 := fun h S hS => exists_congr (h S hS)
  tfae_have 1 → 3 := fun h S hS => existsUnique_congr (h S hS)
  tfae_have 2 → 1 := fun h S hS v => by simpa [cut] using h _ (hP S hS v)
  tfae_have 3 → 1 := fun h S hS v => by simpa [cut, ExistsUnique] using h _ (hP S hS v)
  tfae_finish

theorem some_only_drop_independent : let S : ℤ → ℤ → Prop := fun _ j => j = 0
    let L (A : Set ℤ) : ℤ → ℤ → Prop := fun v i => v ∈ A ∧ i = 0
    ((∃ v, parallel (L {0}) S v 0) ∧ (∃ v, parallel (L {0, 1}) S v 0) ∧ ¬ ∃ v, parallel (L ∅) S v 0) ∧
      (∃! v, parallel (L {0}) S v 0) ∧ (¬ ∃! v, parallel (L {0, 1}) S v 0) ∧ ¬ ∃! v, parallel (L ∅) S v 0 := by
  intro S L
  have h A v : parallel (L A) S v 0 ↔ v ∈ A := by simp [parallel, S, L]
  simp only [h]
  refine ⟨⟨⟨0, rfl⟩, ⟨0, .inl rfl⟩, by simp⟩, ⟨0, rfl, fun _ h => h⟩, fun ⟨v, _, h⟩ => ?_, fun ⟨_, h, _⟩ => h⟩
  have := (h 0 (.inl rfl)).trans (h 1 (.inr rfl)).symm
  simp at this

theorem only_drop_not_profile : ¬ ∃ 𝒯 : Set (Set (ℤ × ℤ)), ∀ L L' : ℤ → ℤ → Prop,
    ((∃! v, parallel L (fun _ _ => True) v 0) ↔ ∃! v, parallel L' (fun _ _ => True) v 0) ↔
      ProfileEq 𝒯 (fun (_ : Unit) p => L p.1 p.2) (fun _ p => L' p.1 p.2) := by
  rintro ⟨𝒯, h⟩
  let L (A : Set ℤ) : ℤ → ℤ → Prop := fun v i => v ∈ A ∧ i = 0
  have e A v : parallel (L A) (fun _ _ => True) v 0 ↔ v ∈ A := by simp [parallel, L]
  have two : ¬ ∃! v : ℤ, v ∈ ({0, 1} : Set ℤ) := fun ⟨v, _, h⟩ => by
    have := (h 0 (.inl rfl)).trans (h 1 (.inr rfl)).symm
    simp at this
  have none : ¬ ∃! v : ℤ, v ∈ (∅ : Set ℤ) := fun ⟨_, h, _⟩ => h
  have big := (h (L {0, 1}) (L ∅)).1 (by simp only [e]; exact iff_of_false two none)
  have small := (h (L {0}) (L ∅)).2 fun u T hT => by
    refine iff_of_false (fun ⟨p, ⟨hv, hi⟩, hp⟩ => ?_) fun ⟨_, ⟨hv, _⟩, _⟩ => hv
    obtain ⟨_, ⟨hv, _⟩, _⟩ := (big u T hT).1 ⟨p, ⟨.inl hv, hi⟩, hp⟩
    exact hv
  simp only [e] at small
  exact none (small.1 ⟨0, rfl, fun _ h => h⟩)

theorem only_drop_forced_iff (ℋ : Set (Set ℕ)) (hne : ∀ e ∈ ℋ, e.Nonempty) :
    let S (A : Set ℤ) : ℤ → ℤ → Prop := fun v _ => v ∈ A
    let 𝒜 : Set (Set ℤ) := {{-2}, {-3}, {-1, -2, -3}} ∪ (fun n : ℕ => {-1, (n : ℤ)}) '' ⋃₀ ℋ ∪
      (fun e => insert (-2) ((fun n : ℕ => (n : ℤ)) '' e)) '' ℋ
    (∀ L L' : ℤ → ℤ → Prop, (∀ A ∈ 𝒜, (∃! v, parallel L (S A) v 0) ↔ ∃! v, parallel L' (S A) v 0) →
      ((∃! v, parallel L (S {-1}) v 0) ↔ ∃! v, parallel L' (S {-1}) v 0)) ↔
      ¬ ∃ c : Set ℕ, ∀ e ∈ ℋ, (∃ n ∈ e, n ∈ c) ∧ ∃ n ∈ e, n ∉ c := by
  intro S 𝒜
  have par (L : ℤ → ℤ → Prop) A v : parallel L (S A) v 0 ↔ (∃ i, L v i) ∧ v ∈ A :=
    ⟨fun ⟨i, _, _, h, h'⟩ => ⟨⟨i, h⟩, h'⟩, fun ⟨⟨i, h⟩, h'⟩ => ⟨i, -i, by simp, h, h'⟩⟩
  have one (p : ℤ → Prop) a : (∃! v, p v ∧ v ∈ ({a} : Set ℤ)) ↔ p a :=
    ⟨fun ⟨_, ⟨h, rfl⟩, _⟩ => h, fun h => ⟨a, ⟨h, rfl⟩, fun _ h => h.2⟩⟩
  have pair (p : ℤ → Prop) (n : ℕ) : (∃! v, p v ∧ v ∈ ({-1, (n : ℤ)} : Set ℤ)) ↔ ¬ (p (-1) ↔ p n) := by
    have : (-1 : ℤ) ≠ n := by omega
    simp only [ExistsUnique, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  have three (p : ℤ → Prop) : (∃! v, p v ∧ v ∈ ({-1, -2, -3} : Set ℤ)) ↔
      (p (-1) ∧ ¬ p (-2) ∧ ¬ p (-3)) ∨ (¬ p (-1) ∧ p (-2) ∧ ¬ p (-3)) ∨ (¬ p (-1) ∧ ¬ p (-2) ∧ p (-3)) := by
    simp only [ExistsUnique, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  have edge (p : ℤ → Prop) (h : p (-2)) (e : Set ℕ) :
      (∃! v, p v ∧ v ∈ insert (-2 : ℤ) ((fun n : ℕ => (n : ℤ)) '' e)) ↔ ∀ n ∈ e, ¬ p n := by
    constructor
    · rintro ⟨v, _, hv⟩ n hn hp
      have := (hv _ ⟨h, .inl rfl⟩).trans (hv n ⟨hp, .inr ⟨n, hn, rfl⟩⟩).symm
      omega
    · refine fun H => ⟨-2, ⟨h, .inl rfl⟩, ?_⟩
      rintro _ ⟨hp, rfl | ⟨n, hn, rfl⟩⟩
      exacts [rfl, (H n hn hp).elim]
  have all (F : Set ℤ → Prop) : (∀ A ∈ 𝒜, F A) ↔ (F {-2} ∧ F {-3} ∧ F {-1, -2, -3}) ∧
      (∀ n ∈ ⋃₀ ℋ, F {-1, (n : ℤ)}) ∧ ∀ e ∈ ℋ, F (insert (-2) ((fun n : ℕ => (n : ℤ)) '' e)) := by
    constructor
    · exact fun h => ⟨⟨h _ (.inl (.inl (.inl rfl))), h _ (.inl (.inl (.inr (.inl rfl)))),
        h _ (.inl (.inl (.inr (.inr rfl))))⟩,
        fun n hn => h _ (.inl (.inr ⟨n, hn, rfl⟩)), fun e he => h _ (.inr ⟨e, he, rfl⟩)⟩
    · rintro ⟨⟨h2, h3, h1⟩, hv, he⟩ _ (((rfl | rfl | rfl) | ⟨n, hn, rfl⟩) | ⟨e, hE, rfl⟩)
      exacts [h2, h3, h1, hv n hn, he e hE]
  simp only [par, all, one, pair, three]
  constructor
  · rintro h ⟨c, hc⟩
    have := h (fun v _ => v = -1 ∨ v = -2 ∨ v = -3 ∨ ∃ n ∈ c, (n : ℤ) = v)
      (fun v _ => v = -2 ∨ v = -3 ∨ ∃ n : ℕ, n ∉ c ∧ (n : ℤ) = v) ?_
    · simp at this
    refine ⟨by simp, fun n _ => ?_, fun e he => ?_⟩
    · have h1 : (n : ℤ) ≠ -1 := by omega
      have h2 : (n : ℤ) ≠ -2 := by omega
      have h3 : (n : ℤ) ≠ -3 := by omega
      have h4 (m : ℕ) : (m : ℤ) ≠ -1 := by omega
      simp [h1, h2, h3, h4]
    · obtain ⟨⟨n, hn, hnc⟩, m, hm, hmc⟩ := hc e he
      rw [edge _ (by simp), edge _ (by simp)]
      exact iff_of_false (fun H => H n hn ⟨0, .inr (.inr (.inr ⟨n, hnc, rfl⟩))⟩)
        fun H => H m hm ⟨0, .inr (.inr ⟨m, hmc, rfl⟩)⟩
  · intro h L L' H
    by_contra hz
    obtain ⟨p, hp⟩ : ∃ p : ℤ → Prop, ∀ v, (∃ i, L v i) ↔ p v := ⟨_, fun _ => Iff.rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℤ → Prop, ∀ v, (∃ i, L' v i) ↔ q v := ⟨_, fun _ => Iff.rfl⟩
    simp only [hp, hq] at H hz
    obtain ⟨⟨h2, h3, h1⟩, hv, he⟩ := H
    have p2 : p (-2) := by
      clear hv he
      rw [← h2, ← h3] at h1
      by_contra; by_cases p (-1) <;> by_cases q (-1) <;> by_cases p (-3) <;> simp_all
    refine h ⟨{n : ℕ | p n}, fun e hE => ?_⟩
    have E := he e hE
    rw [edge p p2, edge q (h2.1 p2)] at E
    have flip (n : ℕ) (hn : n ∈ e) : p n ↔ ¬ q n := by
      have := hv n ⟨e, hE, hn⟩
      clear * - this hz
      by_cases p (-1) <;> by_cases q (-1) <;> by_cases p n <;> by_cases q n <;> simp_all
    obtain ⟨m, hm⟩ := hne e hE
    constructor <;> by_contra H <;> push Not at H
    · exact E.1 H m hm (not_not.1 fun hq => H m hm ((flip m hm).2 hq))
    · exact E.2 (fun n hn => (flip n hn).1 (H n hn)) m hm (H m hm)

end Cascade.Assembly.Ports
