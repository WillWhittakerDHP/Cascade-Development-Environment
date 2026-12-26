import CascadeMemory.Withdrawal.ReplacedReadings
import CascadeMemory.Histories.Records.WithdrawnGrounds
import CascadeMemory.Family.UpperSets.MinimalMembers

set_option autoImplicit false

namespace Research.Architect.WithdrawalComparison

open Cascade.Support Cascade.Family Cascade.Histories.Records
open scoped Classical

/-- The common comparison: `D` need not be a lower set and the order need not be well founded. -/
theorem forall_mem_iff_iff_minimal_below {α : Type*} [Preorder α] {D U V : Set α}
    (hU : IsUpperSet U) (hV : IsUpperSet V)
    (mU : ∀ x ∈ lowerClosure D, x ∈ U → ∃ y ≤ x, Minimal (· ∈ U) y)
    (mV : ∀ x ∈ lowerClosure D, x ∈ V → ∃ y ≤ x, Minimal (· ∈ V) y)
    (iso : ∀ t ∈ lowerClosure D, Minimal (· ∈ U) t ∨ Minimal (· ∈ V) t →
      ∃ x ∈ D, t ≤ x ∧ (x ∈ U → t ∈ U) ∧ (x ∈ V → t ∈ V)) :
    (∀ x ∈ D, (x ∈ U ↔ x ∈ V)) ↔
      ∀ t ∈ lowerClosure D, (Minimal (· ∈ U) t ↔ Minimal (· ∈ V) t) := by
  constructor
  · intro h
    have a : ∀ t ∈ lowerClosure D, Minimal (· ∈ U) t → t ∈ V := fun t ht m => by
      obtain ⟨x, hx, htx, -, h2⟩ := iso t ht (Or.inl m)
      exact h2 ((h x hx).1 (hU htx m.1))
    have b : ∀ t ∈ lowerClosure D, Minimal (· ∈ V) t → t ∈ U := fun t ht m => by
      obtain ⟨x, hx, htx, h1, -⟩ := iso t ht (Or.inr m)
      exact h1 ((h x hx).2 (hV htx m.1))
    refine fun t ht => ⟨fun m => ⟨a t ht m, fun r hr hrt => ?_⟩, fun m => ⟨b t ht m, fun r hr hrt => ?_⟩⟩
    · obtain ⟨s, hsr, hs⟩ := mV r ((lowerClosure D).lower hrt ht) hr
      exact (m.2 (b s ((lowerClosure D).lower (hsr.trans hrt) ht) hs) (hsr.trans hrt)).trans hsr
    · obtain ⟨s, hsr, hs⟩ := mU r ((lowerClosure D).lower hrt ht) hr
      exact (m.2 (a s ((lowerClosure D).lower (hsr.trans hrt) ht) hs) (hsr.trans hrt)).trans hsr
  · intro h x hx
    have hx' : x ∈ lowerClosure D := subset_lowerClosure hx
    constructor
    · intro hxU
      obtain ⟨y, hy, m⟩ := mU x hx' hxU
      exact hV hy ((h y ((lowerClosure D).lower hy hx')).1 m).1
    · intro hxV
      obtain ⟨y, hy, m⟩ := mV x hx' hxV
      exact hU hy ((h y ((lowerClosure D).lower hy hx')).2 m).1

/-- Isolation is the exact price of the forward direction. -/
theorem iso_of_both {α : Type*} [Preorder α] {D U V : Set α}
    (h : ∀ t ∈ lowerClosure D, (Minimal (· ∈ U) t ↔ Minimal (· ∈ V) t)) :
    ∀ t ∈ lowerClosure D, Minimal (· ∈ U) t ∨ Minimal (· ∈ V) t →
      ∃ x ∈ D, t ≤ x ∧ (x ∈ U → t ∈ U) ∧ (x ∈ V → t ∈ V) := by
  intro t ht m
  obtain ⟨x, hx, htx⟩ := ht
  have m1 : Minimal (· ∈ U) t := m.elim id (h t ⟨x, hx, htx⟩).2
  exact ⟨x, hx, htx, fun _ => m1.1, fun _ => ((h t ⟨x, hx, htx⟩).1 m1).1⟩

/-- The corpus theorem is the case `D` lower and well founded. -/
theorem corpus_case {α : Type*} [Preorder α] {M U V : Set α} (hM : IsLowerSet M)
    (hw : M.WellFoundedOn (· < ·)) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ x ∈ M, (x ∈ U ↔ x ∈ V)) ↔ ∀ x ∈ M, (Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) := by
  have e : ∀ x, x ∈ lowerClosure M ↔ x ∈ M := fun x =>
    ⟨fun ⟨y, hy, h⟩ => hM h hy, fun h => subset_lowerClosure h⟩
  have mm {U : Set α} : ∀ x ∈ lowerClosure M, x ∈ U → ∃ y ≤ x, Minimal (· ∈ U) y := by
    intro x hx
    refine hw.induction (P := fun x => x ∈ U → ∃ y ≤ x, Minimal (· ∈ U) y) ((e x).1 hx) fun x hx ih hxU => ?_
    by_cases hm : Minimal (· ∈ U) x
    · exact ⟨x, le_rfl, hm⟩
    · obtain ⟨y, hlt, hy⟩ := exists_lt_of_not_minimal hxU hm
      obtain ⟨z, hz, m⟩ := ih y (hM hlt.le hx) hlt hy
      exact ⟨z, hz.trans hlt.le, m⟩
  have := forall_mem_iff_iff_minimal_below (D := M) hU hV mm mm
    (fun t ht _ => ⟨t, (e t).1 ht, le_rfl, id, id⟩)
  simpa only [e] using this

/-- `restrict_fam_sdiff_eq_iff`, exactly as stated. -/
theorem first {M P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P}
    {D : Set (Set P)} {e f : M → Prop} :
    (∀ Y ∈ D, restrict (fam base prem (C \ Y)) e = restrict (fam base prem (C \ Y)) f) ↔
      ∀ m ∈ base, (∃ Y ∈ D, {p | p ∈ C ∧ ¬ prem p m} ⊆ Y) → (e m ↔ f m) := by
  let b : M → Set P := fun m => {p | p ∈ C ∧ ¬ prem p m}
  let U : (M → Prop) → M → Set (Set P) := fun g m => {Y | (m ∈ base ∧ g m) ∧ b m ⊆ Y}
  have min (g : M → Prop) (m : M) (t : Set P) :
      Minimal (· ∈ U g m) t ↔ (m ∈ base ∧ g m) ∧ t = b m := by
    constructor
    · intro h
      exact ⟨h.1.1, (h.2 (y := b m) ⟨h.1.1, subset_rfl⟩ h.1.2).antisymm h.1.2⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h, subset_rfl⟩, fun y hy _ => hy.2⟩
  have up (g : M → Prop) (m : M) : IsUpperSet (U g m) := fun _ _ h hx => ⟨hx.1, hx.2.trans h⟩
  have ex (g : M → Prop) (m : M) : ∀ x ∈ lowerClosure D, x ∈ U g m → ∃ y ≤ x, Minimal (· ∈ U g m) y :=
    fun x _ hx => ⟨b m, hx.2, (min g m _).2 ⟨hx.1, rfl⟩⟩
  have key (m : M) := forall_mem_iff_iff_minimal_below (up e m) (up f m) (ex e m) (ex f m) (by
    rintro t ⟨x, hx, htx⟩ h
    have ht : t = b m := h.elim (fun h => ((min e m t).1 h).2) fun h => ((min f m t).1 h).2
    exact ⟨x, hx, htx, fun h => ⟨h.1, ht.ge⟩, fun h => ⟨h.1, ht.ge⟩⟩)
  have lhs : (∀ Y ∈ D, restrict (fam base prem (C \ Y)) e = restrict (fam base prem (C \ Y)) f) ↔
      ∀ m, ∀ Y ∈ D, (Y ∈ U e m ↔ Y ∈ U f m) := by
    have r (g : M → Prop) (Y : Set P) (m : M) :
        m ∈ restrict (fam base prem (C \ Y)) g ↔ Y ∈ U g m := by
      have := Cascade.Withdrawal.ReplacedReadings.mem_fam_sdiff_iff (base := base) (prem := prem) (C := C) (Y := Y) (m := m)
      change (m ∈ fam base prem (C \ Y) ∧ g m) ↔ _
      rw [this]
      exact and_right_comm
    exact ⟨fun h m Y hY => by rw [← r, ← r, h Y hY], fun h Y hY => Set.ext fun m => by rw [r, r]; exact h m Y hY⟩
  rw [lhs, forall_congr' key]
  constructor
  · rintro h m hm ⟨Y, hY, hs⟩
    have := h m (b m) ⟨Y, hY, hs⟩
    rw [min, min] at this
    simpa [hm] using this
  · rintro h m t ⟨Y, hY, hs⟩
    rw [min, min]
    constructor
    · rintro ⟨⟨hm, hg⟩, rfl⟩
      exact ⟨⟨hm, (h m hm ⟨Y, hY, hs⟩).1 hg⟩, rfl⟩
    · rintro ⟨⟨hm, hg⟩, rfl⟩
      exact ⟨⟨hm, (h m hm ⟨Y, hY, hs⟩).2 hg⟩, rfl⟩

/-- Readings that survive when named premises of any stock `C` are withdrawn. -/
def live {X Y P : Type*} (v : X → Y) (prem : P → X → Prop) (H : Set X) (C : Set P) : Set Y :=
  v '' {x | x ∈ H ∧ ∀ p ∈ C, prem p x}

theorem live_mono {X Y P : Type*} {v : X → Y} {prem : P → X → Prop} {H : Set X} {C : Set P} (y : Y) :
    IsUpperSet {S : Finset P | y ∈ live v prem H (C \ ↑S)} := by
  rintro S T h ⟨x, ⟨hx, hp⟩, rfl⟩
  exact ⟨x, ⟨hx, fun p hpC => hp p ⟨hpC.1, fun hS => hpC.2 (h hS)⟩⟩, rfl⟩

/-- The second theorem from the corpus theorem alone, for named premises, an arbitrary stock on each side, a
different reading on each side, and any lower set of finite withdrawals. -/
theorem second_named {X X' Y P : Type*} {v : X → Y} {v' : X' → Y} {prem : P → X → Prop} {prem' : P → X' → Prop}
    {H : Set X} {H' : Set X'} {C C' : Set P} {N : Set (Finset P)} (hN : IsLowerSet N) :
    (∀ S ∈ N, live v prem H (C \ ↑S) = live v' prem' H' (C' \ ↑S)) ↔
      ∀ y, ∀ S ∈ N, (Minimal (fun S : Finset P => y ∈ live v prem H (C \ ↑S)) S ↔
        Minimal (fun S : Finset P => y ∈ live v' prem' H' (C' \ ↑S)) S) := by
  have key (y : Y) := Cascade.Family.UpperSets.MinimalMembers.forall_mem_iff_iff_minimal hN
    (wellFounded_lt.wellFoundedOn) (live_mono (v := v) (prem := prem) (H := H) (C := C) y)
    (live_mono (v := v') (prem := prem') (H := H') (C := C') y)
  exact ⟨fun h y => (key y).1 fun S hS => by simp only [Set.mem_ofPred_eq, h S hS],
    fun h S hS => Set.ext fun y => (key y).2 (h y) S hS⟩

/-- `surv_sdiff_congr_iff`, exactly as stated. -/
theorem second {Hist Y : Type*} {v : Hist → Y} {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ S : Finset (Set Hist), S.card ≤ n → surv v H (A \ S) = surv v H' (A \ S)) ↔
      ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ surv v H (A \ S)) S ↔ Minimal (fun S => y ∈ surv v H' (A \ S)) S) := by
  have e (H : Set Hist) (S : Finset (Set Hist)) :
      surv v H (A \ S) = live v (fun ψ h => h ∈ ψ) H ((A : Set (Set Hist)) \ ↑S) := by
    simp only [surv, live, Finset.mem_sdiff, Set.mem_sdiff, Finset.mem_coe]
  simp only [e]
  exact second_named (N := {S | S.card ≤ n}) fun _ _ h hS => (Finset.card_le_card h).trans hS

/-- `D` not a lower set: the same readings after the one allowed withdrawal, different minimal withdrawals. -/
theorem lower_needed :
    let v : Bool → Unit := fun _ => ()
    let A : Finset (Set Bool) := {{true}}
    surv v {true} (A \ A) = surv v {false} (A \ A) ∧
      Minimal (fun S => () ∈ surv v {true} (A \ S)) ∅ ∧ ¬ Minimal (fun S => () ∈ surv v {false} (A \ S)) ∅ := by
  refine ⟨by simp [surv], ⟨by simp [surv], fun _ _ _ => Finset.empty_subset _⟩, fun h => ?_⟩
  simpa [surv] using h.1

/-- Infinite withdrawals: every hypothesis but the existence of minimal members holds, `D` is everything, the minimal
members agree (there are none) and the sets differ. -/
theorem minimal_exist_needed :
    ∃ U : Set (Set ℕ), IsUpperSet U ∧ (∀ S, ¬ Minimal (· ∈ U) S) ∧ U ≠ ∅ := by
  refine ⟨{S | ∃ n, Set.Ici n ⊆ S}, fun _ _ h ⟨n, hn⟩ => ⟨n, hn.trans h⟩, ?_, ?_⟩
  · rintro S ⟨⟨n, hn⟩, h⟩
    have := h (y := Set.Ici (n + 1)) ⟨n + 1, subset_rfl⟩ ((Set.Ici_subset_Ici.2 n.le_succ).trans hn)
    exact absurd (this (hn (Set.mem_Ici.2 le_rfl))) (by simp)
  · exact Set.Nonempty.ne_empty ⟨Set.univ, 0, Set.subset_univ _⟩

end Research.Architect.WithdrawalComparison
