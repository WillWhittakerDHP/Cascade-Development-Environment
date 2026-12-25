import CascadeMemory.Answer.Field.Repricing.CutPoints
import CascadeMemory.Answer.Field.Repricing.JointReports
import CascadeMemory.Answer.Field.Repricing.Overwrites

/-!
# How many classes of prices a report has

With finitely many explanations two finite prices of a report are interchangeable exactly when no cut point separates
them (`equiv_iff_no_cut`), so the report has infinitely many classes of prices exactly when it has infinitely many cut
points (`infinite_classes_iff`).  An explanation that rejects nothing, of finite cost `C`, leaves at most `C + 2`
classes for each report (`card_classes_le`), hence with `n` reports at most `(C + 2) ^ n` lists of classes, the record
of `overwrite_all_iff` (`card_record_le`).  The example of `DoubleWithdrawal` attains this at every one of its four
reports (`DoubleWithdrawal.card_record`).

Two price lists with the same field whose prices are interchangeable at neither of two reports can be told apart by one
withdrawal (`SharedCost.one_withdrawal`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing
open Finset Function

namespace Field
variable {ι E α : Type*} [DecidableEq ι] (P : Repricing.Field ι E α)

/-- The classes of interchangeable prices of report `i`. -/
def classes (i : ι) : Setoid ℕ∞ := ⟨P.Equiv i, P.equiv_refl i, Equiv.symm P, Equiv.trans P⟩

theorem equiv_iff_no_cut [Finite E] (i : ι) {a b : ℕ} (hab : a ≤ b) :
    P.Equiv i a b ↔ ∀ t ∈ P.cuts i, ¬ (a < t ∧ t ≤ b) := by
  have := Fintype.ofFinite E
  constructor
  · rintro h t ht ⟨h1, h2⟩
    have le {m n : ℕ} (h : m ≤ n) : (m : ℕ∞) ≤ n := by exact_mod_cast h
    exact ht (((Overwrites.equiv_ordConnected P i (le (by omega : a ≤ t - 1)) (le (by omega : t - 1 ≤ b))
      h).symm).trans P
      (Overwrites.equiv_ordConnected P i (le h1.le) (le h2) h))
  · induction b, hab using Nat.le_induction with
    | base => exact fun _ => P.equiv_refl i _
    | succ b hab ih =>
      intro h
      refine (ih fun t ht hb => h t ht ⟨hb.1, by omega⟩).trans P (not_not.1 fun hc => h (b + 1) ?_ ⟨by omega, le_rfl⟩)
      exact hc

theorem infinite_classes_iff [Finite E] (i : ι) : Infinite (Quotient (P.classes i)) ↔ (P.cuts i).Infinite := by
  constructor
  · intro h hf
    obtain ⟨N, hN⟩ := hf.bddAbove
    refine not_finite_iff_infinite.2 h (Finite.of_surjective
      (fun x : Option (Fin (N + 1)) => Quotient.mk (P.classes i) (x.elim ⊤ fun n => (n : ℕ))) fun q => ?_)
    induction q using Quotient.inductionOn with | _ p
    induction p using ENat.recTopCoe with
    | top => exact ⟨none, rfl⟩
    | coe p =>
      refine ⟨some ⟨min p N, by omega⟩, Quotient.sound ((P.equiv_iff_no_cut i (min_le_left p N)).2 fun t ht h => ?_)⟩
      have := hN ht
      omega
  · intro h
    have := h.to_subtype
    refine Infinite.of_injective (fun t : P.cuts i => Quotient.mk (P.classes i) (t : ℕ)) fun s t hst => ?_
    have key {s t : P.cuts i} (h : P.Equiv i (s : ℕ) (t : ℕ)) : t ≤ s :=
      not_lt.1 fun hlt => (P.equiv_iff_no_cut i (Nat.le_of_lt hlt)).1 h t t.2 ⟨hlt, le_rfl⟩
    exact le_antisymm (key (Quotient.exact hst).symm) (key (Quotient.exact hst))

variable {P} {f : E} {C : ℕ} (hD : P.D f = ∅) (hC : P.c f = C)
include hD hC

theorem equiv_cap (i : ι) (p : ℕ∞) : P.Equiv i p (min p (C + 1)) := by
  rcases le_total p (C + 1) with h | h
  · rw [min_eq_left h]; exact P.equiv_refl i p
  · have : P.c f < C + 1 := by rw [hC]; exact_mod_cast Nat.lt_succ_self C
    rw [min_eq_right h]; exact fun w => P.F_update_threshold w i hD (this.trans_le h) this

theorem cuts_subset (i : ι) : P.cuts i ⊆ Set.Icc 1 (C + 1) := by
  intro t ht
  refine ⟨Nat.pos_of_ne_zero ?_, not_lt.1 fun h => ht ?_⟩
  · rintro rfl; exact ht (P.equiv_refl i _)
  · exact fun w => P.F_update_threshold w i hD (hC ▸ by exact_mod_cast (by omega : C < t - 1))
      (hC ▸ by exact_mod_cast (by omega : C < t))

theorem card_classes_le (i : ι) : Finite (Quotient (P.classes i)) ∧ Nat.card (Quotient (P.classes i)) ≤ C + 2 := by
  have : Surjective fun n : Fin (C + 2) => Quotient.mk (P.classes i) (n : ℕ) := fun q => by
    induction q using Quotient.inductionOn with | _ p
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top (C + 1)) (min_le_right p _))
    have hle : n ≤ C + 1 := by have := min_le_right p ((C + 1 : ℕ) : ℕ∞); rw [← hn] at this; exact_mod_cast this
    exact ⟨⟨n, by omega⟩, Quotient.sound (by have := (equiv_cap hD hC i p).symm; push_cast at hn; rwa [← hn] at this)⟩
  exact ⟨.of_surjective _ this, by simpa using Nat.card_le_card_of_surjective _ this⟩

theorem card_record_le [Fintype ι] :
    Nat.card (∀ i, Quotient (P.classes i)) ≤ (C + 2) ^ Fintype.card ι := by
  rw [Nat.card_pi]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (card_classes_le hD hC i).2

end Field

namespace DoubleWithdrawal

theorem equiv_iff (i : Fin 4) (a b : ℕ∞) : account.Equiv i a b ↔ min a 3 = min b 3 := by
  have cap (p : ℕ∞) : account.Equiv i p (min p 3) :=
    Field.equiv_cap (P := account) (f := 0) (C := 2) rfl rfl i p
  refine ⟨fun h => ?_, fun h => (cap a).trans _ (h ▸ (cap b).symm)⟩
  have cases (p : ℕ∞) : ∃ m : Fin 4, min p 3 = (m : ℕ) := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) (min_le_right p _))
    have : n ≤ 3 := by have := min_le_right p ((3 : ℕ) : ℕ∞); rw [← hn] at this; exact_mod_cast this
    exact ⟨⟨n, by omega⟩, hn.symm⟩
  have sep : ∀ i m n : Fin 4, m < n → ¬ account.Equiv i (m : ℕ) (n : ℕ) := by
    intro i m n hmn h
    have := fun e => Set.ext_iff.1 (h (update (if i = 3 then ![0, 0, ⊤, 0] else ![0, 0, 0, ⊤]) (if i = 0 then 1 else 0)
      (if n = 1 then 1 else 0))) e
    simp only [mem_F, K_eq] at this
    clear h; revert i m n; decide
  replace h := ((cap a).symm.trans _ h).trans _ (cap b)
  obtain ⟨m, hm⟩ := cases a
  obtain ⟨n, hn⟩ := cases b
  rw [hm, hn] at h ⊢
  rcases lt_trichotomy m n with hmn | rfl | hmn
  exacts [(sep i m n hmn h).elim, rfl, (sep i n m hmn h.symm).elim]

theorem card_record : (∀ i, Nat.card (Quotient (account.classes i)) = 4) ∧
    Nat.card (∀ i, Quotient (account.classes i)) = 256 := by
  have h (i : Fin 4) : Nat.card (Quotient (account.classes i)) = 4 := by
    obtain ⟨hf, hle⟩ := Field.card_classes_le (P := account) (f := 0) (C := 2) rfl rfl i
    refine le_antisymm hle ?_
    have : Injective fun n : Fin 4 => Quotient.mk (account.classes i) (n : ℕ) := fun m n h => by
      have := (equiv_iff i _ _).1 (Quotient.exact h)
      clear h; revert m n; decide
    simpa using Nat.card_le_card_of_injective _ this
  exact ⟨h, by simp [Nat.card_pi, h]⟩

end DoubleWithdrawal

theorem SharedCost.one_withdrawal : account.F ![2, 2] = account.F ![3, 1] ∧ ¬ account.Equiv 0 2 3 ∧
    ¬ account.Equiv 1 2 1 ∧ account.F (update ![2, 2] 1 0) ≠ account.F (update ![3, 1] 1 0) := by
  refine ⟨Set.ext fun b => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mem_F, mem_F]; revert b; decide
  · have := Set.ext_iff.1 (h 0) true
    rw [mem_F, mem_F] at this; revert this; decide
  · have := Set.ext_iff.1 (h fun _ => 2) false
    rw [mem_F, mem_F] at this; revert this; decide
  · have := Set.ext_iff.1 h true
    rw [mem_F, mem_F] at this; revert this; decide

end Cascade.Answer.Field.Repricing
