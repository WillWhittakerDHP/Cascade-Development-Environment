import Cascade.Support
import Cascade.Family

/-!
# Withdrawal · replacing a reading that stays while other premises may go

A situation of the base is admitted after the premises in `Y` are withdrawn from the stock `C` exactly when all premises
of `C` that it violates lie in `Y` (`mem_fam_sdiff_iff`).

* Two readings `e` and `f` that stay in force leave the same family after every withdrawal in `D` exactly when they
  agree on each situation of the base whose violated premises all lie in one member of `D`
  (`restrict_fam_sdiff_eq_iff`).  Agreement on the situations admitted now is not enough
  (`Cascade.Withdrawal.Reopening.Examples.SameFamily.withdrawal_differs`).
* A test of the situations admitted now identifies answers that remain determined over a larger family exactly when it
  separates each present situation from every situation of the larger family with another answer
  (`determined_fibre_iff`).  This can take more outcomes than telling the present situations apart
  (`Examples.two_outcomes_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.ReplacedReadings

open Cascade.Support Cascade.Family Cascade.Answer

variable {M P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P}

theorem mem_fam_sdiff_iff {Y : Set P} {m : M} :
    m ∈ fam base prem (C \ Y) ↔ m ∈ base ∧ {p | p ∈ C ∧ ¬ prem p m} ⊆ Y :=
  and_congr_right fun _ =>
    ⟨fun h _ hp => by_contra fun hY => hp.2 (h _ ⟨hp.1, hY⟩),
      fun h _ hp => by_contra fun hn => hp.2 (h ⟨hp.1, hn⟩)⟩

theorem restrict_fam_sdiff_eq_iff {D : Set (Set P)} {e f : M → Prop} :
    (∀ Y ∈ D, restrict (fam base prem (C \ Y)) e = restrict (fam base prem (C \ Y)) f) ↔
      ∀ m ∈ base, (∃ Y ∈ D, {p | p ∈ C ∧ ¬ prem p m} ⊆ Y) → (e m ↔ f m) := by
  constructor
  · rintro h m hm ⟨Y, hY, hsub⟩
    simpa [restrict, mem_fam_sdiff_iff.2 ⟨hm, hsub⟩] using Set.ext_iff.1 (h Y hY) m
  · refine fun h Y hY => Set.ext fun m => and_congr_right fun hm => ?_
    obtain ⟨hb, hsub⟩ := mem_fam_sdiff_iff.1 hm
    exact h m hb ⟨Y, hY, hsub⟩

theorem determined_fibre_iff {A O : Type} {Γ Δ : Set M} (h : Γ ⊆ Δ) (q : M → A) (t : M → O) :
    (∀ x ∈ Γ, Field.Determined (restrict Δ fun y => t y = t x) q (q x)) ↔
      ∀ x ∈ Γ, ∀ y ∈ Δ, q x ≠ q y → t x ≠ t y :=
  ⟨fun hd x hx y hy hq ht => hq ((hd x hx).2 y ⟨hy, ht.symm⟩).symm,
    fun hs x hx => ⟨⟨x, h hx, rfl⟩, fun y hy => by_contra fun hq => hs x hx y hy.1 (Ne.symm hq) hy.2.symm⟩⟩

namespace Examples

/-! The situations are `0`, `1` and `2`; those admitted now are `1` and `2`. -/

theorem two_outcomes_not_enough :
    let Γ : Set (Fin 3) := {m | m ≠ 0}
    (∃ t : Fin 3 → Bool, ∀ x ∈ Γ, Field.Determined (restrict Γ fun y => t y = t x) id x) ∧
      ¬ ∃ t : Fin 3 → Bool, ∀ x ∈ Γ, Field.Determined (restrict Set.univ fun y => t y = t x) id x := by
  intro Γ
  refine ⟨⟨(decide <| · = 1), (determined_fibre_iff subset_rfl id _).2 ?_⟩, fun ⟨t, h⟩ => ?_⟩
  · simp only [Γ, Set.mem_ofPred_eq]
    decide
  · have := (determined_fibre_iff (Set.subset_univ Γ) id t).1 h
    have h1 := this 1 (by simp [Γ]) 0 trivial (by decide)
    have h2 := this 2 (by simp [Γ]) 0 trivial (by decide)
    have h3 := this 1 (by simp [Γ]) 2 trivial (by decide)
    exact h3 ((Bool.eq_not.2 h1).trans (Bool.eq_not.2 h2).symm)

end Examples

end Cascade.Withdrawal.ReplacedReadings
