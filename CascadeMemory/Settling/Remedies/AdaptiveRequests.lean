import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Policies that request reports and confinements

A policy reads tests, receives requested reports, asks that the case be confined, and finally responds.  It settles a
family iff the policy without its confinements settles the cases that every confinement met on their own route lets
through (`Policy.settles_iff`), so one confinement to those cases at the start does the same.  When the confinements
come from a menu, a confinement chosen after a reading can keep strictly more cases than every initial choice from the
menu that leaves a settleable family (`Policy.confine_after_reading`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- A course of inquiry that may confine the cases.  `ask` is a reading of a test or the receipt of a requested report,
which the indices tell apart; `confine C` has the case confined to `C` from then on. -/
inductive Policy (X ι O Y : Type) where
  | stop : Y → Policy X ι O Y
  | ask : ι → (O → Policy X ι O Y) → Policy X ι O Y
  | confine : Set X → Policy X ι O Y → Policy X ι O Y

namespace Policy

/-- Every branch ends in a response acceptable throughout the cases then live. -/
def settles (R : X → Y → Prop) (t : ι → X → O) : Policy X ι O Y → Set X → Prop
  | .stop y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)
  | .confine C p, Γ => settles R t p (Γ ∩ C)

/-- The same course without its confinements. -/
def strat : Policy X ι O Y → Tree ι O Y
  | .stop y => .done y
  | .ask i k => .ask i fun o => (k o).strat
  | .confine _ p => p.strat

/-- The cases that every confinement met on their own route lets through. -/
def kept (t : ι → X → O) : Policy X ι O Y → Set X
  | .stop _ => Set.univ
  | .ask i k => {x | x ∈ kept t (k (t i x))}
  | .confine C p => C ∩ kept t p

theorem settles_iff (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (p : Policy X ι O Y) (Γ : Set X), p.settles R t Γ ↔ Settling.settles R t p.strat (Γ ∩ p.kept t)
  | .stop y, Γ => by simp [settles, strat, kept, Settling.settles]
  | .ask i k, Γ => forall_congr' fun o => by
      have : cell t (Γ ∩ {x | x ∈ kept t (k (t i x))}) i o = cell t Γ i o ∩ kept t (k o) := by
        ext x; simp only [cell, Set.mem_inter_iff, Set.mem_setOf_eq]; grind
      exact (settles_iff R t (k o) _).trans (this ▸ Iff.rfl)
  | .confine C p, Γ => by rw [settles, settles_iff R t p, strat, kept, Set.inter_assoc]

/- The menu offers `{0, 3, 4}` and `{0, 1, 2}`.  One confinement after the reading settles; a fixed choice settles only
by making both, which keeps `0` alone. -/
theorem confine_after_reading :
    let R := fun x y : Fin 5 => x = y
    let t := fun (_ : Unit) (x : Fin 5) => decide (x < 2)
    let C : Bool → Set (Fin 5) := fun b => if b then {0, 3, 4} else {0, 1, 2}
    let p : Policy (Fin 5) Unit Bool (Fin 5) := .ask () fun b => .confine (C b) (.stop (if b then 0 else 2))
    p.settles R t Set.univ ∧ ∀ S ⊆ Set.range C, ∀ n, Settleable R t Set.univ n (⋂₀ S) → ⋂₀ S ⊂ p.kept t := by
  intro R t C p
  have pair {a b : Fin 5} {Γ : Set (Fin 5)} {n : ℕ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) (ht : t () a = t () b) :
      ¬ Settleable R t Set.univ n Γ :=
    not_settleable_of_obstruction R t Set.univ (Set.pair_subset ha hb) ⟨a, .inl rfl⟩
      (by rintro ⟨⟩ - x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact ht | exact ht.symm)
      (fun ⟨y, hy⟩ => hab ((hy a (.inl rfl)).trans (hy b (.inr rfl)).symm)) n
  refine ⟨by intro b; cases b <;> simp [settles, cell, t, C, R] <;> intro x <;> fin_cases x <;> simp,
    fun S hS n h => ?_⟩
  have mem (b : Bool) : C b ∈ S := by
    by_contra hb
    have hS' : ∀ D ∈ S, D = C !b := by
      intro D hD
      obtain ⟨c, rfl⟩ := hS hD
      cases b <;> cases c <;> first | rfl | exact absurd hD hb
    cases b
    · exact pair (a := 3) (b := 4) (fun D hD => hS' D hD ▸ by simp [C]) (fun D hD => hS' D hD ▸ by simp [C])
        (by decide) (by decide) h
    · exact pair (a := 0) (b := 1) (fun D hD => hS' D hD ▸ by simp [C]) (fun D hD => hS' D hD ▸ by simp [C])
        (by decide) (by decide) h
  refine ⟨fun x hx => ?_, fun hk => ?_⟩
  · have h1 := hx _ (mem true)
    have h2 := hx _ (mem false)
    fin_cases x <;> simp_all [C, p, kept, t]
  · have h2 : (2 : Fin 5) ∈ p.kept t := by simp [p, kept, t, C]
    simpa [C] using hk h2 _ (mem true)

end Policy

end Cascade.Settling.Remedies
