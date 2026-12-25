import Cascade.Relational
import CascadeMemory.Correspondence.Transfer.CarriedAnswers

/-!
# Concerns across a split and across a lapse

If a split relates a bearer to two parts with different answers, the concern is open after it, and restricting the
correspondence to one part settles the concern by that part's answer (`split_choice`).  Replacing a radiator and then
putting it back relates first to last exactly as leaving everything in place does; in between, the concern with that
radiator has no answer in one history and is settled *yes* in the other (`lapse_not_in_composite`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.Carried

open Cascade.Answer Organization.Incidence

variable {S S' A : Type}

theorem split_choice {ρ : S → S' → Prop} {s : S} {t t' : S'} {c' : S' → Option A} (h : ρ s t) (h' : ρ s t')
    (hne : c' t ≠ c' t') : Field.Underdetermined (exImg ρ {s}) c' ∧
      ∀ i, ρ s i → Field.Determined (exImg (fun x y => ρ x y ∧ y = i) {s}) c' (c' i) :=
  ⟨⟨t, ⟨s, rfl, h⟩, t', ⟨s, rfl, h'⟩, hne⟩,
    fun i hi => ⟨⟨i, s, rfl, hi, rfl⟩, by rintro _ ⟨_, _, _, rfl⟩; rfl⟩⟩

namespace Examples.Radiator

/-- The radiator is replaced by the next one. -/
def swap : Sit → Sit → Prop := fun s t => t = (s.1 + 1, s.2)

theorem lapse_not_in_composite :
    Relational.comp swap (flip swap) = Relational.comp Eq Eq ∧
    Field.Determined (exImg (Relational.comp swap (flip swap)) Γ) thatOne (some true) ∧
    Field.Determined (exImg swap Γ) thatOne none ∧ Field.Determined (exImg Eq Γ) thatOne (some true) := by
  have hc : Relational.comp swap (flip swap) = Eq := by
    ext ⟨m, a⟩ ⟨n, b⟩; simp [Relational.comp, swap, flip]
  have he : exImg Eq Γ = Γ := by ext t; simp [exImg]
  have hb : Field.Determined (exImg Eq Γ) thatOne (some true) := by rw [he]; exact bearer_before
  refine ⟨?_, hc ▸ hb, ⟨⟨(1, true), _, rfl, rfl⟩, ?_⟩, hb⟩
  · rw [hc]; ext s t; simp [Relational.comp]
  · rintro _ ⟨_, rfl, rfl⟩; rfl

end Examples.Radiator

end Cascade.Correspondence.Transfer.Carried
