import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Setoid.Basic

/-!
# What the grouping into connected wholes keeps of the links

Links between parts group the parts into connected wholes: the grouping is the equivalence relation that the links
generate (Mathlib's `Relation.EqvGen.setoid`).

* The grouping by several collections of links together is the join of their groupings (`grouping_iSup`), and every
  grouping is that of some links, itself for one (`grouping_coe`).
* The grouping by the links that two collections have in common is finer than both groupings (`grouping_inf_le`), and
  can be strictly finer than their common refinement.  For symmetric links it never is exactly when there are no three
  parts (`grouping_inf_iff`): with three, two parts can be joined directly in one collection and through the third in
  the other.

So connectivity carries links, a Boolean algebra, onto identifications, which with three parts are not distributive
(`Cascade.Language.Identifications.DistributiveEncoding.no_distributive_encoding`), and keeps adding links but not
taking the common ones.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.Groupings

open Relation (EqvGen)

variable {α : Type*}

theorem grouping_iSup {ι : Sort*} (r : ι → α → α → Prop) :
    EqvGen.setoid (⨆ i, r i) = ⨆ i, EqvGen.setoid (r i) := Setoid.gi.gc.l_iSup

theorem grouping_coe (r : Setoid α) : EqvGen.setoid r = r := Setoid.gi.l_u_eq r

theorem grouping_inf_le (r s : α → α → Prop) : EqvGen.setoid (r ⊓ s) ≤ EqvGen.setoid r ⊓ EqvGen.setoid s :=
  Setoid.gi.gc.monotone_l.map_inf_le r s

theorem grouping_inf_iff :
    (∀ r s : α → α → Prop, (∀ x y, r x y → r y x) → (∀ x y, s x y → s y x) →
        EqvGen.setoid (r ⊓ s) = EqvGen.setoid r ⊓ EqvGen.setoid s) ↔
      ¬ ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  constructor
  · rintro h ⟨a, b, c, hab, hbc, hac⟩
    let r : α → α → Prop := fun x y => (x = a ∧ y = c) ∨ (x = c ∧ y = a)
    let s : α → α → Prop := fun x y => (x = b ∧ y ≠ b) ∨ (y = b ∧ x ≠ b)
    have e := h r s (fun x y h => h.symm.imp And.symm And.symm) fun x y h => h.symm
    have h0 : (EqvGen.setoid r ⊓ EqvGen.setoid s) a c :=
      ⟨.rel _ _ (.inl ⟨rfl, rfl⟩), .trans _ b _ (.rel _ _ (.inr ⟨rfl, hab⟩)) (.rel _ _ (.inl ⟨rfl, hbc.symm⟩))⟩
    rw [← e] at h0
    have bot : EqvGen.setoid (r ⊓ s) ≤ ⊥ := Setoid.eqvGen_le (s := ⊥) (by
      rintro x y ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h | h⟩
      exacts [(hab h.1).elim, (hbc h.1.symm).elim, (hbc h.1.symm).elim, (hab h.1).elim])
    exact hac (bot h0)
  · intro h r s hr hs
    have direct {t : α → α → Prop} (ht : ∀ x y, t x y → t y x) {x y : α} (e : EqvGen t x y) : x = y ∨ t x y := by
      induction e with
      | rel _ _ h => exact .inr h
      | refl _ => exact .inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm (ht _ _)
      | trans x y z _ _ ih ih' =>
        rcases ih with rfl | h1
        · exact ih'
        rcases ih' with rfl | h2
        · exact .inr h1
        by_cases hxy : x = y
        · exact .inr (hxy ▸ h2)
        by_cases hyz : y = z
        · exact .inr (hyz ▸ h1)
        exact .inl (by_contra fun hxz => h ⟨x, y, z, hxy, hyz, hxz⟩)
    refine le_antisymm (grouping_inf_le r s) fun x y e => ?_
    rcases direct hr e.1 with rfl | h1
    · exact .refl _
    rcases direct hs e.2 with rfl | h2
    exacts [.refl _, .rel _ _ ⟨h1, h2⟩]

end Cascade.Organization.Incidence.Groupings
