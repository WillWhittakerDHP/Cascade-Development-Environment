import CascadeMemory.Family.Restriction.CoordinateRestriction
import Mathlib.Data.Fintype.Prod

/-!
# When a repertoire of physical questions notices every lost account

A guidance act that leaves the fields of a repertoire of physical questions unchanged may still remove a physical
account.  No such act, on any family, removes one exactly when each account is isolated by some question of the
repertoire: that question gives its answer there to no other account (`repertoire_detects_iff`).  Separating the
accounts jointly is not enough: the two coordinates of a pair of Booleans separate all four pairs and isolate none
(`coordinates_not_isolating`).
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

theorem repertoire_detects_iff {P ι : Type} {B : ι → Type} (q : ∀ i, P → B i) :
    (∀ (G : Type) (Γ : Set (P × G)) (g : G → Prop),
      (∀ i, Field (guidanceAct Γ g) (q i ∘ Prod.fst) = Field Γ (q i ∘ Prod.fst)) →
        Prod.fst '' guidanceAct Γ g = Prod.fst '' Γ) ↔
      ∀ p, ∃ i, ∀ p', q i p' = q i p → p' = p := by
  constructor
  · intro h p
    by_contra! hp
    have := h P {s | s.1 = s.2} (· ≠ p) fun i => (Field.mono (guidanceAct_subset _ _) _).antisymm ?_
    · obtain ⟨s, ⟨hs, hne⟩, hp'⟩ := this.ge ⟨(p, p), rfl, rfl⟩
      exact hne (hs.symm.trans hp')
    · rintro _ ⟨⟨r, r'⟩, -, rfl⟩
      by_cases hr : r = p
      · obtain ⟨p', he, hne⟩ := hp i
        exact ⟨(p', p'), ⟨rfl, hne⟩, hr ▸ he⟩
      · exact ⟨(r, r), ⟨rfl, hr⟩, rfl⟩
  · intro h G Γ g hq
    refine (Set.image_mono (guidanceAct_subset Γ g)).antisymm ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, hi⟩ := h s.1
    obtain ⟨t, ht, he⟩ := (hq i).ge ⟨s, hs, rfl⟩
    exact ⟨t, ht, hi _ he⟩

theorem coordinates_not_isolating :
    ∀ p : Bool × Bool, ¬ ∃ i : Bool, ∀ p' : Bool × Bool,
      (bif i then p'.1 else p'.2) = (bif i then p.1 else p.2) → p' = p := by decide

end Cascade.Family.Restriction
