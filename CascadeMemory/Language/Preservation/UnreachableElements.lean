import CascadeMemory.Language.Preservation.FiniteConverses
import Mathlib.Logic.Equiv.Bool

/-!
# Unreachable elements and definable orbits

On a finite interpretation all of whose elements are reachable, tuples satisfying the same formulas lie in one
automorphism orbit (`exists_iso_of_posExNe`).  Reachability is needed: an element in no domain and under no name can
tell two elements apart for automorphisms while no formula does (`agree_not_automorphic`).
-/

set_option autoImplicit false

namespace Cascade.Language.Unreachable

open Function

/-- Two elements `some true` and `some false` in the domain, and an arrow from the first to `none`, which is in no
domain and has no name. -/
def arrow : Interp ⟨Unit, Unit, fun _ => [(), ()]⟩ (Option Bool) :=
  ⟨fun _ => {e | e.isSome}, fun _ => none, fun _ es => es = [some true, none]⟩

theorem agree_not_automorphic :
    (∀ φ, sat arrow (update (update Assign.empty 0 (some (some true))) 1 (some (some true))) φ ↔
      sat arrow (update (update Assign.empty 0 (some (some false))) 1 (some (some false))) φ) ∧
    ¬ ∃ h : Iso arrow arrow, h.equiv (some true) = some false := by
  constructor
  · intro φ
    have hr (b : Bool) : ∀ x e,
        update (update (Assign.empty : Assign (Option Bool)) 0 (some (some b))) 1 (some (some b)) x =
        some e → arrow.Reachable e :=
      Interp.update_reachable (Interp.update_reachable (by simp [Assign.empty]) (.inl ⟨(), rfl⟩)) (.inl ⟨(), rfl⟩)
    have hn r es : ¬ arrow.visiblePart.holds r es := by
      rintro ⟨rfl, h⟩
      rcases h none (by simp) with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    let swap : Iso arrow.visiblePart arrow.visiblePart :=
      ⟨Equiv.boolNot.optionCongr, fun _ e => by cases e <;> rfl, fun _ => rfl,
        fun r es => iff_of_false (hn _ _) (hn _ _)⟩
    rw [← arrow.sat_visiblePart_iff φ _ (hr true), ← arrow.sat_visiblePart_iff φ _ (hr false), ← swap.sat_iff]
    simp only [mapAssign_update, mapAssign_empty]
    rfl
  · rintro ⟨h, ht⟩
    have h1 := (h.holds_iff () [some true, none]).2 rfl
    simp [arrow, ht] at h1

end Cascade.Language.Unreachable
