import CascadeMemory.Dynamics.Bisimulation.PositiveModalFormulas
import Organization.Lift

/-!
# Modal formulas read on regions

Each `y : Y` stands for a set `g y` of states of a transition system.  A positive modal formula is read on `Y`
(`Formula.HoldsOn`) with a literal true at `y` when it is true at all states of `g y`, a step `◇` to `z` when every
state of `g y` steps into `g z` (`Organization.Lift.Cov`), and a step `□` considered to `z` when some state of `g y`
steps into `g z` (`Organization.Lift.Ex`).  If every state that some step reaches lies in some region, what holds at `y`
in this reading holds at all states of `g y` (`Formula.HoldsOn.holds`).  The regions may overlap.  Without the cover a
step out of all regions is missed, and the case of `□` fails (`holdsOn_needs_cover`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation.PositiveModal

open Organization.Lift

variable {S Y A Λ : Type}

/-- Truth of a formula at a region: `◇` asks that all states of the region step into the next one, and `□` looks at the
regions that some state of it steps into. -/
def Formula.HoldsOn (T : LTS S A) (v : Λ → Set S) (g : Y → Set S) : Formula Λ A → Y → Prop
  | lit l, y => g y ⊆ v l
  | tt, _ => True
  | ff, _ => False
  | and φ ψ, y => φ.HoldsOn T v g y ∧ ψ.HoldsOn T v g y
  | or φ ψ, y => φ.HoldsOn T v g y ∨ ψ.HoldsOn T v g y
  | dia a φ, y => ∃ z, Cov (T.step a) (g y) (g z) ∧ φ.HoldsOn T v g z
  | box a φ, y => ∀ z, Ex (T.step a) (g y) (g z) → φ.HoldsOn T v g z

theorem Formula.HoldsOn.holds {T : LTS S A} {v : Λ → Set S} {g : Y → Set S}
    (hcov : ∀ a s t, T.step a s t → ∃ z, t ∈ g z) {φ : Formula Λ A} {y : Y} (h : φ.HoldsOn T v g y) :
    ∀ s ∈ g y, φ.Holds T v s := by
  induction φ generalizing y with
  | lit l => exact fun s hs => h hs
  | tt => exact fun _ _ => trivial
  | ff => exact h.elim
  | and φ ψ i j => exact fun s hs => ⟨i h.1 s hs, j h.2 s hs⟩
  | or φ ψ i j => exact fun s hs => h.imp (i · s hs) (j · s hs)
  | dia a φ i =>
    obtain ⟨z, hz, h⟩ := h
    intro s hs
    obtain ⟨t, ht, hst⟩ := hz s hs
    exact ⟨t, hst, i h t ht⟩
  | box a φ i =>
    intro s hs t hst
    obtain ⟨z, hz⟩ := hcov a s t hst
    exact i (h z ⟨s, hs, t, hz, hst⟩) t hz

theorem holdsOn_needs_cover : ∃ (T : LTS Bool Unit) (g : Unit → Set Bool) (φ : Formula Empty Unit),
    φ.HoldsOn T (fun _ => ∅) g () ∧ ¬ ∀ s ∈ g (), φ.Holds T (fun _ => ∅) s := by
  refine ⟨⟨fun _ s t => s = false ∧ t = true⟩, fun _ => {false}, .box () .ff, ?_, fun h => h false rfl true ⟨rfl, rfl⟩⟩
  rintro _ ⟨_, _, _, h, _, h'⟩
  cases h
  cases h'

end Cascade.Dynamics.Bisimulation.PositiveModal
