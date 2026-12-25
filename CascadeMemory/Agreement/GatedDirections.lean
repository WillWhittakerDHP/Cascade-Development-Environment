import Cascade.Agreement
import Cascade.Reversal

/-!
# A relation gated in each of its two directions

The forward and backward directions of a relation hold exactly when their gates do (`linkQ_directions`).  The answers
for each direction separately do not fix which are active together: over a family in which the gate holds at some member
and fails at another, one gate for both directions and complementary gates give each direction the same answers
(`directions_not_joint`).
-/
set_option autoImplicit false

namespace Cascade.Agreement.GatedDirections
open Prep Ops

/-- A relation between `0` and `1`, active forward under the gate `g` and backward under `h`: each direction is
an edge with its own gate. -/
def directions (g h : Gate) : List GEdge := [⟨0, 1, g⟩, ⟨1, 0, h⟩]

def Forward (g h : Gate) (W : World) : Prop := LinkQ W 2 1 [0] [1] (directions g h)
def Backward (g h : Gate) (W : World) : Prop := LinkQ W 2 1 [1] [0] (directions g h)

theorem linkQ_directions (g h : Gate) (W : World) :
    (Forward g h W ↔ g.Holds W) ∧ (Backward g h W ↔ h.Holds W) := by
  have one : ∀ a z : Fin 2, LinkQ W 2 1 [a] [z] (directions g h) ↔
      ∃ e ∈ directions g h, e.src = a.val ∧ e.dst = z.val ∧ e.gate.Holds W := by
    intro a z
    constructor
    · rintro ⟨_, ha, _, hz, k, h1, h2, w⟩
      obtain rfl := List.mem_singleton.1 ha
      obtain rfl := List.mem_singleton.1 hz
      obtain rfl : k = 1 := by omega
      cases w with
      | cons e he hs hd hg w' => cases w'; exact ⟨e, he, hs, hd, hg⟩
    · rintro ⟨e, he, hs, hd, hg⟩
      exact ⟨a, by simp, z, by simp, 1, le_rfl, le_rfl, .cons e he hs hd hg (.nil z)⟩
  rw [Forward, Backward, one, one]
  simp [directions]

theorem directions_not_joint (Γ : Set World) (g : Gate) (yes : ∃ W ∈ Γ, g.Holds W) (no : ∃ W ∈ Γ, ¬ g.Holds W) :
    Answer.Field Γ (Forward g g) = Answer.Field Γ (Forward g g.not) ∧
      Answer.Field Γ (Backward g g) = Answer.Field Γ (Backward g g.not) ∧
      (∀ W, Forward g g W ↔ Backward g g W) ∧ ∀ W, Forward g g.not W ↔ ¬ Backward g g.not W := by
  have fwd : ∀ g h, Forward g h = g.Holds := fun g h => funext fun W => propext (linkQ_directions g h W).1
  have bwd : ∀ g h, Backward g h = h.Holds := fun g h => funext fun W => propext (linkQ_directions g h W).2
  simp only [fwd, bwd, Gate.Holds, not_not, implies_true, and_true, true_and]
  obtain ⟨W, hW, y⟩ := yes
  obtain ⟨W', hW', n⟩ := no
  ext v
  by_cases hv : v <;> simp only [Answer.Field, Set.mem_image, hv, eq_iff_iff, iff_true, iff_false, not_not]
  · exact ⟨fun _ => ⟨W', hW', n⟩, fun _ => ⟨W, hW, y⟩⟩
  · exact ⟨fun _ => ⟨W, hW, y⟩, fun _ => ⟨W', hW', n⟩⟩

end Cascade.Agreement.GatedDirections
