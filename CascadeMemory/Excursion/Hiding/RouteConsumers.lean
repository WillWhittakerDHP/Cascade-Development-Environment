import Mathlib.Data.Finset.Image

/-!
# What path, isolation, delivery and continuing supply need from a family

A family of configurations of two parallel passages is a finite set of pairs of capacities.  The capacities possible
for each passage alone determine whether some path is possible (`SameAlone.path_iff`); isolation is possible iff `0`
is a possible total (`zero_mem_totals`).  The capacities of each passage alone do not determine whether isolation is
possible; the capacities of each alone and the possibility of isolation do not determine the possible totals
(`totals`); and the possible totals do not determine the possible capacities of the second passage,
`F.image Prod.snd`, which are what is supplied when the first is lost (`accounts_differ`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteConsumers

/-- Both passages alone have the same possible capacities in the two families. -/
def SameAlone (F G : Finset (ℕ × ℕ)) : Prop := F.image Prod.fst = G.image Prod.fst ∧ F.image Prod.snd = G.image Prod.snd

/-- The possible totals. -/
def totals (F : Finset (ℕ × ℕ)) : Finset ℕ := F.image fun g => g.1 + g.2

theorem SameAlone.path_iff {F G : Finset (ℕ × ℕ)} (h : SameAlone F G) :
    (∃ g ∈ F, g ≠ (0, 0)) ↔ ∃ g ∈ G, g ≠ (0, 0) := by
  have key : ∀ F : Finset (ℕ × ℕ),
      (∃ g ∈ F, g ≠ (0, 0)) ↔ (∃ a ∈ F.image Prod.fst, a ≠ 0) ∨ ∃ b ∈ F.image Prod.snd, b ≠ 0 := fun F => by
    simp only [Finset.exists_mem_image, ← exists_or, ← and_or_left, ne_eq, Prod.ext_iff, not_and_or]
  rw [key, key, h.1, h.2]

theorem zero_mem_totals {F : Finset (ℕ × ℕ)} : 0 ∈ totals F ↔ (0, 0) ∈ F := by
  simp [totals]

theorem accounts_differ :
    (SameAlone {(1, 0), (0, 1)} {(1, 0), (0, 1), (0, 0)} ∧
        0 ∉ totals {(1, 0), (0, 1)} ∧ 0 ∈ totals {(1, 0), (0, 1), (0, 0)}) ∧
      (SameAlone {(1, 1), (0, 0)} {(1, 0), (0, 1), (0, 0)} ∧
        totals {(1, 1), (0, 0)} = {0, 2} ∧ totals {(1, 0), (0, 1), (0, 0)} = {0, 1}) ∧
      totals {(2, 0)} = totals {(1, 1)} ∧
        Finset.image Prod.snd {((2 : ℕ), (0 : ℕ))} ≠ Finset.image Prod.snd {((1 : ℕ), (1 : ℕ))} := by
  unfold SameAlone totals; decide

end Cascade.Excursion.Hiding.RouteConsumers
