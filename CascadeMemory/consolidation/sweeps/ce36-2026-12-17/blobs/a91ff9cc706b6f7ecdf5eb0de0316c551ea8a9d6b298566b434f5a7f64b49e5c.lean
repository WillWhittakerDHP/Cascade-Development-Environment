import Cascade.Chain
/-! CE-22 VC1: `Cascade.Chain.chain_sound` without its hypothesis `gs ≠ []` is false.
Witness: o := false, w := fun _ => 0, gs := [], i := 0, prev := .tt.
`chain false 0 .tt [] = []`, so the constraint hypothesis is vacuous; the left side reads
`w (.aux (0 + 0 - 1)) != 0 = false`, the right side is `accB false true [] = true`. -/
open Cascade Cascade.Chain

/-- The statement of `chain_sound` with `gs ≠ []` deleted. -/
def ChainSoundWithoutNonempty : Prop :=
  ∀ (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w))

theorem chainSound_needs_nonempty : ¬ ChainSoundWithoutNonempty := by
  intro h
  have := h false (fun _ => 0) [] 0 .tt (by simp [chain])
  simp [accB, G.eval] at this

/-- Why: on the empty list the constraint hypothesis is vacuous and the right side is just
`prev.eval w`, while the left side reads the unconstrained variable `aux (i - 1)`. -/
theorem chainSound_nil_reads (o : Bool) (w : GV → Nat) (i : Nat) (prev : G) :
    (∀ c ∈ chain o i prev [], c.eval w = true) ∧
    accB o (prev.eval w) (([] : List G).map (·.eval w)) = prev.eval w := by
  simp [chain, accB]

/-- Sanity: the release theorem itself, with the hypothesis, applies to a nonempty list. -/
example (o : Bool) (w : GV → Nat) (g : G) (i : Nat) (prev : G)
    (hc : ∀ c ∈ chain o i prev [g], c.eval w = true) :
    (w (.aux (i + [g].length - 1)) != 0) = accB o (prev.eval w) ([g].map (·.eval w)) :=
  chain_sound o w [g] i prev (by simp) hc
