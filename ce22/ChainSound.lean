import Cascade.Chain

/-!
# CE-22 (a): is `gs ≠ []` needed in `Cascade.Chain.chain_sound`?

1. `chain_sound_nil_false`: without the hypothesis the statement is false at `gs = []`.
2. `lastG` / `chain_sound'`: a version with no hypothesis, where the read-out is
   `lastG i prev gs` (that is `prev` when the chain is empty and `bit (aux (i+|gs|-1))` otherwise).
3. `chain_sound_of_sound'`: the original theorem follows from it.
4. `chain_sound_nil_of_prev_aux`: the `[]` case is true whenever `prev = bit (aux (i-1))`,
   which is the only `prev` the recursion ever passes.
-/

namespace CE22
open Cascade Cascade.Chain

/-- The statement of `chain_sound` with the hypothesis `gs ≠ []` removed. -/
def SoundNoHyp : Prop :=
  ∀ (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w))

/-- Counterexample: `gs = []`, `prev = tt`, `w = 0`. -/
theorem chain_sound_nil_false : ¬ SoundNoHyp := by
  intro h
  have := h true (fun _ => 0) [] 0 .tt (by simp [chain])
  simp [accB, G.eval] at this

/-- The accumulator that the chain's output actually lives in. -/
def lastG : Nat → G → List G → G
  | _, prev, [] => prev
  | i, _, _ :: gs => lastG (i + 1) (.bit (.aux i)) gs

theorem lastG_cons (i : Nat) (prev g : G) (gs : List G) :
    lastG i prev (g :: gs) = lastG (i + 1) (.bit (.aux i)) gs := rfl

theorem lastG_of_ne : ∀ (gs : List G) (i : Nat) (prev : G), gs ≠ [] →
    lastG i prev gs = .bit (.aux (i + gs.length - 1))
  | [], _, _, h => absurd rfl h
  | [_], i, _, _ => by simp [lastG]
  | _ :: g' :: gs, i, prev, _ => by
    rw [show lastG i prev (_ :: g' :: gs) = lastG (i + 1) (.bit (.aux i)) (g' :: gs) from rfl,
      lastG_of_ne (g' :: gs) (i + 1) _ (by simp)]
    congr 2; simp; omega

/-- Hypothesis-free soundness: the last accumulator (or `prev`, if there is none) reads the fold. -/
theorem chain_sound' (o : Bool) (w : GV → Nat) : ∀ (gs : List G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (lastG i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w))
  | [], _, _, _ => by simp [lastG, accB]
  | g :: gs, i, prev, hc => by
    have h0 := hc (iffG (.bit (.aux i)) (opG o prev g)) (by simp [chain])
    rw [eval_iffG, eval_opG] at h0
    simp only [beq_iff_eq] at h0
    have ih := chain_sound' o w gs (i + 1) (.bit (.aux i))
      (fun c hcm => hc c (by simp only [chain]; exact List.mem_cons_of_mem _ hcm))
    show (lastG (i + 1) (.bit (.aux i)) gs).eval w = _
    rw [ih, h0]
    simp [accB, List.foldl_cons]

/-- The original theorem is a corollary. -/
theorem chain_sound_of_sound' (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G)
    (hne : gs ≠ []) (hc : ∀ c ∈ chain o i prev gs, c.eval w = true) :
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w)) := by
  have := chain_sound' o w gs i prev hc
  rw [lastG_of_ne gs i prev hne] at this
  simpa [G.eval] using this

/-- At `gs = []` the original conclusion holds whenever `prev` is the previous accumulator bit. -/
theorem chain_sound_nil_of_prev_aux (o : Bool) (w : GV → Nat) (i : Nat) :
    (w (.aux (i + 1 + ([] : List G).length - 1)) != 0) =
      accB o ((G.bit (.aux i)).eval w) (([] : List G).map (·.eval w)) := by
  simp [accB, G.eval]

/-- Cross-check that the original still states what we think. -/
example : ∀ (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G), gs ≠ [] →
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w)) :=
  chain_sound

end CE22

#print axioms CE22.chain_sound_nil_false
#print axioms CE22.chain_sound'
#print axioms CE22.chain_sound_of_sound'
#print axioms Cascade.Chain.chain_sound
