import Cascade.Chain

/-!
# CE-22 (a): is `gs ≠ []` needed in `Cascade.Chain.chain_sound`?

1. `chain_sound_nil_false`: the statement of `chain_sound` with the hypothesis `gs ≠ []` deleted
   is false (a witness at `gs = []`).
2. `chain_sound_cons`: the same content stated over `g :: gs`; no non-emptiness hypothesis and
   no truncated subtraction.  Derived from the release's `chain_sound`.
3. `lastG` / `chain_sound_total`: a hypothesis-free statement for every list, reading `prev`
   itself when the list is empty.
4. `chain_sound_cons_direct`: the cons form proved by its own induction, without calling
   `chain_sound`, to show the hypothesis plays no role in the argument once the
   reading index is stated for non-empty lists.
-/

namespace CE22
open Cascade Cascade.Chain

/-- The release statement with `gs ≠ []` removed. -/
def ChainSoundNoHyp : Prop :=
  ∀ (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w))

/-- Without `gs ≠ []` the statement is false: take `gs = []`, `i = 0`, `prev = .tt`,
`w = 0`.  The chain is empty, so the constraint hypothesis is vacuous; the left side reads
`aux 0` (= `aux (0 + 0 - 1)`), which is `0`, while the right side is `prev.eval w = true`. -/
theorem chain_sound_nil_false : ¬ ChainSoundNoHyp := by
  intro h
  have := h true (fun _ => 0) [] 0 .tt (by simp [chain])
  simp [accB, G.eval] at this

/-- Cons form: no hypothesis, no `- 1`. -/
theorem chain_sound_cons (o : Bool) (w : GV → Nat) (g : G) (gs : List G) (i : Nat) (prev : G)
    (hc : ∀ c ∈ chain o i prev (g :: gs), c.eval w = true) :
    (w (.aux (i + gs.length)) != 0) = accB o (prev.eval w) ((g :: gs).map (·.eval w)) := by
  have := chain_sound o w (g :: gs) i prev (by simp) hc
  simpa using this

/-- The accumulator the chain makes available after reading `gs` from index `i`:
`prev` itself if nothing was read, otherwise the last auxiliary bit. -/
def lastG (i : Nat) (prev : G) : List G → G
  | [] => prev
  | g :: gs => .bit (.aux (i + gs.length))

/-- Hypothesis-free form for every list. -/
theorem chain_sound_total (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G)
    (hc : ∀ c ∈ chain o i prev gs, c.eval w = true) :
    (lastG i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w)) := by
  cases gs with
  | nil => simp [lastG, accB]
  | cons g gs =>
    simp only [lastG, G.eval]
    exact chain_sound_cons o w g gs i prev hc

/-- The cons form proved directly by induction on the tail (generalizing `i` and `prev`),
without using the release's `chain_sound`. -/
theorem chain_sound_cons_direct (o : Bool) (w : GV → Nat) :
    ∀ (gs : List G) (g : G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev (g :: gs), c.eval w = true) →
    (w (.aux (i + gs.length)) != 0) = accB o (prev.eval w) ((g :: gs).map (·.eval w))
  | [], g, i, prev, hc => by
    have := hc (iffG (.bit (.aux i)) (opG o prev g)) (by simp [chain])
    rw [eval_iffG, eval_opG] at this
    simp only [G.eval, beq_iff_eq] at this
    simpa [accB] using this
  | g' :: gs, g, i, prev, hc => by
    have h0 := hc (iffG (.bit (.aux i)) (opG o prev g)) (by simp [chain])
    rw [eval_iffG, eval_opG] at h0
    simp only [G.eval, beq_iff_eq] at h0
    have ih := chain_sound_cons_direct o w gs g' (i + 1) (.bit (.aux i))
      (fun c hcm => hc c (by simp only [chain] at hcm ⊢; exact List.mem_cons_of_mem _ hcm))
    have hidx : i + (g' :: gs).length = i + 1 + gs.length := by simp; omega
    rw [hidx, ih]
    simp only [G.eval, h0, accB, List.map_cons, List.foldl_cons]

end CE22
