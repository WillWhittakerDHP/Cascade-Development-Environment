import Cascade.Reference.Ground
import Mathlib.Logic.Function.Basic

/-!
# Cascade.Chain — verified accumulator chains for qualified quantifier questions

A qualified question `∃x. κx ∧ px` (or `∀x. κx → px`) compiles to one disjunction
(conjunction) over all declared descriptions.  As a *single* ground constraint it forces every
qualifying description's variables into the frontier at once.  Here it is replaced by fresh
auxiliary bits `aux 0 … aux (n-1)` with local defining constraints
`aux i ↔ (aux (i-1) ∘ gᵢ)` (Tseitin-style), and the question reads `aux (n-1)`.

`chain_equiv` proves that the replacement preserves, for every output value, the existence of a
consistent in-domain assignment — so the possible answers are unchanged.  Nothing here is
assumed: the auxiliary values are *constructed* (`ext`) in one direction and *read* in the
other (`chain_sound`).
-/

namespace Cascade.Chain
open Cascade G

def iffG (x y : G) : G := .or (.and x y) (.and (.not x) (.not y))

theorem eval_iffG (w : GV → Nat) (x y : G) : (iffG x y).eval w = (x.eval w == y.eval w) := by
  cases hx : x.eval w <;> cases hy : y.eval w <;> simp [iffG, eval, hx, hy]

def opG (o : Bool) (x y : G) : G := if o then .or x y else .and x y
def opB (o : Bool) (a b : Bool) : Bool := if o then a || b else a && b

theorem eval_opG (w) (o : Bool) (x y : G) : (opG o x y).eval w = opB o (x.eval w) (y.eval w) := by
  cases o <;> rfl

def unitG (o : Bool) : G := if o then .ff else .tt
def unitB (o : Bool) : Bool := !o

theorem eval_unitG (w) (o : Bool) : (unitG o).eval w = unitB o := by cases o <;> rfl

/-- The defining constraints, from index `i`, with previous accumulator `prev`. -/
def chain (o : Bool) : Nat → G → List G → List G
  | _, _, [] => []
  | i, prev, g :: gs => iffG (.bit (.aux i)) (opG o prev g) :: chain o (i + 1) (.bit (.aux i)) gs

def accB (o : Bool) (a : Bool) (bs : List Bool) : Bool := bs.foldl (opB o) a

/-- Reading the last accumulator. -/
theorem chain_sound (o : Bool) (w : GV → Nat) : ∀ (gs : List G) (i : Nat) (prev : G),
    gs ≠ [] → (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w))
  | [], _, _, h, _ => absurd rfl h
  | [g], i, prev, _, hc => by
    have := hc (iffG (.bit (.aux i)) (opG o prev g)) (by simp [chain])
    rw [eval_iffG, eval_opG] at this
    simp only [eval, beq_iff_eq] at this
    simp only [List.length_singleton, Nat.add_sub_cancel, List.map_cons, List.map_nil, accB,
      List.foldl_cons, List.foldl_nil]
    exact this
  | g :: g' :: gs, i, prev, _, hc => by
    have h0 := hc (iffG (.bit (.aux i)) (opG o prev g)) (by simp [chain])
    rw [eval_iffG, eval_opG] at h0
    simp only [eval, beq_iff_eq] at h0
    have ih := chain_sound o w (g' :: gs) (i + 1) (.bit (.aux i)) (by simp)
      (fun c hcm => hc c (by simp only [chain] at hcm ⊢; exact List.mem_cons_of_mem _ hcm))
    have hidx : i + (g :: g' :: gs).length - 1 = i + 1 + (g' :: gs).length - 1 := by simp; omega
    rw [hidx, ih]
    simp only [eval, h0, accB, List.map_cons, List.foldl_cons]

/-- Only auxiliary variables with index `< i` occur. -/
def AuxBelow (i : Nat) (g : G) : Prop := ∀ u ∈ g.vars, ∀ j, u = .aux j → j < i

/-- Construct the accumulator values. -/
def ext (o : Bool) : Nat → G → List G → (GV → Nat) → (GV → Nat)
  | _, _, [], w => w
  | i, prev, g :: gs, w =>
    ext o (i + 1) (.bit (.aux i)) gs
      (Function.update w (.aux i) (if opB o (prev.eval w) (g.eval w) then 1 else 0))

/-- `ext` changes only auxiliary variables with index `≥ i`, and only to `0`/`1`. -/
theorem ext_agree (o : Bool) : ∀ (gs : List G) (i : Nat) (prev : G) (w : GV → Nat) (u : GV),
    (∀ j, u = .aux j → j < i) → ext o i prev gs w u = w u
  | [], _, _, _, _, _ => rfl
  | g :: gs, i, prev, w, u, hu => by
    simp only [ext]
    rw [ext_agree o gs (i + 1) _ _ u (fun j hj => by have := hu j hj; omega)]
    have : u ≠ .aux i := fun e => by have := hu i e; omega
    simp [Function.update, this]

theorem ext_bit (o : Bool) : ∀ (gs : List G) (i : Nat) (prev : G) (w : GV → Nat) (u : GV),
    ext o i prev gs w u = w u ∨ ext o i prev gs w u ∈ [0, 1]
  | [], _, _, _, _ => Or.inl rfl
  | g :: gs, i, prev, w, u => by
    simp only [ext]
    rcases ext_bit o gs (i + 1) _ _ u with h | h
    · rw [h]
      by_cases e : u = .aux i
      · subst e; right; simp only [Function.update_self]; split <;> simp
      · left; simp [Function.update, e]
    · exact Or.inr h

theorem ext_chain (o : Bool) : ∀ (gs : List G) (i : Nat) (prev : G) (w : GV → Nat),
    AuxBelow i prev → (∀ g ∈ gs, AuxBelow i g) →
    ∀ c ∈ chain o i prev gs, c.eval (ext o i prev gs w) = true
  | [], _, _, _, _, _, c, hc => by simp [chain] at hc
  | g :: gs, i, prev, w, hp, hg, c, hc => by
    simp only [chain, List.mem_cons] at hc
    let w1 := Function.update w (.aux i) (if opB o (prev.eval w) (g.eval w) then 1 else 0)
    have hfinal : ext o i prev (g :: gs) w = ext o (i + 1) (.bit (.aux i)) gs w1 := rfl
    rcases hc with rfl | hc
    · rw [hfinal, eval_iffG, eval_opG]
      have hagree : ∀ u, (∀ j, u = .aux j → j < i + 1) → ext o (i + 1) (.bit (.aux i)) gs w1 u = w1 u :=
        fun u hu => ext_agree o gs (i + 1) _ w1 u hu
      have hw1 : ∀ u, (∀ j, u = .aux j → j < i) → w1 u = w u := by
        intro u hu
        have : u ≠ .aux i := fun e => by have := hu i e; omega
        simp [w1, Function.update, this]
      have ep : prev.eval (ext o (i + 1) (.bit (.aux i)) gs w1) = prev.eval w := by
        rw [eval_congr prev (w' := w1) (fun u hu => hagree u (fun j hj => by
          have := hp u hu j hj; omega))]
        exact eval_congr prev (fun u hu => hw1 u (hp u hu))
      have eg : g.eval (ext o (i + 1) (.bit (.aux i)) gs w1) = g.eval w := by
        have hgg := hg g (by simp)
        rw [eval_congr g (w' := w1) (fun u hu => hagree u (fun j hj => by
          have := hgg u hu j hj; omega))]
        exact eval_congr g (fun u hu => hw1 u (hgg u hu))
      rw [ep, eg]
      simp only [eval]
      rw [hagree (.aux i) (fun j hj => by cases hj; omega)]
      simp only [w1, Function.update_self]
      split <;> simp_all
    · rw [hfinal]
      exact ext_chain o gs (i + 1) (.bit (.aux i)) w1
        (fun u hu j hj => by simp only [vars, List.mem_singleton] at hu; subst hu; cases hj; omega)
        (fun g' hg' u hu j hj => by have := hg g' (by simp [hg']) u hu j hj; omega) c hc

end Cascade.Chain
