import Form.Pres

/-!
# The edge conditions of the top transfer are sufficient, not necessary

In `Examples.UnlicensedConnection` a connection leaves a leaf owned directly by an open whole 1, across the closed
boundary of 1, where only its part 2 is authorized to cross.  The connection is unlicensed, and all other fields of a
completion hold (`completes_but_lic`).  Yet every route transfers to the top, along the map that sends the whole's leaf
to the top's leaf of the part.

`EdgeHomomorphism.Examples.HomomorphismNotToTop` is a transfer in which an endpoint's owner is not a holder.
-/

namespace Cascade.Form.Pres.TopTransfer.NonNecessity.Examples.UnlicensedConnection
open _root_.Form
def P : Pres := ⟨[1, 2, 3], [(2, 1)], [1], [1], [], [], [(2, 3)], []⟩
def own : Nat → Option Nat
  | 10 => some 1
  | 2 => some 2
  | 3 => some 3
  | _ => none
def G : Comp := ⟨[10, 2, 3], own, [(10, 3)]⟩

theorem completes_but_lic :
    (∀ e ∈ UnlicensedConnection.G.E, e.1 ∈ UnlicensedConnection.G.leaves ∧ e.2 ∈ UnlicensedConnection.G.leaves) ∧
    (∀ a ∈ UnlicensedConnection.G.leaves, ∀ o, UnlicensedConnection.G.owner a = some o →
      P.isHolder o = true ∧ (P.isPoint o = true → a = o)) ∧
    (∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ UnlicensedConnection.G.leaves, P.den UnlicensedConnection.G x a) ∧
    (∀ e ∈ P.known, ∃ f ∈ UnlicensedConnection.G.E,
      P.den UnlicensedConnection.G e.1 f.1 ∧ P.den UnlicensedConnection.G e.2 f.2) := by
  refine ⟨by decide, ?_, ?_, by simp [P]⟩
  · intro a ha o ho
    simp only [UnlicensedConnection.G, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [UnlicensedConnection.G, own, Option.some.injEq] at ho <;> subst ho <;>
      decide
  · intro x hx _
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨10, by simp [UnlicensedConnection.G], 1, rfl, by decide⟩
    · exact ⟨2, by simp [UnlicensedConnection.G], 2, rfl, by decide⟩
    · exact ⟨3, by simp [UnlicensedConnection.G], 3, rfl, by decide⟩

theorem not_lic : ¬ ∀ e ∈ UnlicensedConnection.G.E,
    P.lic (UnlicensedConnection.G.owner e.1) (UnlicensedConnection.G.owner e.2) = true := by decide

theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans UnlicensedConnection.G S T ℓ) : P.Ans P.top S T ℓ := by
  let f : Nat → Nat := fun a => if a = 10 then 2 else a
  have hL : ∀ e ∈ UnlicensedConnection.G.E, e.1 ∈ [10, 3] ∧ e.2 ∈ [10, 3] := by decide
  have hden : ∀ a ∈ [10, 3], ∀ x, P.den UnlicensedConnection.G x a → P.den P.top x (f a) := by
    intro a ha x hd
    obtain ⟨o, ho, hx⟩ := hd
    rw [P.den_top]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp only [UnlicensedConnection.G, own, Option.some.injEq] at ho; subst ho
      have hu : P.ups 1 = [1] := by decide
      rw [hu, List.mem_singleton] at hx; subst hx; decide
    · simp only [UnlicensedConnection.G, own, Option.some.injEq] at ho; subst ho
      have hu : P.ups 3 = [3] := by decide
      rw [hu, List.mem_singleton] at hx; subst hx; decide
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map f (fun e he => ?_) ?_ ?_ h
  · simp only [UnlicensedConnection.G, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    decide
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, hden a ha x hd⟩
  · rintro c ⟨⟨y, hy, hd⟩, hc⟩; exact ⟨y, hy, hden c hc y hd⟩
end Cascade.Form.Pres.TopTransfer.NonNecessity.Examples.UnlicensedConnection
