import Form.Pres

/-!
# The edge conditions of the top transfer are sufficient, not necessary

`UnlicW`: an unlicensed connection (from a leaf owned directly by an open whole 1 across its own
closed boundary, where only its part 2 is authorized) whose every route nevertheless transfers to
the top: the map sending the whole's leaf to the part's top leaf is a homomorphism over `den`.

`NonHolderW`: a connection on a leaf owned by a closed whole (not a holder) that still transfers.
-/

namespace Research.CT03Critic
open Form

namespace UnlicW
def P : Pres := ⟨[1, 2, 3], [(2, 1)], [1], [1], [], [], [(2, 3)], []⟩
def own : Nat → Option Nat
  | 10 => some 1
  | 2 => some 2
  | 3 => some 3
  | _ => none
def G : Comp := ⟨[10, 2, 3], own, [(10, 3)]⟩

theorem completes_but_lic :
    (∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) ∧
    (∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
      P.isHolder o = true ∧ (P.isPoint o = true → a = o)) ∧
    (∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a) ∧
    (∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2) := by
  refine ⟨by decide, ?_, ?_, by simp [P]⟩
  · intro a ha o ho
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [G, own, Option.some.injEq] at ho <;> subst ho <;>
      decide
  · intro x hx _
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨10, by simp [G], 1, rfl, by decide⟩
    · exact ⟨2, by simp [G], 2, rfl, by decide⟩
    · exact ⟨3, by simp [G], 3, rfl, by decide⟩

theorem not_lic : ¬ ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide

/-- Every route of `G` is a route of the top, for every question. -/
theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  let f : Nat → Nat := fun a => if a = 10 then 2 else a
  have hL : ∀ e ∈ G.E, e.1 ∈ [10, 3] ∧ e.2 ∈ [10, 3] := by decide
  have hden : ∀ a ∈ [10, 3], ∀ x, P.den G x a → P.den P.top x (f a) := by
    intro a ha x hd
    obtain ⟨o, ho, hx⟩ := hd
    rw [P.den_top]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp only [G, own, Option.some.injEq] at ho; subst ho
      have hu : P.ups 1 = [1] := by decide
      rw [hu, List.mem_singleton] at hx; subst hx; decide
    · simp only [G, own, Option.some.injEq] at ho; subst ho
      have hu : P.ups 3 = [3] := by decide
      rw [hu, List.mem_singleton] at hx; subst hx; decide
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map f (fun e he => ?_) ?_ ?_ h
  · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    decide
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, hden a ha x hd⟩
  · rintro c ⟨⟨y, hy, hd⟩, hc⟩; exact ⟨y, hy, hden c hc y hd⟩
end UnlicW

namespace NonHolderW
/-- Closed whole 1 with point parts 2, 3; nothing closed or excluded. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [], [], [], []⟩
def G : Comp := ⟨[1], some, [(1, 1)]⟩

theorem not_holder : P.isHolder 1 = false := by decide
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide

theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  let f : Nat → Nat := fun _ => 2
  have hL : ∀ e ∈ G.E, e.1 ∈ [1] ∧ e.2 ∈ [1] := by decide
  have hden : ∀ a ∈ [1], ∀ x, P.den G x a → P.den P.top x (f a) := by
    intro a ha x hd
    obtain ⟨o, ho, hx⟩ := hd
    rw [P.den_top]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    simp only [G, Option.some.injEq] at ho; subst ho
    have hu : P.ups 1 = [1] := by decide
    rw [hu, List.mem_singleton] at hx; subst hx; decide
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map f (fun e he => ?_) ?_ ?_ h
  · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    decide
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, hden a ha x hd⟩
  · rintro c ⟨⟨y, hy, hd⟩, hc⟩; exact ⟨y, hy, hden c hc y hd⟩
end NonHolderW

end Research.CT03Critic
