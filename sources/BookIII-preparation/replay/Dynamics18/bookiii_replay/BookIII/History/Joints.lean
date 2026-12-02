import BookIII.History.Cuts

/-!
# BookIII.History.Joints — is a decomposition at a named joint unique?  (gap G 14d of the first draft)

The first draft conjectured, with "least premise: none": if `h = h₁ · h₂ = h₁' · h₂'` at the same joint, the
parts are equal.

* **Refuted when the joint is named by time and present** (`joint_by_present_not_unique`): the
  fire-then-release furnace history decomposes exactly at clock `4` through the present `s0` in two ways — the
  first part carrying none of the four occurrences, or all four.  The present `s0` stands at two places of the
  column (`Cascade.History.Furnace.repeated_present_two_places`).
* **True when the joint is named by its position in the piece list** (`append_cancel_of_pieces`): two exact
  decompositions whose first parts have the same number of pieces are equal, part by part.  The count of
  occurrences alone is not enough either: a zero-length segment is a piece
  (`occurrence_count_not_enough`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v z

section Joints
variable {T : Type u} {V : Type v} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- The number of pieces (segments and typed steps) of a history. -/
def pieces : {a c : T} → {x y : V} → Hist D Ev a c x y → Nat
  | _, _, _, _, Hist.done _ _ _ => 0
  | _, _, _, _, Hist.seg _ _ _ _ rest => pieces rest + 1
  | _, _, _, _, Hist.evt _ _ rest => pieces rest + 1

/-- **A decomposition at a joint named by its position is unique.**  If two exact decompositions of one history
at the same time and present have first parts with the same number of pieces, they are the same
decomposition. -/
theorem append_cancel_of_pieces {a t c : T} {x w y : V} (h₁ : Hist D Ev a t x w) :
    ∀ (h₁' : Hist D Ev a t x w) (h₂ h₂' : Hist D Ev t c w y), pieces h₁ = pieces h₁' →
      h₁.append h₂ = h₁'.append h₂' → h₁ = h₁' ∧ h₂ = h₂' := by
  induction h₁ with
  | done a x hx =>
    intro h₁' h₂ h₂' hp e
    cases h₁' with
    | done => exact ⟨rfl, e⟩
    | seg p' hab' hp' hx' rest' => exact absurd hp (Nat.succ_ne_zero _).symm
    | evt o' hE' rest' => exact absurd hp (Nat.succ_ne_zero _).symm
  | seg p hab hp hx rest ih =>
    intro h₁' h₂ h₂' hpc e
    cases h₁' with
    | done => exact absurd hpc (Nat.succ_ne_zero _)
    | seg p' hab' hp' hx' rest' =>
      simp only [Hist.append] at e
      injection e with _ hb _ _ _ hpp hrest
      subst hb
      subst hpp
      obtain ⟨e₁, e₂⟩ := ih rest' h₂ h₂' (Nat.succ.inj hpc) (eq_of_heq hrest)
      subst e₁
      exact ⟨rfl, e₂⟩
    | evt o' hE' rest' =>
      simp only [Hist.append] at e
      cases e
  | evt o hE rest ih =>
    intro h₁' h₂ h₂' hpc e
    cases h₁' with
    | done => exact absurd hpc (Nat.succ_ne_zero _)
    | seg p' hab' hp' hx' rest' =>
      simp only [Hist.append] at e
      cases e
    | evt o' hE' rest' =>
      simp only [Hist.append] at e
      injection e with _ _ _ hz _ ho hrest
      subst hz
      subst ho
      obtain ⟨e₁, e₂⟩ := ih rest' h₂ h₂' (Nat.succ.inj hpc) (eq_of_heq hrest)
      subst e₁
      exact ⟨rfl, e₂⟩

end Joints

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

/-- **A joint named by time and present does not name a decomposition.**  The fire-then-release history
decomposes exactly at `(4, s0)` with a first part carrying no occurrence, and also with a first part carrying
all four. -/
theorem joint_by_present_not_unique :
    ∃ (h₁ h₁' : Hist fur Ev 0 4 s0 s0) (h₂ h₂' : Hist fur Ev 4 15 s0 s0),
      h₁.append h₂ = fireThenRelHist ∧ h₁'.append h₂' = fireThenRelHist ∧
        h₁.stepList.length = 0 ∧ h₁'.stepList.length = 4 := by
  obtain ⟨h₁, h₂, e, l₁, -⟩ := BookIII.History.exists_cut_before (D := fur) (Ev := Ev)
    (fun o x z h => h.1) fireThenRelHist 0 (s := ⟨4, Op.attempt, s0, s1⟩) rfl
  obtain ⟨h₁', h₂', e', l₁', -⟩ := BookIII.History.exists_cut_after (D := fur) (Ev := Ev)
    (fun o x z h => (ev_formed h).2) fireThenRelHist 3 (s := ⟨4, Op.callOn, sQ, s0⟩) rfl
  refine ⟨h₁, h₁', h₂, h₂', e, e', ?_, ?_⟩
  · rw [l₁]; rfl
  · rw [l₁']; rfl

/-- **The number of occurrences in the first part does not name a joint either.**  Holding `s0` over `[0, 4]`
and then over the zero-length `[4, 4]` differs, as data, from holding it over `[0, 4]`; both carry no
occurrence and end at `(4, s0)`. -/
theorem occurrence_count_not_enough :
    ∃ h₁ h₁' : Hist fur Ev 0 4 s0 s0, h₁ ≠ h₁' ∧ h₁.stepList = [] ∧ h₁'.stepList = [] ∧
      pieces h₁ = 1 ∧ pieces h₁' = 2 := by
  refine ⟨hold s0_formed (by norm_num) (Hist.done 4 s0 s0_formed),
    hold s0_formed (by norm_num) (hold s0_formed (le_refl 4) (Hist.done 4 s0 s0_formed)), fun e => ?_,
    rfl, rfl, rfl, rfl⟩
  have := congrArg pieces e
  exact absurd this (by decide)

end Furnace

end Cascade.History
