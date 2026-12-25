import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# What can change the status of a line of inquiry

A line of inquiry ends resolved, handed on or bounded, or it just stops (`Ending`).  Of these, being resolved and being
bounded depend on the live cases: a response is acceptable in all of them, or some of them form an obstruction to the
tests held.  Narrowing the live cases can only resolve or unblock, and widening them can only do the reverse
(`status_of_subset`).  A map that moves each live case can do any of the four (`change_alters_status`).

A survey that covers a date until some event happens still covers later dates while no event intervenes
(`Continuing.of_elapsed`).  A survey that covers only its own date does not, and an event after the survey ends the
continuing coverage too (`continuing_ne_dated`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry

open _root_.Inquiry.Resolution Issues.MentionSome Settling.Obstructions.AccessWitness

variable {X Y ι O : Type}

/-- The end of a line of inquiry whose question has answers in `A`; `N` holds notes.  Only `resolved` says something
about the subject.  A `bounded` inquiry records what blocks it, why, which expectations run into the block and what
would resolve them; a `stopped` one records none of that, and its question is open. -/
inductive Ending (A N : Type*)
  | resolved (answer : A)
  | handedOn (successor : N)
  | bounded (block reason : N) (expectations wouldResolve : List N)
  | stopped

/-- The live cases contain an obstruction to the tests in `A`. -/
def Blocked (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : Prop :=
  ∃ Δ ⊆ Γ, IsAObstruction R t A Δ

theorem status_of_subset {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ Γ' : Set X} (h : Γ ⊆ Γ') :
    (Γ' ∈ mentionSome R → Γ ∈ mentionSome R) ∧ (Blocked R t A Γ → Blocked R t A Γ') :=
  ⟨mentionSome_down R _ _ h, fun ⟨Δ, hΔ, ho⟩ => ⟨Δ, hΔ.trans h, ho⟩⟩

theorem change_alters_status :
    let R := fun (x : Fin 3) (y : Bool) => y = decide (x = 2)
    let t := fun (_ : Empty) (_ : Fin 3) => ()
    ∃ (Γ Γ' : Set (Fin 3)) (f g : Fin 3 → Fin 3), f '' Γ = Γ' ∧ g '' Γ' = Γ ∧
      Γ ∈ mentionSome R ∧ ¬ Blocked R t ∅ Γ ∧ Γ' ∉ mentionSome R ∧ Blocked R t ∅ Γ' := by
  intro R t
  have h : ({0, 1} : Set (Fin 3)) ∈ mentionSome R := ⟨false, by rintro _ (rfl | rfl) <;> decide⟩
  have h' : ({0, 2} : Set (Fin 3)) ∉ mentionSome R := by
    rintro ⟨y, hy⟩
    have := (hy 0 (by simp)).symm.trans (hy 2 (by simp))
    exact absurd this (by decide)
  exact ⟨{0, 1}, {0, 2}, ![0, 2, 2], ![0, 1, 1], by simp, by simp, h,
    fun ⟨Δ, hΔ, ho⟩ => ho.2.2 (mentionSome_down R _ _ hΔ h), h',
    {0, 2}, subset_rfl, ⟨0, by simp⟩, fun _ hi => hi.elim, h'⟩

/-- A survey at one of the dates `C` still covers date `v` if no consequential event, at a date in `E`, came after it
and by `v`. -/
def Continuing (C E : Set ℕ) (v : ℕ) : Prop := ∃ s ∈ C, s ≤ v ∧ ∀ e ∈ E, e ≤ v → e ≤ s

theorem Continuing.of_elapsed {C E : Set ℕ} {v w : ℕ} (h : Continuing C E v) (hvw : v ≤ w)
    (hE : ∀ e ∈ E, e ≤ w → e ≤ v) : Continuing C E w :=
  let ⟨s, hs, hsv, hev⟩ := h
  ⟨s, hs, hsv.trans hvw, fun e he hew => hev e he (hE e he hew)⟩

theorem continuing_ne_dated :
    let C : Set ℕ := {12}
    (Continuing C ∅ 12 ∧ 12 ∈ C) ∧ Continuing C ∅ 13 ∧ 13 ∉ C ∧ ¬ Continuing C {13} 13 :=
  ⟨⟨⟨12, rfl, le_rfl, fun _ h => h.elim⟩, rfl⟩, ⟨12, rfl, by decide, fun _ h => h.elim⟩, by simp,
    fun ⟨_, hs, _, he⟩ => absurd (hs ▸ he 13 rfl le_rfl) (by decide)⟩

end Cascade.Inquiry
