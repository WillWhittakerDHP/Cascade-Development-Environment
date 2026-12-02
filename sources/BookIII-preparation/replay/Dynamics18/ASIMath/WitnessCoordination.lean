import ASIMath.MemberAssembly
import ASIMath.Formed

/-!
# ASIMath.WitnessCoordination — non-unique completion: pointwise-valid selections need not form a segment (a minimal generic instance)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 construction; MathDev-06 changed only comments (title, reading note, scope), reported unreviewed by the
MathDev-05 review.  Verification and review scope: the MathDev-05 account (this file was added
after the frozen-candidate review, in response to its finding M1, and is not covered by that review).
A deliberately abstract, non-physical instance (no direct Mathlib import; its imports reach the read-only `Cascade` 3.0.0 reference, which imports Mathlib).

## Why this file exists

(Reading note: the title and the phrase "coordination" name only what is listed below; the demonstrated content is
non-uniqueness and failure of pointwise selections to be regular, not that witnesses must be chosen together.)

In both interpreted wholes (`ASIInterp.ThermalR`, `ASIInterp.BearingR`) completion is unique
(`CompletionUnique`): at every instant the shared assignment is *determined* by bearer and reference, so
no choice of witnesses is ever made, and `ASIInterp.ThermalR.pointwise_not_segment` shows only that a
discontinuous reference trace defeats a rate law.  This file isolates the other half of
the question of which selections form a history: when completions are **not** unique, the witnesses
at different instants are not fixed by bearer and reference, and a regularity law decides which pointwise
selections form a history.  What is shown is limited: non-uniqueness of the segment (`W0_two_segments`), and that
pointwise-valid selections need not be regular (`W0_alternating_not_segment`, which is close to the definition of
`ConstOn`).  **Not shown:** an instance where completion is non-unique *and* a reference trace admits a segment that
forces an early choice (a pointwise-greedy choice fails, a coordinated one succeeds); that overlap instance is not
built.  Time is `Nat` (discrete intervals).

The instance `W0`: two members share a natural-number assignment `σ`; the reference `x : Bool` is a
regime.  Member `false` admits `σ ≤ 2` in regime `false` and `3 ≤ σ` in regime `true`; member `true` admits
`1 ≤ σ`.  The regularity law is `ConstOn σ` (the shared assignment persists over a segment); no events.

* `W0_not_completionUnique`: in regime `false` both `σ = 1` and `σ = 2` complete (non-unique).
* `W0_two_segments`: the constant histories `σ ≡ 1` and `σ ≡ 2` are both admissible segments with the same
  bearer and reference trace; so `seg_ref_ext` (segments are determined by bearer and reference) FAILS
  without unique completion.
* `W0_alternating_not_segment`: the history `σ = 1, 2, 1, …` is a formed present with the right bearer
  and reference at every instant of `[0,2]` — every instant's witness is a completion — yet it is NOT a
  segment (pointwise-valid selections need not be regular).
* `W0_jump_not_segment`: for a reference trace that changes regime inside `[0,2]` there is a completion at
  every instant, but no segment, whatever the choices (`σ ≤ 2` before, `3 ≤ σ` after, `σ` constant).  This is
  regime change versus the regularity law — the same phenomenon as `pointwise_not_segment` — not a coordination
  of choices, and it would hold with unique completion.

Scope.  An abstract instance: under non-unique completion and a non-trivial regularity law, the segment is not
determined by bearer and reference, and pointwise-valid selections need not be regular.  It does NOT show that an
admissible reference trace forces an early choice (no greedy-versus-coordinated overlap instance), nor that
independently feasible members fail only through temporal joint compatibility.  It makes no physical claim, and it
does not show that either interpreted whole has genuine witness choice (neither has; completion is unique in both).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath
open ASIMath.Move

/-- The abstract instance: members `false`, `true`; one organization; reference `x : Bool`; shared
assignment `σ : ℕ`; no installed data and no responses. -/
abbrev W0 : OWhole where
  B := Bool
  O := Unit
  mem := fun _ _ => True
  X := Bool
  St := fun _ => Unit
  S := Nat
  V := fun _ => Unit
  law := fun b _ x σ _ =>
    match b with
    | false => if x = true then 3 ≤ σ else σ ≤ 2
    | true => 1 ≤ σ
  bal := fun _ _ _ _ => True

/-- The present with reference `x` and shared assignment `σ`. -/
def P0 (x : Bool) (σ : Nat) : OPres W0 := ⟨(), x, fun _ _ => (), σ, fun _ _ => ()⟩

theorem P0_valid_iff (x : Bool) (σ : Nat) :
    (P0 x σ).Valid ↔ (if x = true then 3 ≤ σ else σ ≤ 2) ∧ 1 ≤ σ := by
  constructor
  · intro h
    exact ⟨h.1 false trivial, h.1 true trivial⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun b _ => ?_, trivial⟩
    cases b
    · exact h1
    · exact h2

/-- The dynamics: segments keep the bearer (automatic here) and the shared assignment constant; no events. -/
def D0 : Dyn Nat (OPres W0) :=
  orgDyn (fun _ _ _ => False) (ConstOn (fun p : OPres W0 => p.σ))
    (fun a p _ => constOn_unit (fun p : OPres W0 => p.σ) a p)

theorem W0_not_completionUnique : ¬ CompletionUnique W0 := by
  intro h
  have v1 : (P0 false 1).Valid := (P0_valid_iff _ _).2 ⟨by decide, by omega⟩
  have v2 : (P0 false 2).Valid := (P0_valid_iff _ _).2 ⟨by decide, by omega⟩
  have := h _ _ v1 v2 rfl rfl
  have h12 : (1 : Nat) = 2 := congrArg OPres.σ this
  omega

theorem W0_two_segments :
    D0.L.Adm 0 2 (fun _ => P0 false 1) ∧ D0.L.Adm 0 2 (fun _ => P0 false 2) ∧
      (P0 false 1).bearer = (P0 false 2).bearer ∧ (P0 false 1).x = (P0 false 2).x ∧
      P0 false 1 ≠ P0 false 2 := by
  have v1 : (P0 false 1).Valid := (P0_valid_iff _ _).2 ⟨by simp, by omega⟩
  have v2 : (P0 false 2).Valid := (P0_valid_iff _ _).2 ⟨by simp, by omega⟩
  refine ⟨⟨fun _ _ _ => v1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨fun _ _ _ => v2, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro h
  have h12 : (1 : Nat) = 2 := congrArg OPres.σ h
  omega

/-- The alternating history `σ = 1, 2, 1, …` (constant reference `false`). -/
def alt (t : Nat) : OPres W0 := P0 false (if t % 2 = 0 then 1 else 2)

theorem W0_alternating_not_segment :
    (∀ t : Nat, (alt t).Valid ∧ (alt t).bearer = (P0 false 1).bearer ∧ (alt t).x = false) ∧
      ¬ D0.L.Adm 0 2 alt := by
  refine ⟨fun t => ⟨?_, rfl, rfl⟩, ?_⟩
  · unfold alt
    refine (P0_valid_iff _ _).2 ⟨by simp; split <;> omega, by split <;> omega⟩
  · intro h
    have := h.2.2 1 (by omega) (by omega)
    simp [alt, P0] at this

/-- The reference trace that changes regime at time `1`. -/
def ξ0 (t : Nat) : Bool := decide (1 ≤ t)

theorem W0_jump_not_segment :
    (∀ t : Nat, ∃ q : OPres W0, q.Valid ∧ q.bearer = (P0 false 1).bearer ∧ q.x = ξ0 t) ∧
      ¬ ∃ p : Nat → OPres W0, D0.L.Adm 0 2 p ∧ ∀ t, 0 ≤ t → t ≤ 2 → (p t).x = ξ0 t := by
  refine ⟨fun t => ?_, ?_⟩
  · by_cases h : 1 ≤ t
    · exact ⟨P0 true 3, (P0_valid_iff _ _).2 ⟨by simp, by omega⟩, rfl, by show true = decide (1 ≤ t); simp [h]⟩
    · exact ⟨P0 false 1, (P0_valid_iff _ _).2 ⟨by simp, by omega⟩, rfl, by show false = decide (1 ≤ t); simp [h]⟩
  · rintro ⟨p, hp, hx⟩
    have h0 := (hp.1 0 (by omega) (by omega)).1 false trivial
    have h2 := (hp.1 2 (by omega) (by omega)).1 false trivial
    have x0 : (p 0).x = false := by rw [hx 0 (by omega) (by omega)]; rfl
    have x2 : (p 2).x = true := by rw [hx 2 (by omega) (by omega)]; rfl
    have hc : (p 2).σ = (p 0).σ := hp.2.2 2 (by omega) (by omega)
    simp only [W0] at h0 h2
    rw [x0] at h0
    rw [x2] at h2
    simp at h0 h2
    have a0 : ((p 0).σ : Nat) ≤ 2 := h0
    have a2 : 3 ≤ ((p 2).σ : Nat) := h2
    have a3 : ((p 2).σ : Nat) = ((p 0).σ : Nat) := hc
    rw [a3] at a2
    exact absurd (Nat.le_trans a2 a0) (by decide)

end ASIMath
