import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Transport when keys are compared only at cuts

Cuts lie wherever a run visits the set `P`, so they need not come at fixed places, and between cuts nothing is asked of
the key.  Every segment between cuts can then be restarted at a cut present with the same key exactly when a relation
between a present and a set of presents, checked one step at a time, holds from equal keys on (`transport_at_cuts_iff`;
in `T y A` the run to be matched is at `y`, and `A` holds the presents that matching runs can have reached by the same
word).  If every present is a cut this is key simulation (`transport_iff_keySim`).  A segment restarted at an equal key
keeps its word and its ending key and not its presents (`transport_other_presents`).

When two segments that each fit under hidden witnesses fit together, and which components of the witness they must share
for this, is in `JoiningAtCut.lean` and `WitnessesAtCut.lean` (`middleExchange_forall_iff`, `leftSat_restrict_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Runs
open Dynamics.Bisimulation (LTS)

variable {X L K : Type}

theorem transport_at_cuts_iff (S : LTS X L) (κ : X → K) (P : Set X) :
    (∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ w, ∀ z ∈ P, Run S x w z → ∃ z' ∈ P, Run S x' w z' ∧ κ z = κ z') ↔
      ∃ T : X → Set X → Prop, (∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → T x {x'}) ∧
        (∀ y A a y', T y A → S.step a y y' → T y' (post S A [a])) ∧
        ∀ z A, T z A → z ∈ P → ∃ z' ∈ A, z' ∈ P ∧ κ z = κ z' := by
  constructor
  · intro h
    refine ⟨fun y A => ∃ x ∈ P, ∃ x' ∈ P, κ x = κ x' ∧ ∃ w, Run S x w y ∧ A = post S {x'} w, ?_, ?_, ?_⟩
    · exact fun x hx x' hx' hk => ⟨x, hx, x', hx', hk, [], .nil x, (post_nil S _).symm⟩
    · rintro y _ a y' ⟨x, hx, x', hx', hk, w, hw, rfl⟩ hs
      exact ⟨x, hx, x', hx', hk, w ++ [a], hw.append (.single hs), (post_append S _ w [a]).symm⟩
    · rintro z _ ⟨x, hx, x', hx', hk, w, hw, rfl⟩ hz
      obtain ⟨z', hz', hr, e⟩ := h x hx x' hx' hk w z hz hw
      exact ⟨z', ⟨x', rfl, hr⟩, hz', e⟩
  · rintro ⟨T, h₀, h₁, h₂⟩ x hx x' hx' hk w z hz hr
    have key {y w z} (hr : Run S y w z) : ∀ A, T y A → T z (post S A w) := by
      induction hr with
      | nil => intro A hA; rwa [post_nil]
      | @cons _ _ _ a w hs _ ih =>
        intro A hA
        rw [← List.singleton_append, post_append]
        exact ih _ (h₁ _ _ _ _ hA hs)
    obtain ⟨z', ⟨_, rfl, hr'⟩, hz', e⟩ := h₂ _ _ (key hr _ (h₀ x hx x' hx' hk)) hz
    exact ⟨z', hz', hr', e⟩

theorem transport_other_presents :
    let S : LTS Bool Unit := ⟨fun _ x y => y = x⟩
    KeySim S (fun _ => ()) ∧ Run S true [()] true ∧ ∀ w z, Run S false w z → z = false := by
  refine ⟨fun x x' _ y _ _ => ⟨x', rfl, rfl⟩, .single rfl, fun w => ?_⟩
  induction w with
  | nil => exact fun z h => (Run.nil_iff.1 h).symm
  | cons _ _ ih => intro z h; obtain ⟨_, rfl, h⟩ := Run.cons_iff.1 h; exact ih z h

end Cascade.Histories.Equivalence
