import CascadeMemory.Inquiry.DisturbingTests.DisturbingSteps

/-!
# When dated readings tell that an attribute changed

* On any set of histories in which each case can be followed by itself and by the cases of equal reading, the readings
  before and after tell whether an attribute changed exactly when one reading tells the attribute (`change_told_on_iff`).
  A law that forbids some of these histories can let readings tell the change and not the attribute
  (`change_told_under_law`).
* For two valves in series or in parallel, forcing one open and the other shut tells a change of the arrangement, passive
  reading does not, and no experiment tells a change of the positions (`valves_change_told`).
* A demand can tell an attribute by destroying it.  For the test of `DisturbingSteps.Damage` no set of demands both tells
  the attribute and leaves it as it was (`damage_not_told_and_conserved`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.ChangeTold

open Observation (Resolves)
open Inquiry.DisturbingTests (vObs)
open Inquiry.DisturbingTests.DisturbingSteps.Damage (DTest dr dT)

theorem change_told_on_iff {M O A : Type} {Γ : Set M} {obs : M → O} {q : M → A} {H : Set (M × M)}
    (hH : H ⊆ Γ ×ˢ Γ) (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m' → (m, m') ∈ H) :
    Resolves H (fun h => (obs h.1, obs h.2)) (fun h => q h.1 = q h.2) ↔ Resolves Γ obs q := by
  constructor
  · intro hr m hm m' hm' e
    exact (hr (m, m) (h m hm m hm rfl) (m, m') (h m hm m' hm' e) (Prod.ext rfl e)).mp rfl
  · rintro hr ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    simp only [Prod.mk.injEq] at e
    simp only [hr a (hH hab).1 c (hH hcd).1 e.1, hr b (hH hab).2 d (hH hcd).2 e.2]

theorem change_told_under_law :
    let obs : Fin 3 → Bool := ![false, false, true]
    let q : Fin 3 → Bool := ![false, true, true]
    let H : Set (Fin 3 × Fin 3) := {h | h.1 = h.2 ∨ h = (0, 2)}
    Resolves H (fun h => (obs h.1, obs h.2)) (fun h => q h.1 = q h.2) ∧ ¬ Resolves Set.univ obs q := by
  refine ⟨?_, fun h => absurd (h 0 trivial 1 trivial rfl) (by decide)⟩
  rintro ⟨a, b⟩ (h | h) ⟨c, d⟩ (h' | h') e <;> simp_all

theorem valves_change_told :
    let told (O : Type) (obs : Bool × (Bool × Bool) → O) (A : Type) (q : Bool × (Bool × Bool) → A) :=
      Resolves Set.univ (fun h : _ × _ => (obs h.1, obs h.2)) (fun h => q h.1 = q h.2)
    told _ (vObs (.force true false)) _ Prod.fst ∧ ¬ told _ (vObs .passive) _ Prod.fst ∧
      ¬ told _ (Agreement.view vObs) _ Prod.snd := by
  have iff {O A : Type} (obs : Bool × (Bool × Bool) → O) (q : Bool × (Bool × Bool) → A) :=
    change_told_on_iff (Γ := Set.univ) (H := Set.univ) (obs := obs) (q := q) (fun _ _ => ⟨trivial, trivial⟩)
      fun _ _ _ _ _ => trivial
  exact ⟨(iff _ _).2 Inquiry.DisturbingTests.valves_force_identifies_org,
    fun h => Inquiry.DisturbingTests.valves_passive_blind.1 ((iff _ _).1 h),
    fun h => Inquiry.DisturbingTests.valves_joint_not_state ((iff _ _).1 h)⟩

theorem damage_not_told_and_conserved (N : Set DTest) :
    ¬ (Resolves Set.univ (fun θ (e : N) => dr e θ) id ∧ ∀ e ∈ N, ∀ x, dT e x = x) := by
  rintro ⟨h, h'⟩
  by_cases hs : DTest.strong ∈ N
  · exact absurd (h' _ hs true) (by decide)
  · refine absurd (h true trivial false trivial (funext ?_)) (by decide)
    rintro ⟨_ | _, he⟩
    · rfl
    · exact absurd he hs

end Cascade.State.Present.ChangeTold
