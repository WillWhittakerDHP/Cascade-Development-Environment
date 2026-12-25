import CascadeMemory.ChoiceSystem.Predecessor.FiniteReach
import CascadeMemory.ChoiceSystem.Simulation.FreshState
import CascadeMemory.ChoiceSystem.Simulation.RestrictionsAndRanks

/-!
# Transports of viability

* A permutation of the states that preserves admission and the predecessor is a simulation in both
  directions.
* A map to another system that is a simulation in both directions determines the kernel.
* For one start less than a simulation is needed: one choice at each state related to a set containing
  that start, with responses again related to the set, and no more (`mem_V_confine_image_iff`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor Restrictions

variable {S C : Type} (M : ChoiceSys S C)

theorem symmetry_isSimFull (g : S ≃ S) (ha : g '' M.adm = M.adm)
    (hP : ∀ D, P M (g '' D) = g '' P M D) :
    (IsSimFull M (fun x y => y = g x) ∧ AdmPres M fun x y => y = g x) ∧
      IsSimFull M (fun x y => y = g.symm x) ∧ AdmPres M fun x y => y = g.symm x := by
  have key : ∀ g : S ≃ S, g '' M.adm = M.adm → (∀ D, P M (g '' D) = g '' P M D) →
      IsSimFull M (fun x y => y = g x) ∧ AdmPres M fun x y => y = g x := by
    refine fun g ha hP => ⟨?_, ?_⟩
    · rintro x _ rfl hx c hc
      obtain ⟨-, c', hc', hr⟩ := (hP (M.resp x c)).ge ⟨x, ⟨hx, c, hc, subset_rfl⟩, rfl⟩
      exact ⟨c', hc', fun y hy => let ⟨x', hx', e⟩ := hr hy; ⟨x', hx', e.symm⟩⟩
    · rintro x _ rfl hx
      exact ha.le ⟨x, hx, rfl⟩
  refine ⟨key g ha hP, key g.symm ?_ fun D => ?_⟩
  · conv_lhs => rw [← ha, g.symm_image_image]
  · conv_rhs => rw [← g.image_symm_image D, hP, g.symm_image_image]

theorem V_eq_preimage {T D : Type} (N : ChoiceSys T D) (d : S → T)
    (hadm : ∀ s, s ∈ M.adm ↔ d s ∈ N.adm)
    (forth : ∀ s ∈ M.adm, ∀ c, M.en s c → ∃ c', N.en (d s) c' ∧ N.resp (d s) c' ⊆ d '' M.resp s c)
    (back : ∀ s ∈ M.adm, ∀ c', N.en (d s) c' → ∃ c, M.en s c ∧ d '' M.resp s c ⊆ N.resp (d s) c') :
    V M = d ⁻¹' V N :=
  V_eq_preimage_of_comm d (P_preimage d hadm forth back)

theorem V_confine_sub (R : Set S) : V (confine M R) ⊆ V M :=
  (P M).le_gfp fun _ hs => let ⟨ha, c, hc, h⟩ := (P (confine M R)).map_gfp.ge hs; ⟨ha.1, c, hc, h⟩

theorem mem_V_confine_image_iff (R : S → S → Prop) {I : Set S} {x y : S} (hx : x ∈ I) (hxy : R x y) :
    y ∈ V (confine M {b | ∃ a ∈ I, R a b}) ↔ ∃ W ≤ R, W x y ∧ ∀ a ∈ I, ∀ b, W a b →
      b ∈ M.adm ∧ ∃ c, M.en b c ∧ ∀ b' ∈ M.resp b c, ∃ a' ∈ I, W a' b' := by
  constructor
  · refine fun hy => ⟨fun a b => R a b ∧ b ∈ V (confine M {b | ∃ a ∈ I, R a b}), fun _ _ h => h.1,
      ⟨hxy, hy⟩, fun a _ b hb => ?_⟩
    obtain ⟨h, c, hc, hr⟩ := (P (confine M _)).map_gfp.ge hb.2
    exact ⟨h.1, c, hc, fun b' hb' =>
      let ⟨a', ha', hR⟩ := (V_sub_adm _ (hr hb')).2; ⟨a', ha', hR, hr hb'⟩⟩
  · rintro ⟨W, hWR, hW, h⟩
    refine (P (confine M _)).le_gfp (a := {b | ∃ a ∈ I, W a b}) ?_ ⟨x, hx, hW⟩
    rintro b ⟨a, ha, hab⟩
    obtain ⟨hb, c, hc, hr⟩ := h a ha b hab
    exact ⟨⟨hb, a, ha, hWR _ _ hab⟩, c, hc, hr⟩

end Cascade.ChoiceSystem.Simulation
