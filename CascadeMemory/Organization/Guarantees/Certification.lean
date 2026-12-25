import CascadeMemory.Organization.Guarantees.Diagnosis
import CascadeMemory.Organization.Guarantees.Drain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Certifying compliance

An observation certifies compliance when every admitted history consistent with it meets every duty, and it diagnoses
a compliant failure when, besides, every such history fails (`subset_compliantFailures_iff`). If it is uncertain what
the duties are, a breach is revealed when compliance is excluded under every admitted reading of them, which is to
enlarge the compliant set (`forall_reveals_iff`).

For the pump at `T = 4`: a family that leaves out the compliant history can reveal a breach that the full family does
not (`reveals_of_narrow`). An inlet reading of 11 that may be off by one neither certifies compliance with final volume
18 nor locates the breach at the outlet with final volume 22 (`inlet11_inexact`). With outlet rate 9 and an inlet rate
falling steadily from 14 to 4, the final volume is within `[6, 14]` and the volume halfway is not
(`endpoint_insufficient_of_varying`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

open Set
open Drain (compliantFailures)

variable {H ι O O' : Type*}

/-- Observation `o` (under `obs`, within `Γ`) certifies compliance: every history in `Γ` consistent with `o`
breaches no duty. -/
def Certifies (P : ι → Set H) (Γ : Set H) (obs : H → O) (o : O) : Prop :=
  ∀ h ∈ Γ, obs h = o → breaches P h = ∅

theorem Certifies.mono {P : ι → Set H} {Γ Γ' : Set H} {obs : H → O} {o : O} (h : Certifies P Γ' obs o)
    (hΓ : Γ ⊆ Γ') {obs' : H → O'} {g : O' → O} (hfac : obs = g ∘ obs') {o' : O'} (hg : g o' = o) :
    Certifies P Γ obs' o' :=
  fun x hx ho => h x (hΓ hx) (by rw [hfac, Function.comp_apply, ho, hg])

theorem subset_compliantFailures_iff {P : ι → Set H} {Γ W : Set H} {obs : H → O} {o : O} :
    {h | h ∈ Γ ∧ obs h = o} ⊆ compliantFailures Γ W P ↔
      Certifies P Γ obs o ∧ ∀ h ∈ Γ, obs h = o → h ∉ W := by
  simp only [Certifies, breaches_eq_empty_iff]
  exact ⟨fun h => ⟨fun x hx ho => (h ⟨hx, ho⟩).1.2, fun x hx ho => (h ⟨hx, ho⟩).2⟩,
    fun h x hx => ⟨⟨hx.1, h.1 x hx.1 hx.2⟩, h.2 x hx.1 hx.2⟩⟩

theorem forall_reveals_iff {R : Type*} {P : R → ι → Set H} {Γ : Set H} {obs : H → O} {o : O} :
    (∀ r, Reveals (P r) Γ obs o) ↔ Reveals (fun _ : Unit => ⋃ r, ⋂ i, P r i) Γ obs o := by
  simp only [Reveals, ne_eq, breaches_eq_empty_iff, iInter_const, mem_iUnion, not_exists]
  exact ⟨fun h x hx ho r => h r x hx ho, fun h r x hx ho => h x hx ho r⟩

/-! ### The pump at `T = 4`, settings `(11, 9)` -/

theorem reveals_of_narrow :
    Reveals pumpDuty {(10, 8)} final4 18 ∧ ¬ Reveals pumpDuty pumpΓ final4 18 := by
  obtain ⟨⟨⟨hΓ, ho⟩, h⟩, -, h'⟩ := final18_witnesses
  refine ⟨?_, fun hr => hr _ hΓ ho h⟩
  rintro _ rfl -
  exact h' ▸ Nonempty.ne_empty ⟨Station.inlet, trivial⟩

theorem inlet11_inexact :
    (∃ h ∈ evidence4 18, |h.1 - 11| ≤ 1 ∧ breaches pumpDuty h = univ) ∧
      ∃ h ∈ evidence4 22, |h.1 - 11| ≤ 1 ∧ breaches pumpDuty h = {Station.inlet} := by
  refine ⟨⟨(12, 10), ⟨by simp [pumpΓ], by simp [final4]⟩, by norm_num, ?_⟩,
    (12, 9), ⟨by simp [pumpΓ], by simp [final4]⟩, by norm_num, ?_⟩ <;>
  · ext i; cases i <;> simp [pumpDuty]

theorem endpoint_insufficient_of_varying :
    let V : ℝ → ℝ := fun t => 10 + ∫ s in (0 : ℝ)..t, (14 - 5 / 2 * s - 9)
    V 4 = 10 ∧ V 2 = 15 := by
  intro V
  have h : ∀ t, V t = 10 + (5 * t - 5 / 4 * t ^ 2) := fun t => by
    have : (fun s : ℝ => 14 - 5 / 2 * s - 9) = fun s => 5 - 5 / 2 * s := by ext; ring
    simp only [V, this]
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul]
    simp; ring
  constructor <;> rw [h] <;> norm_num

end Cascade.Organization.Guarantees
