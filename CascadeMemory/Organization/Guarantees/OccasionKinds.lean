import CascadeMemory.Organization.Guarantees.Drain
import CascadeMemory.Organization.Guarantees.Limits

/-!
# Kinds of failed occasion, the boundary of the whole, and control

* Four kinds of history exclude one another (`OccasionKind.eq_of_mem`) without covering every failure: a failure in
  service, with the configuration as planned (`h ∈ S ∩ Γ`), that has a breach and whose compliant counterpart fails too
  is of no kind.  For the pump see `pump_kind_iff`.
* The kinds are relative to the boundary of the whole.  An admitted failure, otherwise in service, that lacks a
  habit on which service is conditional is outside service; once the habit is a duty instead, it is a responsible
  breach iff its compliant counterpart succeeds (`kind_of_move`).
* When the whole is enlarged and further conditions are taken in, as duties or as assumptions, the compliant failures
  are the extensions of the old ones that meet the new conditions (`compliantFailures_extend`).
* If there is a constituent, some duties that can be met together whatever the uncontrolled circumstances guarantee
  success exactly when in no admitted circumstances does every admitted history fail
  (`exists_dischargeable_guarantee_iff`, where `e h` is what the constituents do not control in `h`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

open Set
open Drain (compliantFailures)
open Limits (pumpW4)

variable {H H' ι κ E : Type*}

inductive OccasionKind | outsideService | responsibleBreach | assemblyBreach | compliantFailure

/-- The histories of each kind, for one demand `W`: `S` holds those in service (a duty arose), `Γ` those whose
configuration is as planned, and `c h` is the compliant counterpart of `h`, supplied with the model. -/
def OccasionKind.histories (S Γ W : Set H) (P : ι → Set H) (c : H → H) : OccasionKind → Set H
  | outsideService => Sᶜ
  | responsibleBreach => {h | h ∈ (S ∩ Γ) \ W ∧ breaches P h ≠ ∅ ∧ c h ∈ W}
  | assemblyBreach => S \ Γ
  | compliantFailure => S ∩ compliantFailures Γ W P

theorem OccasionKind.eq_of_mem {S Γ W : Set H} {P : ι → Set H} {c : H → H} {h : H} {k k' : OccasionKind}
    (hk : h ∈ k.histories S Γ W P c) (hk' : h ∈ k'.histories S Γ W P c) : k = k' := by
  cases k <;> cases k' <;>
    simp only [histories, compliantFailures, ← breaches_eq_empty_iff, mem_compl_iff, mem_sdiff, mem_inter_iff,
      mem_ofPred_eq] at hk hk' <;> first | rfl | (exfalso; tauto)

theorem pump_kind_iff {h : ℤ × ℤ} (hΓ : h ∈ pumpΓ) (hW : h ∉ pumpW4) :
    (∃ k : OccasionKind, h ∈ k.histories univ pumpΓ pumpW4 pumpDuty fun _ => (11, 9)) ↔ h = (11, 9) := by
  have hc : ((11, 9) : ℤ × ℤ) ∉ pumpW4 := by simp [pumpW4, final4]
  have hb : breaches pumpDuty h = ∅ ↔ h = (11, 9) := by rw [pump_breaches_eq_empty_iff, Prod.ext_iff]
  constructor
  · rintro ⟨_ | _ | _ | _, hk⟩
    · exact (hk trivial).elim
    · exact (hc hk.2.2).elim
    · exact (hk.2 hΓ).elim
    · exact hb.1 (breaches_eq_empty_iff.2 hk.2.1.2)
  · exact fun h => ⟨.compliantFailure, trivial, ⟨hΓ, breaches_eq_empty_iff.1 (hb.2 h)⟩, hW⟩

theorem kind_of_move {S Γ W D : Set H} {P : ι → Set H} {c : H → H} {h : H} (hS : h ∈ S) (hΓ : h ∈ Γ) (hW : h ∉ W)
    (hD : h ∉ D) :
    h ∈ OccasionKind.outsideService.histories (S ∩ D) Γ W P c ∧
      (h ∈ OccasionKind.responsibleBreach.histories S Γ W (fun i : Option ι => i.elim D P) c ↔ c h ∈ W) :=
  ⟨fun h => hD h.2, fun h => h.2.2, fun hc =>
    ⟨⟨⟨hS, hΓ⟩, hW⟩, Nonempty.ne_empty ⟨none, hD⟩, hc⟩⟩

theorem compliantFailures_extend (f : H' → H) (Γ W : Set H) (P : ι → Set H) (Q : κ → Set H') :
    compliantFailures (f ⁻¹' Γ) (f ⁻¹' W) (Sum.elim (fun i => f ⁻¹' P i) Q) =
        f ⁻¹' compliantFailures Γ W P ∩ ⋂ k, Q k ∧
      compliantFailures (f ⁻¹' Γ ∩ ⋂ k, Q k) (f ⁻¹' W) (fun i => f ⁻¹' P i) =
        f ⁻¹' compliantFailures Γ W P ∩ ⋂ k, Q k := by
  constructor <;> ext <;> simp [compliantFailures] <;> tauto

theorem exists_dischargeable_guarantee_iff [Nonempty ι] (Γ W : Set H) (e : H → E) :
    (∃ P : ι → Set H, (∀ h ∈ Γ, ∃ y ∈ Γ ∩ ⋂ i, P i, e y = e h) ∧ Γ ∩ ⋂ i, P i ⊆ W) ↔
      ¬ ∃ h ∈ Γ, ∀ y ∈ Γ, e y = e h → y ∉ W := by
  push Not
  constructor
  · rintro ⟨P, hP, hW⟩ h hh
    obtain ⟨y, hy, he⟩ := hP h hh
    exact ⟨y, hy.1, he, hW hy⟩
  · refine fun h => ⟨fun _ => W, fun x hx => ?_, by simp [iInter_const]⟩
    obtain ⟨y, hy, he, hw⟩ := h x hx
    exact ⟨y, ⟨hy, by simpa using hw⟩, he⟩

end Cascade.Organization.Guarantees
