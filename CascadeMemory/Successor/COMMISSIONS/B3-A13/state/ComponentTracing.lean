import COMMISSIONS.«B3-A13».state.OpeningsBoundaries

/-!
# RR-17 critic-4 · Which component does each familiar loss lie in?

Probe for the review of research card kz6qmyn9 (state attribution as a triple). Nothing here is
adopted. Reads B3-A13's own definitions (`Replacement`, `Views`) unchanged.

kz6qmyn9 classifies repair-vs-replacement as "a projection forgets something inside one component
(occupancy inside the organization)" and correlated-vs-uncorrelated attributions as "two components
conflated (condition with organization)". Replacement.lean labels `repair` as acting on the subject
(`cond`) and `install` on the organization (`occ`). Against that labelling:

* `pump_differs_in_both`: the pump's repaired and replaced configurations, which role-level
  observation identifies, differ in BOTH components (occupancy and constituent conditions).
* `repairs_loss_is_subject_only`: under constituent repairs alone, two configurations with the same
  occupancy (same organization) but different conditions are future-equivalent: the forgotten
  difference lies wholly in the subject component, not in occupancy.
* `views_loss_is_attribution_only`: with one fixed organization (the two coordinate views), the
  attributions {00,11} and {01,10} are distinct but have the same profile; the forgotten difference
  lies wholly in the attribution, under a single unchanged organization.
-/

set_option autoImplicit false

namespace B3A13.ComponentTracing

open B3A13.Replacement B3A13.Views

/-- Repaired vs replaced: same role-level state, different occupancy AND different conditions. -/
theorem pump_differs_in_both :
    roleState Pump.repaired = roleState Pump.replaced ∧
      Pump.repaired.occ ≠ Pump.replaced.occ ∧ Pump.repaired.cond ≠ Pump.replaced.cond := by
  refine ⟨(Pump.role_state_insufficient).1, Pump.repaired_replaced_occ_ne, ?_⟩
  intro h
  have := congrFun h 0
  simp [Pump.repaired, Pump.replaced, repair, install, Pump.start] at this

/-- One role, original installed and working; the shelf spare works in `a`, has failed in `b`. -/
def a : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, true]⟩
def b : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, false]⟩

/-- Under constituent repairs alone the loss is in the subject component: same occupancy,
different conditions, never distinguished at role level. -/
theorem repairs_loss_is_subject_only :
    a.occ = b.occ ∧ a ≠ b ∧
      ∀ w : List (Fin 2 × Bool), roleState (runRepairs a w) = roleState (runRepairs b w) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have := congrArg (fun σ : Config Unit (Fin 2) Bool => σ.cond 1) h
    simp [a, b] at this
  · intro w
    exact shelf_invisible_under_repairs a b rfl (fun r => rfl) w

/-- The two coordinate views on two Boolean constituents. -/
def cv : ∀ _ : Fin 2, (Fin 2 → Bool) → Bool := fun i g => g i

def Gsame : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
def Gdiff : Set (Fin 2 → Bool) := {![false, true], ![true, false]}

/-- One fixed organization; two attributions it cannot tell apart. -/
theorem views_loss_is_attribution_only :
    Gsame ≠ Gdiff ∧ profile cv Gsame = profile cv Gdiff := by
  constructor
  · intro h
    have : (![false, false] : Fin 2 → Bool) ∈ Gdiff := h ▸ (by simp [Gsame])
    simp only [Gdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h1 | h1
    · have := congrFun h1 1; simp at this
    · have := congrFun h1 0; simp at this
  · funext i
    ext x
    simp only [profile, Cascade.Answer.Field, cv, Gsame, Gdiff, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> cases x <;> simp

end B3A13.ComponentTracing

#print axioms B3A13.ComponentTracing.pump_differs_in_both
#print axioms B3A13.ComponentTracing.repairs_loss_is_subject_only
#print axioms B3A13.ComponentTracing.views_loss_is_attribution_only
