import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# The invariance kernel and its neighbours

The invariance kernel `AInv` is the kernel of a choice system with a single, always enabled choice, so it
is the limit of its finite horizons with no finiteness hypothesis.  An invariance domain in which every
state has an enabled input lies in the controller-input, nature-response kernel; an admitted state with a
step to itself lies in the viability kernel.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability

open FormedPresents
open Predecessor (ChoiceSys P V L)

variable {S X : Type} (T : Sys S X)

/-- Nothing is chosen: the one choice is enabled at every state, and its response set is every response
to every input, inadmissible ones included. -/
def ainvChoice : ChoiceSys S Unit where
  adm := T.adm
  en _ _ := True
  resp s _ := {s' | ∃ x, T.step s x s'}

theorem V_ainvChoice : V (ainvChoice T) = AInv T := by
  have h (D : Set S) : D ⊆ P (ainvChoice T) D ↔ AInvDomain T D :=
    ⟨fun h => ⟨fun _ hs => (h hs).1, fun _ hs x _ hst => (h hs).2.choose_spec.2 ⟨x, hst⟩⟩,
      fun h s hs => ⟨h.1 hs, (), trivial, fun _ ⟨x, hst⟩ => h.2 s hs x _ hst⟩⟩
  exact congrArg Set.sUnion (Set.ext h)

theorem ainv_eq_L : AInv T = L (ainvChoice T) := (V_ainvChoice T).symm.trans
  (Predecessor.V_eq_L_of_finiteBasis _ fun _ _ =>
    ⟨{()}, fun _ _ => trivial, fun c _ => ⟨c, by simp, subset_rfl⟩⟩)

variable {T}

theorem ainv_live_sub_rviab {D : Set S} (hD : AInvDomain T D)
    (hlive : ∀ s ∈ D, ∃ x s', T.step s x s') : D ⊆ V (rviabChoice T) :=
  (P _).le_gfp fun s hs =>
    let ⟨x, hx⟩ := hlive s hs
    ⟨hD.1 hs, x, hx, fun s' h => hD.2 s hs x s' h⟩

theorem mem_V_of_self_step {s : S} {x : X} (hs : s ∈ T.adm) (h : T.step s x s) :
    s ∈ V (viabChoice T) :=
  (P _).le_gfp ((subset_P_viabChoice_iff T (D := {s})).2
    ⟨by simpa, by rintro _ rfl; exact ⟨x, _, h, rfl⟩⟩) rfl

end Cascade.ChoiceSystem.Viability
