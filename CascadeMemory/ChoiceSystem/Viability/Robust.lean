import CascadeMemory.ChoiceSystem.Viability.FormedPresents

/-!
# Controller-input, nature-response viability

For a relational system `T : FormedPresents.Sys S X`, `rviabChoice T` is the choice system in which a
choice is an enabled input and its response set is every response to it, inadmissible ones included.  A
set is post-fixed for its predecessor when some input is enabled at each member and every response to
it stays inside (`∃ x ∀ s'`); the kernel `V (rviabChoice T)` of the general construction
(`ChoiceSystem/Predecessor/Basic.lean`) is controller-input, nature-response viability.  It lies
inside the viability kernel `V (viabChoice T)`, in general strictly
(`rviab_sub_viab`; `kernel_order` in `ChoiceSystem/Viability/KernelOrder.lean`).
-/

namespace Cascade.ChoiceSystem.Viability

open FormedPresents
open Predecessor (ChoiceSys P V V_sub_adm)

/-- `∃ x ∀ s'` as a choice system: a choice is an enabled input; its response set is the full set of
responses (inadmissible ones included). -/
def rviabChoice {S X : Type} (T : Sys S X) : ChoiceSys S X where
  adm := T.adm
  en s x := ∃ s', T.step s x s'
  resp s x := {s' | T.step s x s'}

theorem rviab_sub_viab {S X : Type} (T : Sys S X) : V (rviabChoice T) ⊆ V (viabChoice T) := by
  apply OrderHom.le_gfp
  refine (subset_P_viabChoice_iff T).2 ⟨V_sub_adm _, fun s hs => ?_⟩
  obtain ⟨-, x, ⟨s', hst⟩, hall⟩ := (P (rviabChoice T)).map_gfp.ge hs
  exact ⟨x, s', hst, hall hst⟩

end Cascade.ChoiceSystem.Viability
