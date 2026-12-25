import CascadeMemory.ChoiceSystem.Viability.Invariance

/-!
# The order of the four kernels

`AInv` asks for every response to every input, `Inv` for some response to every input, `V (rviabChoice T)` for
every response to some input and `V (viabChoice T)` for some response to some input.  When every admitted state
has some response, `AInv ⊆ V (rviabChoice T) ⊆ V (viabChoice T)` and `Inv ⊆ V (viabChoice T)`; when every admitted
state also responds to every input, `AInv ⊆ Inv`.  No other inclusion holds in general under either hypothesis:
the three systems of `kernel_order` refute one each, and the rest would imply those.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability

namespace Counterexamples.QuantifierSquare

open FormedPresents
open Predecessor (P V_sub_adm)

/-- Nature may answer the only input with an inadmissible response. -/
def U : Sys Bool Unit := ⟨{true}, fun s _ _ => s = true⟩

theorem U_inv : true ∈ Inv U :=
  ⟨{true}, ⟨le_refl _, fun _ hs _ => ⟨true, hs, rfl⟩⟩, rfl⟩

theorem U_not_rviab : true ∉ Predecessor.V (rviabChoice U) := by
  intro hm
  obtain ⟨-, x, -, hall⟩ := (P (rviabChoice U)).map_gfp.ge hm
  have : false ∈ U.adm := V_sub_adm (rviabChoice U) (hall (show U.step true x false from rfl))
  exact absurd this (by simp [U])

end Counterexamples.QuantifierSquare

open FormedPresents Predecessor Counterexamples.QuantifierSquare

/-- One admitted state `true`.  It stays under the input `true` and has the responses `r` to the input `false`. -/
def oneState (r : Set Bool) : Sys Bool Bool :=
  ⟨{true}, fun _ x s' => (x = true ∧ s' = true) ∨ (x = false ∧ s' ∈ r)⟩

theorem kernel_order :
    (∀ {S X : Type} (T : Sys S X), (∀ s ∈ T.adm, ∃ x s', T.step s x s') →
      AInv T ⊆ V (rviabChoice T) ∧ V (rviabChoice T) ⊆ V (viabChoice T) ∧ Inv T ⊆ V (viabChoice T) ∧
        ((∀ s ∈ T.adm, ∀ x, ∃ s', T.step s x s') → AInv T ⊆ Inv T)) ∧
      ((∀ s ∈ U.adm, ∀ x, ∃ s', U.step s x s') ∧ true ∈ Inv U ∧ true ∉ V (rviabChoice U)) ∧
      ((∀ s ∈ (oneState {false}).adm, ∀ x, ∃ s', (oneState {false}).step s x s') ∧
        true ∈ V (rviabChoice (oneState {false})) ∧ true ∉ Inv (oneState {false})) ∧
      ((∀ s ∈ (oneState ∅).adm, ∃ x s', (oneState ∅).step s x s') ∧
        true ∈ AInv (oneState ∅) ∧ true ∉ Inv (oneState ∅)) := by
  have not_inv : ∀ r : Set Bool, true ∉ r → true ∉ Inv (oneState r) := fun r hr h => by
    obtain ⟨s', hs', hi⟩ := (inv_domain _).2 true h false
    have : s' = true := (inv_domain _).1 hi
    simp_all [oneState]
  refine ⟨fun {S X} T hT => ⟨ainv_live_sub_rviab (ainv_domain T) fun s hs => hT s ((ainv_domain T).1 hs),
      rviab_sub_viab T, fun s hs => ?_, fun h s hs => ?_⟩,
    ⟨fun s hs _ => ⟨true, hs⟩, U_inv, U_not_rviab⟩,
    ⟨fun _ _ x => ⟨x, by cases x <;> simp [oneState]⟩, ?_, not_inv _ (by simp)⟩,
    ⟨fun _ _ => ⟨true, true, by simp [oneState]⟩, ⟨{true}, ⟨subset_rfl, ?_⟩, rfl⟩, not_inv _ (by simp)⟩⟩
  · obtain ⟨x, -⟩ := hT s ((inv_domain T).1 hs)
    have : Nonempty X := ⟨x⟩
    exact inv_sub_viab T hs
  · exact ⟨AInv T, ⟨(ainv_domain T).1, fun s hs x =>
      (h s ((ainv_domain T).1 hs) x).imp fun s' hst => ⟨hst, (ainv_domain T).2 s hs x s' hst⟩⟩, hs⟩
  · exact (P (rviabChoice (oneState {false}))).le_gfp (a := {true})
      (fun _ hs => ⟨hs, true, ⟨true, by simp [oneState]⟩, fun s' h => by simpa [oneState, rviabChoice] using h⟩) rfl
  · intro s _ x s' h
    simpa [oneState] using h.imp And.right fun h => h.2

end Cascade.ChoiceSystem.Viability
