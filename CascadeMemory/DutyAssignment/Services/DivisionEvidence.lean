import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# Compliant histories of adequate divisions of the two pumps' service

The two histories in which the only ready pump delivers comply with every adequate division (`solo_compliant`, stated
for `AtLeast`; by `adequate_mono` it covers `Exactly`).  On the full windows, where exactly one pump must deliver, the
compliant histories are these two and one with both ready (`exactly_full_compliant`).  Where at least one must, no
history but those two complies with every adequate division (`atLeast_full_shared`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection.Examples.TwoPumps

theorem solo_compliant {u : Pump → Set Coord} {D : Pump → Set Hist} (hD : Adequate u Γ AtLeast circ Owed D) :
    {mk true false true false, mk false true false true} ⊆ Γ ∩ ⋂ j, D j := by
  rintro _ (rfl | rfl)
  · obtain ⟨x, hx, hc⟩ := hD.2.2 (true, false) (by simp [Owed])
    have hW := hD.2.1 hx
    have hΓ := hx.1
    convert hx
    revert hΓ hW hc; clear hx; hist_cases x <;> simp [Γ, AtLeast, circ]
  · obtain ⟨x, hx, hc⟩ := hD.2.2 (false, true) (by simp [Owed])
    exact pin_al_01 x hx.1 (hD.2.1 hx) hc ▸ hx

theorem exactly_full_compliant {D : Pump → Set Hist} (hD : Adequate full Γ Exactly circ Owed D) :
    Γ ∩ ⋂ j, D j = {mk true false true false, mk false true false true, mk true true true false} ∨
      Γ ∩ ⋂ j, D j = {mk true false true false, mk false true false true, mk true true false true} := by
  have hs := solo_compliant (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast hD)
  have hAB : ¬ (mk true true true false ∈ Γ ∩ ⋂ j, D j ∧ mk true true false true ∈ Γ ∩ ⋂ j, D j) := fun h =>
    Pumps.exactly_full_not_both_sound ⟨D, hD.1, hD.2.1, ⟨_, h.1, rfl, rfl, rfl⟩, _, h.2, rfl, rfl, rfl⟩
  have hsub : ∀ x ∈ Γ ∩ ⋂ j, D j, x = mk true false true false ∨ x = mk false true false true ∨
      x = mk true true true false ∨ x = mk true true false true := fun x hx => by
    have hW := hD.2.1 hx
    have hΓ := hx.1
    revert hΓ hW; clear hx; hist_cases x <;> simp [Γ, Exactly]
  obtain ⟨x, hx, hc⟩ := hD.2.2 (true, true) (by simp [Owed])
  have h10 := hs (Or.inl rfl)
  have h01 := hs (Or.inr rfl)
  rcases hsub x hx with rfl | rfl | rfl | rfl
  · simp [circ] at hc
  · simp [circ] at hc
  · refine Or.inl (Set.Subset.antisymm (fun y hy => ?_) ?_)
    · rcases hsub y hy with h | h | h | rfl
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (hAB ⟨hx, hy⟩).elim]
    · rintro _ (rfl | rfl | rfl) <;> assumption
  · refine Or.inr (Set.Subset.antisymm (fun y hy => ?_) ?_)
    · rcases hsub y hy with h | h | rfl | h
      exacts [Or.inl h, Or.inr (Or.inl h), (hAB ⟨hy, hx⟩).elim, Or.inr (Or.inr h)]
    · rintro _ (rfl | rfl | rfl) <;> assumption

theorem atLeast_full_shared (x : Hist) :
    (∀ D, Adequate full Γ AtLeast circ Owed D → x ∈ Γ ∩ ⋂ j, D j) ↔
      x = mk true false true false ∨ x = mk false true false true := by
  refine ⟨fun h => ?_, fun h D hD => solo_compliant hD h⟩
  have hA := h _ (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast adequate_primaryA_full)
  have hB := h _ (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast adequate_primaryB_full)
  have h1 := Set.mem_iInter.1 hA.2 .A
  have h2 := Set.mem_iInter.1 hA.2 .B
  have h3 := Set.mem_iInter.1 hB.2 .A
  have hΓ := hA.1
  clear hA hB h
  revert h1 h2 h3 hΓ; hist_cases x <;> simp [Γ, primaryA, primaryB]

end Cascade.DutyAssignment.Services.Selection.Examples.TwoPumps
