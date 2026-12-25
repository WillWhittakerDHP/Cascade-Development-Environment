import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation

/-!
# A negated midpoint report is not a negated derived total

To reject a report is to negate its content, a value on its node and occasion.  Given both endpoint reports, "the
midpoint is not 20" and "the valve does not drop 12" leave the same states, and acceptances and rejections keep them
alike (`fut_accNeg`).  The families stay equal when the inlet report is withdrawn (`fam_remove_inlet`), and withdrawing
the outlet report separates them (`not_fut_full`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.NegatedReports

open LeastTranslation
open Assembly.Ports (Latent base pressure)

/-- Inlet 60, outlet 8, and the midpoint is not 20. -/
def negMid : State Label Latent := [ra, rc, ⟨.b, {x | pressure x 2 = 20}, false⟩]

/-- Inlet 60, outlet 8, and the valve does not drop 12. -/
def negValve : State Label Latent := [ra, rc, ⟨.b, {x | x.2 2 = 12}, false⟩]

private lemma holds_iff {x : Latent} (h : x ∈ rc.holds) :
    x ∈ (⟨.b, {x | pressure x 2 = 20}, false⟩ : Lit Label Latent).holds ↔
      x ∈ (⟨.b, {x | x.2 2 = 12}, false⟩ : Lit Label Latent).holds := by
  simp [rc, rep, Lit.holds, Assembly.Ports.Quantity.eval, pressure] at h ⊢
  exact not_congr ⟨fun _ => by linarith, fun _ => by linarith⟩

theorem fut_accNeg : Fut base Prod.snd (Menu nodeReports ∅) negMid negValve :=
  fut_menu_empty <| by
    ext x
    simp only [mem_Fam_iff, negMid, negValve, List.forall_mem_cons]
    have := holds_iff (x := x)
    tauto

theorem fam_remove_inlet : Fam base (remove negMid {.a}) = Fam base (remove negValve {.a}) := by
  have e (φ : Set Latent) : remove [ra, rc, ⟨.b, φ, false⟩] {.a} = [rc, ⟨.b, φ, false⟩] := by
    simp [remove, ra, rc, rep]
  ext x
  simp only [mem_Fam_iff, negMid, negValve, e, List.forall_mem_cons]
  have := holds_iff (x := x)
  tauto

theorem not_fut_full : ¬ Fut base Prod.snd (Menu nodeReports Set.univ) negMid negValve := by
  have : Nonempty Label := ⟨.a⟩
  simp only [fut_menu_iff (pressure_separating.mono (subset_finiteMeets _)), Set.subset_univ, true_imp_iff]
  intro h
  have hx : ((60, ![40, 0, 0]) : Latent) ∈ Fam base (remove negValve {.c}) := by
    refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
    simp [remove, negValve, ra, rc, rep, Lit.holds, Assembly.Ports.Quantity.eval, pressure]
  rw [← h] at hx
  have := hx.2 ⟨.b, {x | pressure x 2 = 20}, false⟩ (by simp [negMid])
  norm_num [Lit.holds, pressure] at this

end Cascade.Dynamics.FutureEquivalence.NegatedReports
