import COMMISSIONS.«LIB-P01».bridge.CascadeBridge.FiniteDepthObstruction

/-!
CE-04 critic-1: the exactness sentence of BRG-0002 ("a language in S has P iff no pair") is true
read existentially (exists_omegaCoarse_P_iff_no_pair) and false read universally ("every language
in S has P iff no pair"). Witness: the complete graph on ℕ with the discrete initial partition ⊥.
There is no bad pair, yet the constant one-question language is finite-depth (hence ω-coarse)
and its agreement (everything) is not bisimilarity (equality).
-/

namespace CascadeBridge.CriticCE04

open CascadeCompanion.Refinement
open Cascade.Agreement
open CascadeBridge.FiniteDepthObstruction

def constLang : Unit → ℕ → Unit := fun _ _ => ()

theorem no_pair_bot :
    ∀ m m', omegaApprox completeGraph ⊥ m m' → Bisimilar completeGraph ⊥ m m' := by
  intro m m' h
  have h0 : (⊥ : Setoid ℕ) m m' := (omegaApprox_iff _ _ _ _).1 h 0
  have e : m = m' := h0
  subst e
  refine ⟨fun x y => x = y, ⟨?_, ?_⟩, rfl⟩
  · rintro x y rfl a
    exact ⟨fun x' hx => ⟨x', hx, rfl⟩, fun y' hy => ⟨y', hy, rfl⟩⟩
  · rintro x y rfl
    exact (⊥ : Setoid ℕ).refl' x

theorem constLang_finiteDepth : FiniteDepth completeGraph ⊥ constLang :=
  fun _ => ⟨0, fun _ _ _ => rfl⟩

theorem constLang_not_P : ¬ AgreeIsBisimilarity completeGraph ⊥ constLang := by
  intro hP
  obtain ⟨R, ⟨_, hp⟩, h⟩ := (hP 0 1).1 (fun _ => rfl)
  have h01 : (0 : ℕ) = 1 := hp 0 1 h
  exact absurd h01 (by decide)

/-- The universal reading of the exactness sentence fails. -/
theorem universal_exactness_fails :
    ¬ ∀ (M L : Type) (T : LTS M L) (p : Setoid M) (ι α : Type) (obs : ι → M → α),
        OmegaCoarse T p obs →
          (AgreeIsBisimilarity T p obs ↔ ∀ m m', omegaApprox T p m m' → Bisimilar T p m m') :=
  fun h => constLang_not_P ((h ℕ Unit completeGraph ⊥ Unit Unit constLang
    (finiteDepth_omegaCoarse _ _ _ constLang_finiteDepth)).2 no_pair_bot)

end CascadeBridge.CriticCE04
