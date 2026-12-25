import Organization.Atoms
import CascadeMemory.Reference.Placement.EffectivePlacement

/-!
# Erasing the placements of bearers that do not exist

Erasing from an organization the placements of the bearers absent from an interpretation gives the effective supplier of
that interpretation (`atoms_erase`), which by `adm_eff` and `ans_eff` has the same admissibility and answers.

Closure of a family under erasing, which suffices for an existence clause to change no possible answer
(`possibleAnsWhere_iff_of_effA_closed`), and closure under unplacing are independent (`closures_independent`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement.EffectivePlacement
open Cascade.FinHigraph
open ExistenceRule (unplace Wnone)

theorem ordMeans_filter {n : ℕ} {H : FinHigraph n} {μ : Fin n → List ℕ} (p : ℕ → Bool) {x : Fin n} {b : ℕ} :
    OrdMeans H (fun y => (μ y).filter p) x (.atom b) ↔ OrdMeans H μ x (.atom b) ∧ p b = true := by
  constructor
  · intro h
    generalize hv : (.atom b : Value ℕ) = v at h
    induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom hs hd => cases hv; exact ⟨.atom hs (List.mem_filter.1 hd).1, (List.mem_filter.1 hd).2⟩
    | union hs hp hy _ ih => exact ⟨.union hs hp hy (ih hv).1, (ih hv).2⟩
    | prod => cases hv
    | nil => trivial
    | cons => trivial
  · rintro ⟨h, hb⟩
    generalize hv : (.atom b : Value ℕ) = v at h
    induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom hs hd => cases hv; exact .atom hs (List.mem_filter.2 ⟨hd, hb⟩)
    | union hs hp hy _ ih => exact .union hs hp hy (ih hv)
    | prod => cases hv
    | nil => trivial
    | cons => trivial

theorem atoms_erase (O : Org) (W : World) :
    (⟨O.n, O.H, fun y => (O.μ y).filter W.ex⟩ : Org).atoms = effA O.atoms W := by
  simp only [Org.atoms, effA, Atoms.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext <;>
    simp only [eq_iff_iff, ordMeans_filter, ConstituentOf, List.mem_filter] <;> tauto

theorem closures_independent :
    (∃ 𝒜 : Set Atoms, (∀ A ∈ 𝒜, ∀ W, effA A W ∈ 𝒜) ∧ ∃ A ∈ 𝒜, ∃ b, unplace A b ∉ 𝒜) ∧
    ∃ 𝒜 : Set Atoms, (∀ A ∈ 𝒜, ∀ b, unplace A b ∈ 𝒜) ∧ ∃ A ∈ 𝒜, ∃ W, effA A W ∉ 𝒜 := by
  let A : Atoms := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩
  refine ⟨⟨{A | ∀ b, A.reaches b 0 0 → A.member 0 b}, fun A hA W b h => ⟨hA b h.1, h.2⟩, A, fun _ _ => trivial, 0,
    fun h => (h 0 trivial).2 rfl⟩, {A | A.reaches 0 0 0}, fun _ h _ => h, A, trivial, Wnone false, fun h => ?_⟩
  simpa [Wnone] using h.2

end Cascade.Reference.Placement.EffectivePlacement
