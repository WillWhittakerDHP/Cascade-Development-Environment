import CascadeMemory.Inquiry.Horizons.FiniteResponseDeadline
import CascadeMemory.Inquiry.Horizons.GuaranteedConclusion
import CascadeMemory.Settling.Policies.Drawers

/-!
# Guaranteed conclusion on finite records

The record game of a family of cases is played on its finite records: the inquirer picks a test and the
response is any outcome that leaves a record of some case of the family.  With finitely many outcomes each guaranteed
conclusion comes within some fixed number of tests (`mu_recordGame`).  The drawers with a token somewhere have the same
finite records as all the drawers (`Drawers.records_warranted`).  On them the
empty record has no guaranteed conclusion (`Drawers.nil_not_mem_mu`), although searching the drawers in order settles
every case with a token (`Settling.Policies.Drawers.search_settles_eventually`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.RecordGames

open AnswerFields
open ChoiceSystem.Viability.FormedPresents (Sys)
open Settling.Policies

variable {X I O : Type}

/-- The finite records, latest test first, of cases of `Γ` under the tests `t`. -/
def records (t : I → X → O) (Γ : Set X) : Set (List (I × O)) :=
  {h | ∃ c ∈ Γ, ∀ p ∈ h, t p.1 c = p.2}

/-- The game on a set `K` of records: test `i` may return any outcome that leaves a record in `K`. -/
def recordGame (K : Set (List (I × O))) : Sys (List (I × O)) I :=
  ⟨K, fun h i h' => ∃ o, h' = (i, o) :: h ∧ h' ∈ K⟩

theorem mu_recordGame [Finite O] (K G : Set (List (I × O))) :
    mu (recordGame K) G = ⋃ n, stage (recordGame K) G n :=
  mu_eq_iUnion_stage_of_finite_refinement _ G fun h i he =>
    ⟨i, he, (Set.finite_range fun o => (i, o) :: h).subset fun _ ⟨o, ho, _⟩ => ⟨o, ho.symm⟩, fun _ h => h⟩

theorem Drawers.exists_unopened (h : List (ℕ × Bool)) : ∃ N, ∀ m ≥ N, ∀ p ∈ h, p.1 ≠ m := by
  obtain ⟨N, hN⟩ := (h.map Prod.fst).toFinset.bddAbove
  exact ⟨N + 1, fun m hm p hp e => by
    have := hN (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hp)))
    omega⟩

theorem Drawers.records_warranted : records Drawers.t Drawers.W = records Drawers.t Set.univ := by
  refine Set.Subset.antisymm (fun h ⟨c, _, hc⟩ => ⟨c, trivial, hc⟩) ?_
  rintro h ⟨_ | m, -, hc⟩
  · obtain ⟨N, hN⟩ := exists_unopened h
    exact ⟨some N, ⟨N, rfl⟩, fun p hp => by
      rw [← hc p hp]; simp [Drawers.t, (hN N le_rfl p hp).symm]⟩
  · exact ⟨some m, ⟨m, rfl⟩, hc⟩

theorem Drawers.nil_not_mem_mu :
    [] ∉ mu (recordGame (records Drawers.t Drawers.W))
      {h | ∃ y, ∀ c ∈ Drawers.W, (∀ p ∈ h, Drawers.t p.1 c = p.2) → Drawers.R c y} := by
  refine Set.disjoint_left.1 (disjoint_mu _ _ (D := {h | ∀ p ∈ h, p.2 = «false»}) ?_ ?_) (by simp)
  · refine Set.disjoint_left.2 fun h hh ⟨y, hy⟩ => ?_
    obtain ⟨N, hN⟩ := exists_unopened h
    have key : ∀ m ≥ N, Drawers.R (some m) y := fun m hm => hy _ ⟨m, rfl⟩ fun p hp => by
      rw [hh p hp]; simp [Drawers.t, (hN m hm p hp).symm]
    have h1 := key (2 * N) (by omega)
    have h2 := key (2 * N + 1) (by omega)
    simp [Drawers.R, Drawers.ans] at h1 h2
    simp [h1] at h2
  · intro h hh i _
    have hh' : ∀ p ∈ (i, «false») :: h, p.2 = «false» := by simpa using hh
    refine ⟨_, hh', «false», rfl, ?_⟩
    rw [records_warranted]
    exact ⟨none, trivial, fun p hp => by rw [hh' p hp]; simp [Drawers.t]⟩

end Cascade.Inquiry.Horizons.RecordGames
