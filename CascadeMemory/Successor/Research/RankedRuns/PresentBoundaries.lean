import Research.RankedRuns.BookMagazine

/-!
# A011 critic-2 · Ranked runs: boundary witnesses (review of `sk5cgwj8`)

Nothing here is adopted.

* `Graded.changed_vs_wrong_present`: on `Fin 3` with a graded law that forbids nothing and has no
  product structure (`0 → 1` costs 1, every other change 5), the earlier report `{0}` and the
  later report `{1, 2}` give different present attributions under "changed" (`{1}`) and "wrong"
  (`{1, 2}`); in the full model at error cost 2 the present is `{1}` (`Graded.presentAttr_two_eq`).
  So the closing sentence of the card's item 4 ("matters for the present only when the earlier
  report carried information about something the law keeps fixed") is not a consequence of the
  model: graded costs also carry the earlier report's information into the present.
* `AllForbidden.changed_mostPlausible`: if the law forbids every step (staying included), every run
  has rank `⊤`, and "changed" is among the most plausible even though change is forbidden and the
  error costs are finite: `forbidden_change_forces_error` needs its hypothesis `c w w = 0`.
* `Infallible.changed_mostPlausible_all_top`: with free staying, forbidden reconciling change and
  both reports infallible, "changed" is among the most plausible, at rank `⊤` like every run
  (the `⊤ ≤ ⊤` tie in `changed_mostPlausible_iff_of_refl`).
-/

set_option autoImplicit false

namespace A011.RankedRuns

open TwoReport

namespace Graded

/-- Staying free, `0 → 1` costs `1`, every other change costs `5`; nothing is forbidden. -/
def g (a b : Fin 3) : ℕ∞ := if a = b then 0 else if a = 0 ∧ b = 1 then 1 else 5

abbrev ψ : Set (Fin 3) := {w | w = 0}
abbrev φ : Set (Fin 3) := {w | w ≠ 0}

theorem changed_vs_wrong_present :
    (fun h : Run (Fin 3) 1 => h 1) '' bestWith (law g) (reports ψ φ 2 2) ∅ = {1} ∧
      (fun h : Run (Fin 3) 1 => h 1) '' bestWith (law g) (reports ψ φ 2 2) {false} = φ := by
  rw [image_one, image_one]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_bestWith, consistent_two,
      run2_zero, run2_one, errCost_empty, errCost_false, g] <;> revert w <;> decide

theorem presentAttr_two_eq : presentAttr (law g) (reports ψ φ 2 2) = {1} := by
  rw [presentAttr_two]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, g]
  revert w; decide

end Graded

namespace AllForbidden

/-- Every step, staying included, is forbidden. -/
def top (_ _ : Bool) : ℕ∞ := ⊤

theorem rank_top (h : Run Bool 1) : rank (law top) (reports {false} {true} 1 1) h = ⊤ := by
  classical
  rw [rank_eq]; simp [top]

theorem changed_mostPlausible :
    ∃ h, MostPlausible (law top) (reports {false} {true} 1 1) h ∅ := by
  refine ⟨run2 false true, mostPlausible_iff.mpr ⟨?_, fun h' => by rw [rank_top, rank_top]⟩⟩
  exact ((TwoReport.violated_eq_empty_iff _).mpr ⟨rfl, rfl⟩).symm

/-- Every run is most plausible (with its falsified reports). -/
theorem all_best : best (law top) (reports {false} {true} 1 1) = Set.univ := by
  ext h; simp only [best, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro h'; rw [rank_top, rank_top]

end AllForbidden

namespace Infallible

def stay (w w' : Bool) : ℕ∞ := if w = w' then 0 else ⊤

theorem rank_top (h : Run Bool 1) : rank (law stay) (reports {false} {true} ⊤ ⊤) h = ⊤ := by
  classical
  rw [rank_eq]; simp only [stay, Set.mem_singleton_iff]
  cases h 0 <;> cases h 1 <;> simp

theorem changed_mostPlausible_all_top :
    (∃ h, MostPlausible (law stay) (reports {false} {true} ⊤ ⊤) h ∅) ∧
      ∀ h : Run Bool 1, rank (law stay) (reports {false} {true} ⊤ ⊤) h = ⊤ := by
  refine ⟨⟨run2 false true, mostPlausible_iff.mpr ⟨?_, fun h' => by rw [rank_top, rank_top]⟩⟩,
    rank_top⟩
  exact ((TwoReport.violated_eq_empty_iff _).mpr ⟨rfl, rfl⟩).symm

end Infallible

end A011.RankedRuns
