import Form.LeafClaim

/-!
# Attributing features to unnamed portions of a run

Leaf claims can say that some unnamed portion of a run has given attributes, without atoms for attributes.  The
attributes of unnamed leaves are carried by declared, open cells of unsettled existence under the pipe run, one for
each Boolean valuation pattern.  In the example `P` a leaking portion at the furnace (`leakToFurnace_possYes`) and two
portions with one attribute each (`crossCut_possYes`) are possible; each contains a leak (`someLeak`), and there need be
none (`someLeak_possNo`).  With one holder for each attribute instead, no portion can bear both
(`bothNaive_impossible`).

Pipe run `1` is a closed whole whose parts are four open cells (2^k cells for k = 2 attributes):
  2 = leaks ∧ corroded, 3 = leaks ∧ ¬corroded, 4 = ¬leaks ∧ corroded, 5 = neither.
Furnace `6` is a point.  Every leaf of the run is an anonymous leaf of exactly one cell.
-/

namespace Cascade.Form.LeafClaim.ExistentialAttribution
open _root_.Form _root_.Form.LeafClaim

/-- The run with its four cells and the furnace. An attribute of an unnamed leaf is given by the cell that owns it, so
it varies with the completion. -/
def P : Pres where
  refs := [1, 2, 3, 4, 5, 6]
  parent := [(2, 1), (3, 1), (4, 1), (5, 1)]
  openI := [2, 3, 4, 5]
  closedB := []
  unsettled := [2, 3, 4, 5]
  known := []
  possible := []
  excluded := []

/-- "the leaf bound to `i` leaks": it is owned by one of the two leaking cells. -/
def leaks (i : Nat) : Claim := .or (.within i 2) (.within i 3)
/-- "the leaf bound to `i` is corroded": it is owned by one of the two corroded cells. -/
def corr (i : Nat) : Claim := .or (.within i 2) (.within i 4)

/-- "some not-yet-identified portion of the run carries a leak" -/
def someLeak : Claim := .ex 0 1 (leaks 0)
/-- "some leaking portion of the run connects directly to the furnace" (shared witness) -/
def leakToFurnace : Claim := .ex 0 1 (.and (leaks 0) (.reach (.var 0) (.names [6]) 1))
/-- "some portion leaks and is not corroded, and some portion is corroded and does not leak" -/
def crossCut : Claim := .and (.ex 0 1 (.within 0 3)) (.ex 1 1 (.within 1 4))

theorem leakToFurnace_possYes : ∃ G, P.Completes G ∧ Claim.holds P G Env.empty leakToFurnace :=
  (possYesPositiveB_iff P ((PF.isPositive_iff _).1 (by decide))).1 (by decide)

theorem crossCut_possYes : ∃ G, P.Completes G ∧ Claim.holds P G Env.empty crossCut :=
  (possYesPositiveB_iff P ((PF.isPositive_iff _).1 (by decide))).1 (by decide)

/-- A completion with a dry run: one anonymous leaf (number 40) in the "neither" cell. -/
def Gdry : Comp := ⟨[40, 6], fun a => if a = 40 then some 5 else if a = 6 then some 6 else none, []⟩

theorem Gdry_completes : P.Completes Gdry := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [Gdry] at he
  · intro a ha o ho
    simp only [Gdry, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Gdry] at ho <;> subst ho <;> decide
  · intro x hx hu
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx hu
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · exact ⟨40, by simp [Gdry], 5, by simp [Gdry], by decide⟩
    · exact ⟨6, by simp [Gdry], 6, by simp [Gdry], by decide⟩
  · intro e he; simp [Gdry] at he
  · intro e he; simp [P] at he

theorem someLeak_possNo : P.Completes Gdry ∧ ¬ Claim.holds P Gdry Env.empty someLeak := by
  refine ⟨Gdry_completes, fun h => ?_⟩
  have := (Claim.eval_iff P Gdry (by intro e he; simp [Gdry] at he) someLeak Env.empty).2 h
  revert this; decide

/-- One holder for each attribute, the two side by side under an open run. -/
def Q : Pres where
  refs := [1, 7, 8]
  parent := [(7, 1), (8, 1)]
  openI := [1, 7, 8]
  closedB := []
  unsettled := [7, 8]
  known := []
  possible := []
  excluded := []

def bothNaive : Claim := .ex 0 1 (.and (.within 0 7) (.within 0 8))

theorem bothNaive_impossible : ¬ ∃ G, Q.Completes G ∧ Claim.holds Q G Env.empty bothNaive := by
  rw [← possYesPositiveB_iff Q ((PF.isPositive_iff _).1 (by decide))]
  decide

end Cascade.Form.LeafClaim.ExistentialAttribution
