import Mathlib

/-!
# Gap sets: which observations belong to one run

A history says at which slots a condition is on, and its runs are the maximal blocks of consecutive on slots.  For
observations `t₀ < … < tₖ`, all on, the history determines its *gap set*: the indices `i < k` such that some slot
strictly between `tᵢ` and `tᵢ₊₁` is off.  Two observations lie in one run iff no gap between them is in the gap set
(`mem_run_iff`), and the number of runs met by at least one observation is `1 + |gap set|` (`encard_met`, both in
`RunGrouping/Runs.lean`).

An example, with observations at 4, 7 and 10:
* a controller known to give two 5-slot runs separated by one off slot, within slots 1 to 13 and with unknown offset,
  leaves exactly the gap sets `{0}` and `{1}`;
* without the controller, "first and last in different runs" leaves `{0}`, `{1}` and `{0, 1}`;
* both families give the same table of possible and of necessary co-membership, but different sets of possible counts
  (`{2}` versus `{2, 3}`);
* under the first, possible co-membership is not transitive (`possiblySame_not_transitive`).
-/

namespace Cascade.Histories.RunGrouping

/-- A history: which slots are on. -/
abbrev History := ℕ → Bool

/-- Gap `i` (between observation `i` and `i+1`, 0-indexed) is interrupted in `h`. -/
def interrupted (h : History) (obs : List ℕ) (i : ℕ) : Bool :=
  let lo := obs.getD i 0
  let hi := obs.getD (i + 1) 0
  (List.range' (lo + 1) (hi - lo - 1)).any (fun t => !h t)

/-- The interrupted gaps. -/
def gapSet (h : History) (obs : List ℕ) : Finset ℕ :=
  (Finset.range (obs.length - 1)).filter (fun i => interrupted h obs i)

/-- Controller histories: two 5-slot runs separated by one off slot, starting at `1 + o`. -/
def controller (o : ℕ) : History := fun t =>
  (1 + o ≤ t && t ≤ 5 + o) || (7 + o ≤ t && t ≤ 11 + o)

def obs : List ℕ := [4, 7, 10]

def consistent (h : History) : Bool := obs.all h

/-- Offsets keeping both runs within slots 1 … 13. -/
def offsets : List ℕ := [0, 1, 2]

def controllerFamily : Finset (Finset ℕ) :=
  ((offsets.filter (fun o => consistent (controller o))).map
    (fun o => gapSet (controller o) obs)).toFinset

theorem controller_offsets :
    offsets.filter (fun o => consistent (controller o)) = [0, 2] := by decide

theorem controllerFamily_eq : controllerFamily = {{0}, {1}} := by decide

/-- Gap sets compatible with "first and last observation in different runs". -/
def inspectorFamily : Finset (Finset ℕ) :=
  (Finset.range 2).powerset.filter (fun G => (0 ∈ G ∨ 1 ∈ G))

theorem inspectorFamily_eq : inspectorFamily = {{0}, {1}, {0, 1}} := by decide

/-- For each gap set in `inspectorFamily`, a history on at the observations that has it (`witness_realizes`). -/
def witness : Finset ℕ → History
  | G => fun t => decide (t = 4) || decide (t = 7) || decide (t = 10) ||
      ((decide (t = 5) || decide (t = 6)) && !(decide (0 ∈ G))) ||
      ((decide (t = 8) || decide (t = 9)) && !(decide (1 ∈ G)))

theorem witness_realizes : ∀ G ∈ inspectorFamily,
    consistent (witness G) = true ∧ gapSet (witness G) obs = G := by decide

/-- Observations `i < j` (0-indexed) can share a run under gap set `G`. -/
def sameRun (G : Finset ℕ) (i j : ℕ) : Bool := decide (∀ g ∈ Finset.Ico i j, g ∉ G)

def possiblySame (𝒢 : Finset (Finset ℕ)) (i j : ℕ) : Bool := decide (∃ G ∈ 𝒢, sameRun G i j)
def necessarilySame (𝒢 : Finset (Finset ℕ)) (i j : ℕ) : Bool :=
  decide (∀ G ∈ 𝒢, sameRun G i j)

def counts (𝒢 : Finset (Finset ℕ)) : Finset ℕ := 𝒢.image (fun G => 1 + G.card)

theorem same_pairwise_tables :
    (∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
      possiblySame controllerFamily i j = possiblySame inspectorFamily i j ∧
      necessarilySame controllerFamily i j = necessarilySame inspectorFamily i j) := by
  decide

theorem counts_differ : counts controllerFamily = {2} ∧ counts inspectorFamily = {2, 3} := by
  decide

theorem possiblySame_not_transitive :
    possiblySame controllerFamily 0 1 = true ∧ possiblySame controllerFamily 1 2 = true ∧
    possiblySame controllerFamily 0 2 = false := by decide

end Cascade.Histories.RunGrouping
