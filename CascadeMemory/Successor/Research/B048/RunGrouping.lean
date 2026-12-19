import Mathlib

/-!
# B048 · Which observations belong to one run?

Runs are maximal blocks of consecutive `on` slots in a finite on/off history over slots
`1 … 13`. Ordered observations `t₁ < … < tₖ`, all `on`. A history determines its *gap set*:
the indices `i` (`1 ≤ i < k`) such that some slot strictly between `tᵢ` and `tᵢ₊₁` is off.
Two observations lie in one run iff no gap between them is in the gap set, and the number of
runs met by at least one observation is `1 + |gap set|`.

Checked here by `decide`:
* the controller scenario (two 5-slot runs separated by one off slot, unknown whole offset,
  observations 4, 7, 10) admits exactly the gap sets `{1}` and `{2}`;
* withdrawing the controller and keeping only "first and last in different runs" admits
  `{1}`, `{2}` and `{1,2}`;
* both families give the same table of possible and of necessary co-membership,
  but different sets of possible counts (`{2}` versus `{2,3}`).
-/

namespace B048.RunGrouping

/-- A history: which of the slots `0 … 13` are on (slot 0 and slots past 13 are off). -/
abbrev History := ℕ → Bool

/-- Gap `i` (between observation `i` and `i+1`, 0-indexed) is interrupted in `h`. -/
def interrupted (h : History) (obs : List ℕ) (i : ℕ) : Bool :=
  let lo := obs.getD i 0
  let hi := obs.getD (i + 1) 0
  (List.range' (lo + 1) (hi - lo - 1)).any (fun t => !h t)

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

/-- Each of these gap sets is realized by some on/off history agreeing with the observations
(so the family is exactly what the weakened evidence leaves): two runs split at gap 0 or 1,
or three runs. -/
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

/-- The pairwise tables agree … -/
theorem same_pairwise_tables :
    (∀ i ∈ Finset.range 3, ∀ j ∈ Finset.range 3,
      possiblySame controllerFamily i j = possiblySame inspectorFamily i j ∧
      necessarilySame controllerFamily i j = necessarilySame inspectorFamily i j) := by
  decide

/-- … the count does not. -/
theorem counts_differ : counts controllerFamily = {2} ∧ counts inspectorFamily = {2, 3} := by
  decide

/-- "Could belong to the same run" is not transitive: 0~1 and 1~2 are possible, 0~2 is not. -/
theorem possiblySame_not_transitive :
    possiblySame controllerFamily 0 1 = true ∧ possiblySame controllerFamily 1 2 = true ∧
    possiblySame controllerFamily 0 2 = false := by decide

end B048.RunGrouping
