import Cascade.Language.ImplicationTable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The running cost of the implication procedure

`IntervalSpec.implicationCost` counts the steps of `IntervalSpec.implicationVerdict`, a step being a visit to a list
cell or to a node of a formula: it adds to the link examinations of `IntervalSpec.implicationWork` the membership tests
and copying inside them, the searches of the known and open tuples, the class tests, the construction of the upper
tables and the evaluations on them, with their passage through the domains.  It is at least that work
(`implicationWork_le_cost`).  For fixed bounds on the occurrences in the question, on the known tuples of a symbol and
on the steps of the evaluations (`Formula.evalCost`, which depends on the question and the domains alone), it is at most
cubic in the number of implications and linear in the number of open tuples (`implicationCost_le`).
-/

set_option autoImplicit false

namespace Cascade.Language

namespace Reach
variable {α : Type} [DecidableEq α]

/-- Cells visited by one pass, at most: for each link the current list is searched twice and, to add the target, copied
once.  The copy is charged whether or not the target is added. -/
def passCost : List (α × α) → List α → ℕ
  | [], _ => 0
  | p :: L, S => 3 * (S.length + 1) + passCost L (if p.1 ∈ S ∧ p.2 ∉ S then S ++ [p.2] else S)

/-- Cells visited by `run`: its passes and, after each, the two lengths compared to decide whether to stop. -/
def runCost (L : List (α × α)) : ℕ → List α → ℕ
  | 0, _ => 0
  | n + 1, S => passCost L S + (S.length + 1) + ((pass L S).length + 1) +
      if (pass L S).length = S.length then 0 else runCost L n (pass L S)

/-- Cells visited by `reach`. -/
def reachCost (L : List (α × α)) (S : List α) : ℕ := runCost L (L.length + 1) S

theorem length_le_pass (L : List (α × α)) (S : List α) : S.length ≤ (pass L S).length := by
  obtain ⟨e, he, -⟩ := pass_spec L S; simp [he]

theorem passCost_le : ∀ (L : List (α × α)) (S : List α),
    passCost L S ≤ L.length * (3 * ((pass L S).length + 1))
  | [], _ => by simp [passCost]
  | p :: L, S => by
    have h := passCost_le L (if p.1 ∈ S ∧ p.2 ∉ S then S ++ [p.2] else S)
    have h' := length_le_pass (p :: L) S
    rw [← pass_cons] at h
    simp only [passCost, List.length_cons, Nat.add_mul L.length, Nat.one_mul]
    omega

theorem runCost_le (L : List (α × α)) : ∀ (n : ℕ) (S : List α),
    runCost L n S ≤ n * ((3 * L.length + 2) * ((run L n S).1.length + 1))
  | 0, _ => by simp [runCost]
  | n + 1, S => by
    have h := passCost_le L S
    have hl := length_le_pass L S
    have key : ∀ N, (pass L S).length ≤ N →
        passCost L S + (S.length + 1) + ((pass L S).length + 1) ≤ (3 * L.length + 2) * (N + 1) := fun N hN => by
      have : L.length * (3 * ((pass L S).length + 1)) ≤ L.length * (3 * (N + 1)) := by gcongr
      have e : (3 * L.length + 2) * (N + 1) = L.length * (3 * (N + 1)) + 2 * (N + 1) := by ring
      omega
    simp only [runCost, run]
    split
    · rename_i e
      exact (Nat.add_zero _).trans_le ((key _ e.le).trans (Nat.le_mul_of_pos_left _ n.succ_pos))
    · obtain ⟨e, he, -⟩ := run_spec L n (pass L S)
      have := key (run L n (pass L S)).1.length (by simp [he])
      have := runCost_le L n (pass L S)
      dsimp only
      rw [Nat.succ_mul]
      omega

theorem reachCost_le {L : List (α × α)} {S : List α} {k s : ℕ} (hL : L.length = k) (hS : S.length ≤ s) :
    reachCost L S ≤ (k + 1) * ((3 * k + 2) * (s + k + 1)) := by
  subst hL
  refine (runCost_le L _ S).trans ?_
  have := reach_length_le L S
  simp only [reach] at this
  gcongr
  omega

theorem passes_mul_le_cost (L : List (α × α)) (S : List α) : L.length * passes L S ≤ reachCost L S := by
  have hp : ∀ (L : List (α × α)) (S : List α), L.length ≤ passCost L S := fun L => by
    induction L with
    | nil => simp
    | cons p L ih =>
      intro S
      have := ih (if p.1 ∈ S ∧ p.2 ∉ S then S ++ [p.2] else S)
      simp only [passCost, List.length_cons]
      omega
  have : ∀ n S, L.length * (run L n S).2 ≤ runCost L n S := fun n => by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      intro S
      have := hp L S
      have := ih (pass L S)
      simp only [run, runCost]
      split <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  exact this _ S

end Reach

variable {σ : Signature}

/-- The cost of evaluating a formula over the domains of `T`, with no early stop, when an atom of the symbol `r` costs
`w r`: one step for each visit to a node of another kind, equality atoms included, and one for each element of a domain
that a quantifier runs through.  At `w = 1` it is the number of these steps with atoms counted as one, and depends
on `T` through the sizes of its domains only. -/
def Formula.evalCost (T : Table σ) (w : σ.rel → ℕ) : Formula σ → ℕ
  | .tt | .ff | .eq _ _ => 1
  | .not φ => φ.evalCost T w + 1
  | .and φ ψ | .or φ ψ => φ.evalCost T w + ψ.evalCost T w + 1
  | .rel r _ => w r
  | .ex _ s φ | .all _ s φ => (T.dom s).length * (φ.evalCost T w + 1) + 1

theorem Formula.evalCost_le (T : Table σ) {w : σ.rel → ℕ} {W : ℕ} (hW : 1 ≤ W) (hw : ∀ r, w r ≤ W) :
    ∀ φ : Formula σ, φ.evalCost T w ≤ φ.evalCost T (fun _ => 1) * W
  | .tt | .ff | .eq _ _ => by simpa [Formula.evalCost] using hW
  | .not φ => by
    simpa only [Formula.evalCost, Nat.add_mul, Nat.one_mul] using add_le_add (φ.evalCost_le T hW hw) hW
  | .and φ ψ | .or φ ψ => by
    simpa only [Formula.evalCost, Nat.add_mul, Nat.one_mul] using
      add_le_add (add_le_add (φ.evalCost_le T hW hw) (ψ.evalCost_le T hW hw)) hW
  | .rel r _ => by simpa [Formula.evalCost] using hw r
  | .ex _ s φ | .all _ s φ => by
    simpa only [Formula.evalCost, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using
      add_le_add (Nat.mul_le_mul_left (T.dom s).length (add_le_add (φ.evalCost_le T hW hw) hW)) hW

namespace IntervalSpec
variable [DecidableEq σ.rel] (V : IntervalSpec σ) (K : List (Implication σ ℕ))

/-- Cells visited by the search `loB`. -/
def loCost (t : σ.rel × List ℕ) : ℕ := (V.known.holds t.1).length + 1

/-- Cells visited by the search `upB`. -/
def upCost (t : σ.rel × List ℕ) : ℕ := V.loCost t + V.openTuples.length + 1

/-- The cost of one atom of `r` in the evaluation of the condition `φ`: finding its orientation, building the row of `r`
in the upper table and searching that row.  The open or forced tuples are run through once to select those of `r`;
joining the known row to the selected tuples visits each cell of the joined row once; at a rising symbol each of these
cells is then tested against the excluded tuples. -/
def rowCost (φ : Formula σ) (r : σ.rel) : ℕ :=
  (rising K φ).length + 1 +
    (if orient K φ r then
      V.openTuples.length + ((V.withOpen V.openTuples).holds r).length * ((V.excluded K).length + 2)
    else (V.forced K).length + ((V.upperTable K (orient K φ)).holds r).length) +
      ((V.upperTable K (orient K φ)).holds r).length + 1

/-- The cost of one answer condition: its rising symbols, its class test and its evaluation. -/
def conditionCost (φ : Formula σ) : ℕ :=
  Reach.reachCost (symLinks K) (φ.occ true) + (φ.occ false).length * ((rising K φ).length + 1) +
    φ.evalCost V.known (V.rowCost K φ)

/-- The cost of `implicationVerdict` in steps, a step being a visit to a list cell or to a node of a
formula, once the constraints are read as implications.  The forced, excluded and rising lists are computed once and
kept; a row of an upper table is built anew for each atom evaluated; searches run to the end of their list and
evaluations do not stop early.  Comparing two tuples, or evaluating the terms of one
atom, counts as part of one step.  Listing the links, premises and conclusions of `K` and the occurrences in the
conditions, a fixed number of traversals of `K` and of the question, is not counted. -/
def implicationCost (q : Question σ) : ℕ :=
  match V.implications with
  | none => 0
  | some K =>
    (K.map fun i => V.loCost i.prem + V.upCost i.concl).sum +
      Reach.reachCost (links K) (V.knownPremises K) + Reach.reachCost (backLinks K) (V.impossibleConclusions K) +
      ((V.forced K).map V.upCost).sum +
      (V.conditionCost K q.yesCond + V.conditionCost K q.noCond + V.conditionCost K q.inapCond)

theorem implicationWork_le_cost (q : Question σ) : V.implicationWork q ≤ V.implicationCost q := by
  cases hK : V.implications with
  | none => simp [implicationWork, hK]
  | some K =>
    have h1 := Reach.passes_mul_le_cost (links K) (V.knownPremises K)
    have h2 := Reach.passes_mul_le_cost (backLinks K) (V.impossibleConclusions K)
    have h3 φ := Reach.passes_mul_le_cost (symLinks K) (Formula.occ true φ)
    have h4 : (V.forced K).length ≤ ((V.forced K).map V.upCost).sum := by
      simpa using List.card_nsmul_le_sum ((V.forced K).map V.upCost) 1
        (List.forall_mem_map.2 fun t _ => Nat.le_add_left 1 _)
    have hy := h3 q.yesCond; have hn := h3 q.noCond; have hi := h3 q.inapCond
    simp only [links, backLinks, symLinks, List.length_map] at h1 h2 hy hn hi
    simp only [implicationWork, implicationCost, hK, links, backLinks, symLinks, conditionCost, Nat.mul_add]
    omega

variable {V K} {m a : ℕ}

theorem forced_length_le : (V.forced K).length ≤ 2 * K.length := by
  have := Reach.reach_length_le (links K) (V.knownPremises K)
  have := List.length_filter_le V.loB (K.map (·.prem))
  simp only [forced, links, knownPremises, List.length_map] at *
  omega

theorem excluded_length_le : (V.excluded K).length ≤ 2 * K.length := by
  have := Reach.reach_length_le (backLinks K) (V.impossibleConclusions K)
  have := List.length_filter_le (fun t => !V.upB t) (K.map (·.concl))
  simp only [excluded, backLinks, impossibleConclusions, List.length_map] at *
  omega

theorem conditionCost_le (hm : ∀ r, (V.known.holds r).length ≤ m) {φ : Formula σ} (ha : ∀ b, (φ.occ b).length ≤ a) :
    V.conditionCost K φ ≤ (K.length + 1) * ((3 * K.length + 2) * (a + K.length + 1)) + a * (a + K.length + 1) +
      φ.evalCost V.known (fun _ => 1) *
        (a + 7 * K.length + (m + V.openTuples.length) * (2 * K.length + 4) + 2) := by
  have hr : (rising K φ).length ≤ a + K.length := by
    have := Reach.reach_length_le (symLinks K) (φ.occ true)
    have := ha true
    simp only [rising, symLinks, List.length_map] at *
    omega
  refine add_le_add (add_le_add (Reach.reachCost_le (by simp [symLinks]) (ha true)) ?_)
    (Formula.evalCost_le _ (by omega) (fun r => ?_) φ)
  · exact Nat.mul_le_mul (ha false) (by omega)
  have hf := forced_length_le (V := V) (K := K)
  have hw : ((V.withOpen V.openTuples).holds r).length ≤ m + V.openTuples.length := by
    have := List.length_filter_le (fun p => p.1 == r) V.openTuples
    have := hm r
    simp only [withOpen, List.length_append, List.length_map]
    omega
  have hx : ((V.withOpen V.openTuples).holds r).length * ((V.excluded K).length + 2) ≤
      (m + V.openTuples.length) * (2 * K.length + 2) :=
    Nat.mul_le_mul hw (by have := excluded_length_le (V := V) (K := K); omega)
  have e : (m + V.openTuples.length) * (2 * K.length + 4) =
      (m + V.openTuples.length) * (2 * K.length + 2) + 2 * (m + V.openTuples.length) := by ring
  have hu : ((V.upperTable K (orient K φ)).holds r).length ≤
      if orient K φ r then m + V.openTuples.length else m + 2 * K.length := by
    have h1 := List.length_filter_le (fun es => !decide ((r, es) ∈ V.excluded K)) ((V.withOpen V.openTuples).holds r)
    have h2 := List.length_filter_le (fun t => t.1 == r) (V.forced K)
    have := hm r
    cases h : orient K φ r <;>
      simp only [upperTable, h, cond_true, cond_false, List.length_append, List.length_map, if_true, if_false,
        Bool.false_eq_true] <;> omega
  unfold rowCost
  split at hu <;> rename_i h <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> omega

theorem implicationCost_le {q : Question σ} (hK : V.implications = some K)
    (hm : ∀ r, (V.known.holds r).length ≤ m)
    (ha : ∀ φ ∈ [q.yesCond, q.noCond, q.inapCond], ∀ b, (φ.occ b).length ≤ a) :
    V.implicationCost q ≤ 4 * K.length * (m + V.openTuples.length + 2) +
      2 * ((K.length + 1) * ((3 * K.length + 2) * (2 * K.length + 1))) +
      3 * ((K.length + 1) * ((3 * K.length + 2) * (a + K.length + 1)) + a * (a + K.length + 1)) +
      (([q.yesCond, q.noCond, q.inapCond].map (Formula.evalCost V.known fun _ => 1)).sum) *
        (a + 7 * K.length + (m + V.openTuples.length) * (2 * K.length + 4) + 2) := by
  have hup t : V.upCost t ≤ m + V.openTuples.length + 2 := by have := hm t.1; simp only [upCost, loCost]; omega
  have h1 : (K.map fun i => V.loCost i.prem + V.upCost i.concl).sum ≤
      K.length * (2 * (m + V.openTuples.length + 2)) := by
    refine (List.sum_le_card_nsmul _ (2 * (m + V.openTuples.length + 2)) ?_).trans_eq (by simp)
    simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    have := hup i.concl; have := hm i.prem.1
    simp only [loCost]; omega
  have h2 : ((V.forced K).map V.upCost).sum ≤ 2 * K.length * (m + V.openTuples.length + 2) := by
    refine (List.sum_le_card_nsmul _ (m + V.openTuples.length + 2) ?_).trans ?_
    · simp only [List.mem_map]
      rintro _ ⟨t, -, rfl⟩
      exact hup t
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ forced_length_le
  have h3 : Reach.reachCost (links K) (V.knownPremises K) ≤ _ := Reach.reachCost_le (k := K.length) (s := K.length)
    (by simp [links]) ((List.length_filter_le _ _).trans_eq (by simp))
  have h4 : Reach.reachCost (backLinks K) (V.impossibleConclusions K) ≤ _ := Reach.reachCost_le (k := K.length)
    (s := K.length) (by simp [backLinks]) ((List.length_filter_le _ _).trans_eq (by simp))
  have hy := conditionCost_le (K := K) hm (ha q.yesCond (by simp))
  have hn := conditionCost_le (K := K) hm (ha q.noCond (by simp))
  have hi := conditionCost_le (K := K) hm (ha q.inapCond (by simp))
  simp only [implicationCost, hK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_mul _ _ (_ + 2),
    Nat.zero_mul, ← Nat.two_mul K.length] at *
  have e : K.length * (2 * (m + V.openTuples.length + 2)) + 2 * K.length * (m + V.openTuples.length + 2) =
    4 * K.length * (m + V.openTuples.length + 2) := by ring
  omega

end IntervalSpec

end Cascade.Language
