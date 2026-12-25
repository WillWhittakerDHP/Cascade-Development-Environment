import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# Reinstating a withdrawn report at its former price

There are finitely many reports.  A state holds each report's current price and its former one, which a withdrawal
keeps.  When reports can also be overwritten, two states show the same field after every sequence of revisions exactly
when, for each report, both their current and their former prices are interchangeable (`Field.revisions_iff`).
When reports are only withdrawn and reinstated, starting from withdrawn sets `Z` and `Z'`, two price lists agree for
good exactly when their fields agree with `(Z ∪ U) \ V` and `(Z' ∪ U) \ V` withdrawn, for all `U` and `V`: when
`Z = Z'`, with every set of reports withdrawn (`Field.toggles_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing
open Finset Function

/-- Give a report a new price, withdraw it, or reinstate it at its former price. -/
inductive Revision (ι : Type*)
  | overwrite (i : ι) (v : ℕ∞)
  | withdraw (i : ι)
  | reinstate (i : ι)

variable {ι E α : Type*} [DecidableEq ι]

/-- The effect of a revision on the current and the former prices. -/
def Revision.act (s : (ι → ℕ∞) × (ι → ℕ∞)) : Revision ι → (ι → ℕ∞) × (ι → ℕ∞)
  | overwrite i v => (update s.1 i v, update s.2 i v)
  | withdraw i => (update s.1 i 0, s.2)
  | reinstate i => (update s.1 i (s.2 i), s.2)

theorem Field.revisions_iff [Fintype ι] (P : Repricing.Field ι E α) (s s' : (ι → ℕ∞) × (ι → ℕ∞)) :
    (∀ l : List (Revision ι), P.F (l.foldl Revision.act s).1 = P.F (l.foldl Revision.act s').1) ↔
      ∀ i, P.Equiv i (s.1 i) (s'.1 i) ∧ P.Equiv i (s.2 i) (s'.2 i) := by
  constructor
  · intro h i
    have key (t t' : (ι → ℕ∞) × (ι → ℕ∞))
        (h : ∀ l : List (Revision ι), P.F (l.foldl Revision.act t).1 = P.F (l.foldl Revision.act t').1) :
        P.Equiv i (t.1 i) (t'.1 i) := by
      intro v
      have run (js : List ι) (t : (ι → ℕ∞) × (ι → ℕ∞)) :
          ((js.map fun j => .overwrite j (v j)).foldl Revision.act t).1 = fun j => if j ∈ js then v j else t.1 j := by
        induction js generalizing t with
        | nil => simp
        | cons j js ih => funext k; by_cases h1 : k ∈ js <;> by_cases h2 : k = j <;> simp_all [Revision.act]
      have := h ((univ.erase i).toList.map fun j => .overwrite j (v j))
      simp only [run] at this
      convert this using 2 <;> funext j <;> by_cases hj : j = i <;> simp [hj]
    refine ⟨key s s' h, ?_⟩
    have := key _ _ fun l => h (.reinstate i :: l)
    simpa [Revision.act] using this
  · intro h l
    induction l generalizing s s' with
    | nil => exact P.F_eq_of_forall_equiv fun i => (h i).1
    | cons r l ih =>
      refine ih _ _ fun j => ?_
      cases r with | _ i => by_cases hj : j = i <;> [subst hj; skip] <;> simp_all [Revision.act, Field.Equiv]

/-- Withdraw (`false`) or reinstate (`true`) a report, by its effect on the set of withdrawn reports. -/
def toggle (Z : Finset ι) (x : ι × Bool) : Finset ι := if x.2 then Z.erase x.1 else insert x.1 Z

theorem act_toggle (r : ι → ℕ∞) (Z : Finset ι) (x : ι × Bool) :
    (if x.2 then Revision.reinstate x.1 else .withdraw x.1).act (Z.piecewise (0 : ι → ℕ∞) r, r) =
      ((toggle Z x).piecewise (0 : ι → ℕ∞) r, r) := by
  obtain ⟨i, _ | _⟩ := x <;> refine Prod.ext (funext fun j => ?_) rfl <;>
    by_cases hj : j = i <;> simp [Revision.act, toggle, Finset.piecewise, hj]

theorem Field.toggles_iff (P : Repricing.Field ι E α) (r r' : ι → ℕ∞) (Z Z' : Finset ι) :
    (∀ l : List (ι × Bool),
        P.F ((l.foldl toggle Z).piecewise 0 r) = P.F ((l.foldl toggle Z').piecewise 0 r')) ↔
      ∀ U V, P.F (((Z ∪ U) \ V).piecewise 0 r) = P.F (((Z' ∪ U) \ V).piecewise 0 r') := by
  constructor
  · intro h U V
    have run (b : Bool) (js : List ι) (Z : Finset ι) :
        (js.map (·, b)).foldl toggle Z = if b then Z \ js.toFinset else Z ∪ js.toFinset := by
      induction js generalizing Z with
      | nil => simp
      | cons j js ih => cases b <;> ext k <;> grind [toggle, List.mem_toFinset]
    have e (Z : Finset ι) : (U.toList.map (·, false) ++ V.toList.map (·, true)).foldl toggle Z = (Z ∪ U) \ V := by
      simp [run]
    rw [← e, ← e]; exact h _
  · intro h l
    have : ∃ U V, ∀ Z : Finset ι, l.foldl toggle Z = (Z ∪ U) \ V := by
      induction l using List.reverseRecOn with
      | nil => exact ⟨∅, ∅, by simp⟩
      | append_singleton l x ih =>
        obtain ⟨U, V, ih⟩ := ih
        obtain ⟨i, _ | _⟩ := x
        · exact ⟨insert i U, V.erase i, fun Z => by ext k; simp [ih, toggle]; tauto⟩
        · exact ⟨U, insert i V, fun Z => by ext k; simp [ih, toggle]; tauto⟩
    obtain ⟨U, V, hl⟩ := this
    rw [hl, hl]; exact h U V

end Cascade.Answer.Field.Repricing
