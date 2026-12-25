import Cascade.TreeFamily
import Mathlib.Order.Nat

/-!
# Questions about several nodes, one pass for each value

To find the values at one node that occur together with given values at others, restrict the local values of the others
and run the pass for one node (`Tree.mem_feasibleAt_condition`).  No run takes more compatibility evaluations than the
bound for the whole tree, so the joint field of two nodes costs at most the number of local values of one of them times
that bound (`Tree.conditionedCount_le`); for more nodes the factor is the number of combinations of values at all of
them but one.
-/

set_option autoImplicit false

namespace Cascade.TreeFamily

variable {α : Type}

theorem Forest.fits_updateIn (P : α → Bool) : ∀ (F : Forest α) (i : ℕ) (w : List ℕ) (a : α) (l : Labels α),
    (F.updateIn i w (List.filter P)).Fits a l ↔ F.Fits a l ∧ ∀ x ∈ valAt (a, l) (i :: w), P x = true
  | .nil, _, _, _, .nil => by simp [Forest.updateIn, Forest.Fits, valAt, Labels.nth]
  | .nil, _, _, _, .cons _ _ _ => by simp [Forest.updateIn, Forest.Fits]
  | .cons _ _ _ _, 0, [], _, .nil | .cons _ _ _ _, 0, _ :: _, _, .nil | .cons _ _ _ _, _ + 1, _, _, .nil => by
    simp [Forest.updateIn, Forest.Fits]
  | .cons c v k r, 0, [], a, .cons b kb rb => by
    simp [Forest.updateIn, Forest.Fits, valAt, Labels.nth]; tauto
  | .cons c v k r, 0, j :: w, a, .cons b kb rb => by
    have := fits_updateIn P k j w b kb
    simp only [Forest.updateIn, Forest.Fits, this, valAt, Labels.nth]; tauto
  | .cons c v k r, i + 1, w, a, .cons b kb rb => by
    have := fits_updateIn P r i w a rb
    simp only [Forest.updateIn, Forest.Fits, this, valAt, Labels.nth]; tauto

theorem Tree.fits_update (T : Tree α) (P : α → Bool) (w : List ℕ) (s : α × Labels α) :
    (T.update w (List.filter P)).Fits s ↔ T.Fits s ∧ ∀ x ∈ valAt s w, P x = true := by
  obtain _ | ⟨i, w⟩ := w
  · simp [Tree.Fits, Tree.update, valAt]; tauto
  · simp only [Tree.Fits, Tree.update, Forest.fits_updateIn, and_assoc]

theorem Tree.sub_update_isSome : ∀ (q : List ℕ) (T : Tree α) (w : List ℕ) (f : List α → List α),
    ((T.update w f).sub q).isSome = (T.sub q).isSome
  | [], _, _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | j :: q, T, i :: w, f => by
    simp only [Tree.update, Tree.sub]
    by_cases h : i = j
    · subst h
      rw [Forest.nth_updateIn_self]
      cases T.kids.nth i with
      | none => rfl
      | some e => exact sub_update_isSome q e.2 w f
    · rw [Forest.nth_updateIn_ne _ _ _ _ _ h]

theorem Forest.work_mono {pv pv' : List α} (h : pv'.length ≤ pv.length) (F : Forest α) : F.work pv' ≤ F.work pv := by
  rw [F.work_eq pv, F.work_eq pv']
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem Forest.work_updateIn_le (P : α → Bool) : ∀ (F : Forest α) (i : ℕ) (w : List ℕ) (pv : List α),
    (F.updateIn i w (List.filter P)).work pv ≤ F.work pv
  | .nil, _, _, _ => le_rfl
  | .cons c v k r, 0, [], pv => by
    have h := List.length_filter_le P v
    have := Forest.work_mono h k
    have := Nat.mul_le_mul_left pv.length h
    simp only [Forest.updateIn, Forest.work]; omega
  | .cons c v k r, 0, j :: w, pv => by
    have := work_updateIn_le P k j w v
    simp only [Forest.updateIn, Forest.work]; omega
  | .cons c v k r, i + 1, w, pv => by
    have := work_updateIn_le P r i w pv
    simp only [Forest.updateIn, Forest.work]; omega

theorem Tree.work_update_le (T : Tree α) (P : α → Bool) (w : List ℕ) : (T.update w (List.filter P)).work ≤ T.work := by
  obtain _ | ⟨i, w⟩ := w
  · exact Forest.work_mono (List.length_filter_le _ _) _
  · exact Forest.work_updateIn_le P _ i w _

variable [DecidableEq α]

/-- The tree with one value kept at each of the listed nodes. -/
def Tree.condition (T : Tree α) : List (List ℕ × α) → Tree α
  | [] => T
  | e :: es => (T.condition es).update e.1 (List.filter (· = e.2))

theorem Tree.mem_feasibleAt_condition (T : Tree α) {es : List (List ℕ × α)} (he : ∀ e ∈ es, (T.sub e.1).isSome)
    {q : List ℕ} (hq : (T.sub q).isSome) (b : α) :
    b ∈ (T.condition es).feasibleAt q ↔ ∃ s, T.Fits s ∧ (∀ e ∈ es, valAt s e.1 = some e.2) ∧ valAt s q = some b := by
  have sub : ((T.condition es).sub q).isSome := by
    clear he
    induction es with
    | nil => exact hq
    | cons e es ih => rwa [Tree.condition, Tree.sub_update_isSome]
  have fits s : (T.condition es).Fits s ↔ T.Fits s ∧ ∀ e ∈ es, valAt s e.1 = some e.2 := by
    clear sub
    induction es with
    | nil => simp [Tree.condition]
    | cons e es ih =>
      rw [List.forall_mem_cons] at he
      rw [Tree.condition, Tree.fits_update, ih he.2, List.forall_mem_cons, and_assoc, and_comm (a := valAt s e.1 = _)]
      refine and_congr_right fun hs => and_congr_right fun _ => ?_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (valAt_isSome e.1 T s hs he.1)
      simp [hx]
  simp only [Tree.mem_feasibleAt _ sub, fits, and_assoc]

theorem Tree.conditionedCount_le (T : Tree α) (q : List ℕ) (runs : List (List (List ℕ × α))) :
    (runs.map fun es => ((T.condition es).feasibleAtCount q).2).sum ≤ runs.length * T.work := by
  have h es : (T.condition es).work ≤ T.work := by
    induction es with
    | nil => exact le_rfl
    | cons e es ih => exact (Tree.work_update_le _ _ _).trans ih
  induction runs with
  | nil => simp
  | cons es runs ih =>
    have := (Tree.feasibleAtCount_snd_le (T.condition es) q).trans (h es)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end Cascade.TreeFamily
