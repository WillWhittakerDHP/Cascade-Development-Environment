import CascadeMemory.Histories.Time.SegmentedHistories
import Mathlib.Data.List.Range

/-!
# Histories in stages that meet at a key

Let `κ t v` be a key of the value `v` at the date `t`.  Stages from the dates `d i` to `d (i + 1)`, each a history of
its own, meet at the key if each ends at a value with the key at which the next begins.  The following are equivalent
(`stages_join_iff_repeat`):

* for all stages that meet at the key, from every formed value with the first key some history runs through all of them,
  with their operations in order and the key of every junction;
* every single history can be repeated from every formed value with the key of its start, with the same operations and
  the same key at the end.

The second holds if segments and steps lift along the key
(`exists_hist_of_lifts` in `ReadoutLifting.lean`), or if the key with the date is a simulation of the timed system
(`exists_hist_of_keySim` in `TimedWords.lean`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {T V O K : Type*} [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {κ : T → V → K}

theorem Hist.stop_formed {a c : T} {x y : V} (h : Hist D Ev a c x y) : D.Φ y := by
  induction h with
  | done _ _ hx => exact hx
  | seg _ _ _ _ _ ih => exact ih
  | evt _ _ _ ih => exact ih

theorem stages_join_iff_repeat :
    (∀ (d : ℕ → T) (u u' : ℕ → V) (w : ℕ → List (T × O)) (n : ℕ),
      (∀ i < n, (∃ h : Hist D Ev (d i) (d (i + 1)) (u i) (u' i), h.ops = w i) ∧
        κ (d (i + 1)) (u' i) = κ (d (i + 1)) (u (i + 1))) →
      ∀ x, D.Φ x → κ (d 0) x = κ (d 0) (u 0) →
        ∃ y, ∃ h : Hist D Ev (d 0) (d n) x y, h.ops = (List.range n).flatMap w ∧ κ (d n) y = κ (d n) (u n) ∧
          ∀ i ≤ n, ∃ v, h.Visits (d i) v ∧ κ (d i) v = κ (d i) (u i)) ↔
      ∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (x' : V), D.Φ x' → κ a x' = κ a x →
        ∃ y', ∃ h' : Hist D Ev a c x' y', h'.ops = h.ops ∧ κ c y' = κ c y := by
  constructor
  · intro H a c x y h x' hx' hk
    obtain ⟨y', h', h1, h2, -⟩ := H (fun i => i.casesOn a fun _ => c) (fun i => i.casesOn x fun _ => y) (fun _ => y)
      (fun _ => h.ops) 1 (fun i hi => by obtain rfl := Nat.lt_one_iff.1 hi; exact ⟨⟨h, rfl⟩, rfl⟩) x' hx' hk
    exact ⟨y', h', by simpa using h1, h2⟩
  · intro H d u u' w n h x hx hk
    induction n with
    | zero =>
      refine ⟨x, .done _ x hx, rfl, hk, fun i hi => ?_⟩
      obtain rfl := Nat.le_zero.1 hi
      exact ⟨x, ⟨rfl, rfl⟩, hk⟩
    | succ n ih =>
      obtain ⟨y, g, h1, h2, h3⟩ := ih fun i hi => h i (hi.trans n.lt_succ_self)
      obtain ⟨⟨r, hr⟩, hj⟩ := h n n.lt_succ_self
      obtain ⟨z, r', h4, h5⟩ := H _ _ _ _ r y g.stop_formed h2
      refine ⟨z, g.append r', ?_, h5.trans hj, fun i hi => ?_⟩
      · rw [Hist.ops_append, h1, h4, hr, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      · rcases Nat.le_succ_iff.1 hi with hi | rfl
        · obtain ⟨v, hv, e⟩ := h3 i hi
          exact ⟨v, (g.visits_append_iff r' _ _).2 (.inl hv), e⟩
        · exact ⟨z, (g.append r').visits_stop, h5.trans hj⟩

end Cascade.Histories.Time
