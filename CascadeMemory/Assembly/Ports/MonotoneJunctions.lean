import CascadeMemory.Assembly.Ports.MonotoneRelations
import CascadeMemory.Feedback.ResponseWarrants.Loops

/-!
# A closed junction of monotone members

Each member has one terminal and stores nothing; at the shared value `v` it draws the flow `g k v`, and the flows sum to
zero.  If the laws are nondecreasing, one strictly, their sum is continuous, and each member draws nothing at its
reference `r k`, the junction has exactly one state, and its value lies between two of the references
(`existsUnique_junction`).  A further nondecreasing branch that draws a nonnegative flow at the old value does not raise
the value (`junction_value_le`); one that draws a negative flow there can (`junction_value_raised`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ} {k₀ : κ}

theorem existsUnique_junction (hg : ∀ k, Monotone (g k)) (h₀ : StrictMono (g k₀)) (hc : Continuous fun v => ∑ k, g k v)
    {r : κ → ℝ} (hr : ∀ k, g k (r k) = 0) :
    ∃ m, Junction {p | p.2 = 0} (fun k => {p | p.2 = g k p.1}) = {m} ∧ ∃ i j, r i ≤ m.1 ∧ m.1 ≤ r j := by
  have : Nonempty κ := ⟨k₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_min r
  obtain ⟨j, hj⟩ := Finite.exists_max r
  obtain ⟨⟨v, hv, huniq⟩, hb⟩ := Feedback.ResponseWarrants.Loops.existsUnique_zero_of_signs hc
    (fun a b h => Finset.sum_lt_sum (fun k _ => hg k h.le) ⟨k₀, Finset.mem_univ _, h₀ h⟩)
    (Finset.sum_nonpos fun k _ => (hg k (hi k)).trans_eq (hr k))
    (Finset.sum_nonneg fun k _ => (hr k).symm.trans_le (hg k (hj k)))
  refine ⟨(v, fun k => g k v), Set.ext fun ⟨x, q⟩ => ⟨fun ⟨h, hq⟩ => ?_, ?_⟩, i, j, hb v hv⟩
  · obtain rfl : q = fun k => g k x := funext hq
    obtain rfl := huniq x h
    rfl
  · rintro ⟨⟩
    exact ⟨hv, fun _ => rfl⟩

theorem junction_value_le (hg : ∀ k, Monotone (g k)) (h₀ : StrictMono (g k₀)) {f : ℝ → ℝ} (hf : Monotone f) {v v' : ℝ}
    (hv : ∑ k, g k v = 0) (hfv : 0 ≤ f v) (hv' : f v' + ∑ k, g k v' = 0) : v' ≤ v := by
  refine value_le_of_draw_more (m := (v, fun k => g k v)) (m' := (v', fun k => g k v')) (W' := {p | p.2 = -f p.1})
    (S' := fun k => {p | p.2 = g k p.1}) ⟨eq_neg_of_add_eq_zero_right hv', fun _ => rfl⟩ ?_ ?_ (.inr ⟨k₀, ?_⟩)
  · exact fun q hq h => (show q.2 = -f q.1 from hq).trans_le
      ((neg_nonpos.2 (hfv.trans (hf h.le))).trans_eq hv.symm)
  · exact fun k q hq h => (hg k h.le).trans_eq hq.symm
  · exact fun q hq h e => (h₀ h).ne (e.symm.trans hq)

theorem junction_value_raised :
    let g : Unit → ℝ → ℝ := fun _ v => v
    let f : ℝ → ℝ := fun v => v - 2
    StrictMono (g ()) ∧ Monotone f ∧ ∑ k, g k 0 = 0 ∧ f 0 < 0 ∧ f 1 + ∑ k, g k 1 = 0 :=
  ⟨strictMono_id, fun _ _ h => sub_le_sub_right h 2, by simp, by norm_num, by norm_num⟩

end Cascade.Assembly.Ports
