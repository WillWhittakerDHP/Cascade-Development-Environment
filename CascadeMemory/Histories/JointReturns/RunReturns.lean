import CascadeMemory.Histories.JointReturns.OrderedCuts

/-!
# When some joint run returns

For two transition systems, which need not be deterministic, and local words that agree on their shared
events: some joint run along a realizing word is at one joint present at two distinct prefixes iff some local
runs are each at one present at both of two ordered, distinct, consistent cuts (`run_return_iff`).  The
returning loop is the nonempty middle factor of the joint word, and of each local word the factor between the
two cuts, which can be empty for one part.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.OrderedCuts
open Cascade.Dynamics.Runs
open Dynamics.Bisimulation (LTS)

variable {X Y L : Type}

theorem run_return_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A] [DecidablePred B]
    {x x' : X} {y y' : Y} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj B u = proj A v) :
    (∃ w₁ w₂ w₃ z, Realizes A B (w₁ ++ (w₂ ++ w₃)) u v ∧ w₂ ≠ [] ∧ Run (sync S T A B) (x, y) w₁ z ∧
        Run (sync S T A B) z w₂ z ∧ Run (sync S T A B) z w₃ (x', y')) ↔
      ∃ c₁ c₂ : ℕ × ℕ, c₁ ≤ c₂ ∧ c₁ ≠ c₂ ∧ ConsistentCut A B u v c₁ ∧ ConsistentCut A B u v c₂ ∧
        (∃ a, Run S x (u.take c₁.1) a ∧ Run S a ((u.take c₂.1).drop c₁.1) a ∧ Run S a (u.drop c₂.1) x') ∧
        ∃ b, Run T y (v.take c₁.2) b ∧ Run T b ((v.take c₂.2).drop c₁.2) b ∧ Run T b (v.drop c₂.2) y' := by
  constructor
  · rintro ⟨w₁, w₂, w₃, ⟨a, b⟩, ⟨hw, rfl, rfl⟩, hne, r₁, r₂, r₃⟩
    rw [run_sync_iff] at r₁ r₂ r₃
    refine ⟨((proj A w₁).length, (proj B w₁).length),
      ((proj A (w₁ ++ w₂)).length, (proj B (w₁ ++ w₂)).length), ?_, ?_, ?_, ?_, ⟨a, ?_⟩, b, ?_⟩
    · simp [Prod.le_def, proj_append]
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      intro e
      simp only [proj_append, List.length_append, Prod.mk.injEq, left_eq_add, List.length_eq_zero_iff,
        proj_eq_nil_iff] at e
      exact (hw c (by simp [hc])).elim (e.1 c hc) (e.2 c hc)
    · refine consistent_of_passes A B (w := w₁ ++ (w₂ ++ w₃)) ⟨?_, ?_⟩ ⟨w₁.length, ?_, ?_, ?_⟩ <;>
        simp [proj_append]
    · refine consistent_of_passes A B (w := w₁ ++ (w₂ ++ w₃)) ⟨?_, ?_⟩ ⟨(w₁ ++ w₂).length, ?_, ?_, ?_⟩ <;>
        simp [proj_append, List.take_append, List.take_of_length_le]
    · simpa [proj_append, List.take_append, List.drop_append, List.drop_of_length_le] using
        ⟨r₁.1, r₂.1, r₃.1⟩
    · simpa [proj_append, List.take_append, List.drop_append, List.drop_of_length_le] using
        ⟨r₁.2, r₂.2, r₃.2⟩
  · rintro ⟨c₁, c₂, hle, hne, h₁, h₂, ⟨a, a₁, a₂, a₃⟩, b, b₁, b₂, b₃⟩
    obtain ⟨w, hw, p, q⟩ := realize_two_cuts A B hu hv
      (by rwa [shared_eq_proj_right A B hu, shared_eq_proj_left A B hv]) h₁ h₂ hle
    obtain ⟨k, l, hkl, hl, rfl, rfl⟩ := exists_cutAt_lt A B h₁.1 h₂.1 (lt_of_le_of_ne hle hne) p q
    have kA := proj_take_eq_A A B hw k
    have kB := proj_take_eq_B A B hw k
    have lA := proj_take_eq_A A B hw l
    have lB := proj_take_eq_B A B hw l
    have e₁ : w.take k ++ (w.take l).drop k = w.take l := by
      conv_rhs => rw [← List.take_append_drop k (w.take l), List.take_take, min_eq_left hkl.le]
    have e₂ : w.take k ++ ((w.take l).drop k ++ w.drop l) = w := by
      rw [← List.append_assoc, e₁, List.take_append_drop]
    have mid : ∀ (P : L → Prop) [DecidablePred P] {z : List L} {i j : ℕ}, i ≤ j → proj P w = z →
        proj P (w.take k) = z.take i → proj P (w.take l) = z.take j →
        proj P ((w.take l).drop k) = (z.take j).drop i ∧ proj P (w.drop l) = z.drop j := by
      intro P _ z i j hij hz hi hj'
      constructor
      · have h := congrArg (proj P) e₁
        rw [proj_append, hi, hj', ← List.take_append_drop i (z.take j), List.take_take, min_eq_left hij] at h
        exact List.append_cancel_left h
      · have h := congrArg (proj P) (List.take_append_drop l w)
        rw [proj_append, hj', hz] at h
        exact List.append_cancel_left (h.trans (List.take_append_drop j z).symm)
    obtain ⟨mA, sA⟩ := mid A hle.1 hw.2.1 kA lA
    obtain ⟨mB, sB⟩ := mid B hle.2 hw.2.2 kB lB
    refine ⟨w.take k, (w.take l).drop k, w.drop l, (a, b), by rwa [e₂], ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this; omega
    · exact (run_sync_iff S T A B).2 ⟨kA ▸ a₁, kB ▸ b₁⟩
    · exact (run_sync_iff S T A B).2 ⟨mA ▸ a₂, mB ▸ b₂⟩
    · exact (run_sync_iff S T A B).2 ⟨sA ▸ a₃, sB ▸ b₃⟩

end Cascade.Histories.JointReturns.OrderedCuts
