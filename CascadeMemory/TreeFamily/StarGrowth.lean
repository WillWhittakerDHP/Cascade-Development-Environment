import Cascade.TreeFamily
import Mathlib.Tactic.Ring

/-!
# Exponentially many assignments with messages of size two

The star with `n` leaves has `2 ^ n + 1` admissible assignments, while every message has two values and the bound on
compatibility evaluations is `4 * n`.
-/

set_option autoImplicit false

namespace Cascade.TreeFamily.Star

theorem msgs_leaves : ∀ n, (leaves n).msgs = List.replicate n (below, [0, 1])
  | 0 => rfl
  | n + 1 => by rw [leaves, Forest.msgs, msgs_leaves n]; rfl

theorem work_tree (n : ℕ) : (tree n).work = 4 * n := by
  change (leaves n).work [0, 1] = _
  induction n with
  | zero => rfl
  | succ n ih => simp only [leaves, Forest.work, ih, List.length_cons, List.length_nil]; ring

theorem length_joint_tree (n : ℕ) : (tree n).joint.length = 2 ^ n + 1 := by
  have h : ((leaves n).joint 0).length = 1 ∧ ((leaves n).joint 1).length = 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [Forest.joint] at ih
      simp [leaves, Forest.joint, Forest.all, Forest.check, below, List.filter_map, Function.comp_def, ih]
      ring
  simp [Tree.joint, tree, h]; ring

end Cascade.TreeFamily.Star
