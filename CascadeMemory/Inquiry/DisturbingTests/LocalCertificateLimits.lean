import Mathlib
import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Gentle (U V admitted)
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree (Answers LocallyCertified UsesOnly run)


/-!
# Local certificates do not give a terminating inquiry

A target can be locally constant at the true law although no terminating inquiry answers it.

* `eq_locallyCertified` / `eq_no_tree`: with `Θ = D = ℕ` and the equality test, the identity
  is locally certified at every law (one reading suffices at each), yet no terminating inquiry
  answers it. So the converse of `Tree.locallyCertified_of_answers` fails without further
  hypotheses; compactness of the joint record is one that suffices (`Tree.findsCells_of_isCompact`).
* `gentle_U_certified_at_half`: in the gentle family itself, `U` is locally constant at the
  law `θ = 1/2` (one gentle reading at `1/4` fixes it), although no gentle inquiry answers `U` on `[0,1]`
  (`Gentle.U_not_answerable`).
-/

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.LocalCertificates

universe u v w x

/-- The equality test: reading `d` on law `θ` says whether `θ = d`. -/
def eqTest (θ d : ℕ) : Bool := decide (θ = d)

/-- The disturbances asked along the all-`false` branch. -/
def offPath {Ans : Type} : Tree ℕ Bool Ans → List ℕ
  | .done _ => []
  | .ask d k => d :: offPath (k false)

/-- The answer at the end of the all-`false` branch. -/
def offAns {Ans : Type} : Tree ℕ Bool Ans → Ans
  | .done a => a
  | .ask _ k => offAns (k false)

theorem run_off {Ans : Type} :
    ∀ (T : Tree ℕ Bool Ans) (θ : ℕ), θ ∉ offPath T → run eqTest T θ = offAns T
  | .done _, _, _ => rfl
  | .ask d k, θ, h => by
      simp only [offPath, List.mem_cons, not_or] at h
      have hr : eqTest θ d = «false» := by simp [eqTest, h.1]
      simp only [run, offAns, hr]
      exact run_off (k false) θ h.2

theorem eq_locallyCertified :
    LocallyCertified eqTest Set.univ Set.univ (fun θ : ℕ => θ) := by
  intro θ _
  refine ⟨{θ}, by simp, θ, fun θ' _ h => ?_⟩
  have := h θ (by simp)
  simpa [eqTest] using this

theorem eq_no_tree :
    ¬ ∃ T : Tree ℕ Bool ℕ, UsesOnly Set.univ T ∧ Answers eqTest Set.univ (fun θ => θ) T := by
  rintro ⟨T, -, hT⟩
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (offPath T).toFinset
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a (offPath T).toFinset)
  have hb1 : b ≠ a := fun h => hb (by simp [h])
  have hb2 : b ∉ offPath T := fun h => hb (by simp [h])
  have ha2 : a ∉ offPath T := fun h => ha (by simp [h])
  have e1 := hT a trivial
  have e2 := hT b trivial
  rw [run_off T a ha2] at e1
  rw [run_off T b hb2] at e2
  exact hb1 (e2.symm.trans e1)

theorem locallyCertified_not_tree :
    ∃ (r : ℕ → ℕ → Bool) (q : ℕ → ℕ), LocallyCertified r Set.univ Set.univ q ∧
      ¬ ∃ T : Tree ℕ Bool ℕ, UsesOnly Set.univ T ∧ Answers r Set.univ q T :=
  ⟨eqTest, fun θ => θ, eq_locallyCertified, eq_no_tree⟩

/-! ## The gentle family: local constancy at a true law without a finishing inquiry -/

theorem gentle_U_certified_at_half :
    ∀ θ' ∈ admitted, V θ' (1/4) = V (1/2) (1/4) → U θ' = U (1/2) := by
  intro θ' hθ' h
  unfold V at h
  unfold U V
  rw [max_eq_right (show (1/4 : ℝ) - 1 ≤ 0 by norm_num),
    max_eq_left (show (0 : ℝ) ≤ 1/2 - 1/4 by norm_num)] at h
  have h1 : max (θ' - 1/4) 0 = 1/4 := by linarith
  have hθ : θ' = 1/2 := by
    rcases le_total (θ' - 1/4) 0 with h2 | h2
    · rw [max_eq_right h2] at h1; norm_num at h1
    · rw [max_eq_left h2] at h1; linarith
  rw [hθ]

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.LocalCertificates
