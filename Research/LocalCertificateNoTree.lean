import Mathlib

/-!
# Local certificates do not give a terminating inquiry (B044 critic-1)

Review of card c5pnem75 §5, first bullet ("whether it can finish is whether the target is
locally constant at the true law"). The definitions `Tree`, `run`, `UsesOnly`, `Answers`,
`LocallyCertified` are verbatim copies of `BoundedDisturbance.Tree.*` at
exp:7bc89c2027a84264785a51cd9a9e8f95c77282ba (Research/BoundedDisturbance.lean), and
`V`, `U`, `admitted` of `BoundedDisturbance.Gentle`.

* `eq_locallyCertified` / `eq_no_tree`: with `Θ = D = ℕ` and the equality test, the identity
  is locally certified at every law (one reading suffices at each), yet no terminating inquiry
  answers it. The converse of `Tree.locallyCertified_of_answers` fails without further
  hypotheses (kngy96wj's compactness is one such).
* `gentle_U_certified_at_half`: in the gentle family itself, `U` is locally constant at the
  law `θ = 1/2` (one gentle reading at `1/4` fixes it), although `U_not_answerable`.
-/

namespace LocalCertificateNoTree

universe u v w x

inductive Tree (D : Type u) (Ω : Type v) (Ans : Type w) : Type (max u v w) where
  | done : Ans → Tree D Ω Ans
  | ask : D → (Ω → Tree D Ω Ans) → Tree D Ω Ans

namespace Tree

variable {Θ : Type x} {D : Type u} {Ω : Type v} {Ans : Type w}

def run (r : Θ → D → Ω) : Tree D Ω Ans → Θ → Ans
  | done a, _ => a
  | ask d k, θ => run r (k (r θ d)) θ

def UsesOnly (A : Set D) : Tree D Ω Ans → Prop
  | done _ => True
  | ask d k => d ∈ A ∧ ∀ o, UsesOnly A (k o)

def Answers (r : Θ → D → Ω) (F : Set Θ) (q : Θ → Ans) (T : Tree D Ω Ans) : Prop :=
  ∀ θ ∈ F, run r T θ = q θ

def LocallyCertified (r : Θ → D → Ω) (F : Set Θ) (A : Set D) (q : Θ → Ans) : Prop :=
  ∀ θ ∈ F, ∃ S : Finset D, ↑S ⊆ A ∧ ∃ a, ∀ θ' ∈ F, (∀ d ∈ S, r θ' d = r θ d) → q θ' = a

end Tree

open _root_.LocalCertificateNoTree.Tree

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
      have hr : eqTest θ d = false := by simp [eqTest, h.1]
      simp only [run, offAns, hr]
      exact run_off (k false) θ h.2

/-- Every law has a one-reading local certificate for the identity. -/
theorem eq_locallyCertified :
    LocallyCertified eqTest Set.univ Set.univ (fun θ : ℕ => θ) := by
  intro θ _
  refine ⟨{θ}, by simp, θ, fun θ' _ h => ?_⟩
  have := h θ (by simp)
  simpa [eqTest] using this

/-- …yet no terminating inquiry answers the identity. -/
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

/-- The converse of `locallyCertified_of_answers` fails in general. -/
theorem locallyCertified_not_tree :
    ∃ (r : ℕ → ℕ → Bool) (q : ℕ → ℕ), LocallyCertified r Set.univ Set.univ q ∧
      ¬ ∃ T : Tree ℕ Bool ℕ, UsesOnly Set.univ T ∧ Answers r Set.univ q T :=
  ⟨eqTest, fun θ => θ, eq_locallyCertified, eq_no_tree⟩

/-! ## The gentle family: local constancy at a true law without a finishing inquiry -/

noncomputable def V (θ i : ℝ) : ℝ := 6 - i + max (θ - i) 0 - θ * max (i - 1) 0
noncomputable def U (θ : ℝ) : ℝ := V θ 0
def admitted : Set ℝ := Set.Icc 0 1

/-- At the true law `θ = 1/2`, the gentle reading at `i = 1/4` fixes `θ`, hence `U`: `U` is
locally constant there for the transcript-cell topology (with `U_not_answerable` of
c5pnem75, no gentle terminating inquiry answers `U` on `[0,1]`). -/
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

end LocalCertificateNoTree
