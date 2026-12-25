import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.DisturbingTests.SmallestForks

/-!
# Which inputs resolve a target

For the bilinear law and the unknown gain, `N` readings resolve the state, respectively the gain, iff some input early
enough to act on them through it is not `0` (`bout_resolves_iff`, `precord_resolves_iff`).

An input sequence is a list of tests. If finitely many pairs have to be told apart, every beginning can be completed to
a list that tells them all apart iff after every beginning each pair has been told apart or still can be
(`forall_exists_separates_append_iff`). It is not enough that each pair can be told apart from the start: in the
three-test unit, for any two states with different answers some test tells them apart, yet no list settles the question
(`destructive_no_fixed_plan`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open Cascade.Observation

theorem bout_resolves_iff (u : ℕ → ℚ) (N : ℕ) :
    Resolves Set.univ (bout u N) id ↔ ∃ k, k + 1 < N ∧ u k ≠ 0 := by
  constructor
  · intro h
    by_contra! hu
    refine absurd (h (0, 0) trivial (0, 1) trivial (funext fun ⟨k, hk⟩ => ?_)) (by simp)
    cases k with
    | zero => rfl
    | succ k => simp [bout, btraj_fst_succ, hu k hk]
  · rintro ⟨k, hk, hu⟩ x - x' - h
    have h₀ : x.1 = x'.1 := congrFun h ⟨0, by omega⟩
    have h₁ := congrFun h ⟨k + 1, hk⟩
    simp only [bout, btraj_fst_succ] at h₁
    exact Prod.ext h₀ (mul_left_cancel₀ hu h₁)

theorem precord_resolves_iff (u : ℕ → ℚ) (N : ℕ) :
    Resolves Set.univ (precord u N) id ↔ ∃ j, j + 2 < N ∧ u j ≠ 0 := by
  have zero (θ : ℚ) (n : ℕ) (h : ∀ j < n, u j = 0) : ptraj u θ n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [ptraj, ih fun j hj => h j (by omega), h n]
  constructor
  · intro h
    by_contra! hu
    refine absurd (h 0 trivial 1 trivial (funext fun ⟨k, hk⟩ => ?_)) (by simp)
    cases k with
    | zero => rfl
    | succ k => simp only [precord, ptraj, zero _ k fun j hj => hu j (by omega)]; simp
  · intro h θ _ θ' _ he
    classical
    obtain ⟨hN, hu⟩ := Nat.find_spec h
    have hz (θ) := zero θ (Nat.find h) fun j hj => by_contra fun hn => Nat.find_min h hj ⟨by omega, hn⟩
    have := congrFun he ⟨_, hN⟩
    simp only [precord, ptraj, hz, mul_zero, zero_add, add_left_inj] at this
    exact mul_right_cancel₀ hu this

namespace AdaptivePlans.Model

variable {X E Y : Type} (M : Model X E Y)

theorem forall_exists_separates_append_iff {D : Pairs X} (hD : {q : X × X | D q.1 q.2}.Finite) :
    (∀ p : List E, ∃ w, separates D (M.run (preset (p ++ w)))) ↔
      ∀ (p : List E) x x', D x x' → ∃ w, M.run (preset (p ++ w)) x ≠ M.run (preset (p ++ w)) x' := by
  refine ⟨fun h p x x' hd => (h p).imp fun w hw => hw x x' hd, fun h => ?_⟩
  suffices ∀ s : Set (X × X), s.Finite → s ⊆ {q | D q.1 q.2} → ∀ p : List E, ∃ w, ∀ q ∈ s,
      M.run (preset (p ++ w)) q.1 ≠ M.run (preset (p ++ w)) q.2 from
    fun p => (this _ hD subset_rfl p).imp fun w hw x x' hd => hw (x, x') hd
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun _ _ => ⟨[], by simp⟩
  | @insert q s _ _ ih =>
    intro hsub p
    obtain ⟨w, hw⟩ := ih ((Set.subset_insert q s).trans hsub) p
    obtain ⟨w', hw'⟩ := h (p ++ w) q.1 q.2 (hsub (Set.mem_insert q s))
    refine ⟨w ++ w', fun r hr => ?_⟩
    rw [← List.append_assoc]
    rcases hr with rfl | hr
    · exact hw'
    · intro he
      rw [M.run_preset_append _ w', M.run_preset_append _ w'] at he
      exact hw r hr (List.append_inj he (by simp only [length_run_preset])).1

end AdaptivePlans.Model
end Cascade.Inquiry.DisturbingTests
