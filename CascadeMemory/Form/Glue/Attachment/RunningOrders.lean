import CascadeMemory.Form.Glue.Attachment.Realization
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# Orders of attachment as enumerations

A family of windows built by attaching each new window inside one that is already there (`Running`) can be listed as
`U 0, …, U (n - 1)` with the running intersection property (`Running.exists_runningIntersection`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Attachment

open Windows.JoinDependency (RunningIntersection)

variable {P : Type}

theorem Running.exists_runningIntersection {C : Set (Set P)} (tree : Running C) :
    ∃ (n : ℕ) (U : Fin n → Set P), Set.range U = C ∧ RunningIntersection U := by
  induction tree with
  | root U => exact ⟨1, fun _ => U, Set.range_const, fun k hk => by omega⟩
  | @attach C old X A hA hover ih =>
    obtain ⟨n, U, hr, hri⟩ := ih
    refine ⟨n + 1, Fin.snoc U X, by rw [Fin.range_snoc, hr], fun k hk => ?_⟩
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨m, rfl⟩ : ∃ m, U m = A := by rw [← hr] at hA; exact hA
      refine ⟨m.castSucc, by simp, fun p hp ⟨j, hj, hpj⟩ => ?_⟩
      induction j using Fin.lastCases with
      | last => simp at hj
      | cast j =>
        rw [Fin.snoc_last] at hp
        rw [Fin.snoc_castSucc] at hpj ⊢
        exact hover (U j) (hr ▸ Set.mem_range_self j) ⟨hpj, hp⟩
    | cast k =>
      obtain ⟨m, hm, h⟩ := hri k (by simpa using hk)
      refine ⟨m.castSucc, by simpa using hm, fun p hp ⟨j, hj, hpj⟩ => ?_⟩
      induction j using Fin.lastCases with
      | last => simp [Fin.lt_def] at hj; omega
      | cast j =>
        rw [Fin.snoc_castSucc] at hp hpj ⊢
        exact h p hp ⟨j, by simpa using hj, hpj⟩

end Cascade.Form.Glue.Attachment
