import CascadeMemory.ChoiceSystem.Viability.FormedPresents

open Cascade.ChoiceSystem.Viability.FormedPresents
  (Sys viabChoice mem_iter_viabChoice_succ_iff exists_step_of_mem_V)
open Cascade.ChoiceSystem.Predecessor (iter L V V_sub_iter)

/-!
# Countdown chains: no uniform stopping stage, and failure of the limit with infinite branching

Boundary cases of `viab_eq_iInter_of_finiteSucc`.  The `n`-step formed sets are `iter (viabChoice T) n`,
their intersection is `L (viabChoice T)` and the viability kernel is `V (viabChoice T)`.

* `Examples.Countdown`: disjoint finite countdown chains of every length (state `(c, k)`, `k ≤ c`,
  stepping to `(c, k-1)`; at most one successor per state).  The formed sets never stabilize
  (`never_stable`), so no finite stopping rule applies, although the limit theorem does
  (`finiteSucc`; `V = ∅ = L`).
* `Examples.InfiniteBranching`: the same chains with a root stepping to the top of every chain
  (infinitely many successors).  The root lies in every formed set (`root_in_all`) but not in the
  kernel (`root_not_viab`): the finite-successor hypothesis cannot be dropped.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.ChoiceSystem.Viability.Examples.Countdown
open Cascade.ChoiceSystem.Viability

def T : Sys (ℕ × ℕ) Unit where
  adm := {p | p.2 ≤ p.1}
  step p _ q := q.1 = p.1 ∧ q.2 + 1 = p.2

theorem iter_eq (n : ℕ) : iter (viabChoice T) n = {p | p.2 ≤ p.1 ∧ n ≤ p.2} := by
  induction n with
  | zero => ext p; simp [iter, viabChoice, T]
  | succ n ih =>
    ext ⟨c, k⟩
    rw [mem_iter_viabChoice_succ_iff, ih]
    show _ ↔ k ≤ c ∧ n + 1 ≤ k
    constructor
    · rintro ⟨hk, _, ⟨c', k'⟩, hst, hmem⟩
      have hk0 : k ≤ c := hk
      have hk' : k' + 1 = k := (hst : c' = c ∧ k' + 1 = k).2
      have hn : n ≤ k' := (hmem : k' ≤ c' ∧ n ≤ k').2
      exact ⟨hk0, by omega⟩
    · rintro ⟨hk, hn⟩
      have hk0 : (c, k) ∈ T.adm := hk
      have hstep : T.step (c, k) () (c, k - 1) := by
        show c = c ∧ k - 1 + 1 = k
        exact ⟨rfl, by omega⟩
      have hmem : (c, k - 1) ∈ {p : ℕ × ℕ | p.2 ≤ p.1 ∧ n ≤ p.2} := by
        show k - 1 ≤ c ∧ n ≤ k - 1
        omega
      exact ⟨hk0, (), (c, k - 1), hstep, hmem⟩

theorem never_stable (n : ℕ) : iter (viabChoice T) (n + 1) ≠ iter (viabChoice T) n := by
  intro h
  have : ((n, n) : ℕ × ℕ) ∈ iter (viabChoice T) n := by rw [iter_eq]; simp
  rw [← h, iter_eq] at this
  exact Nat.not_succ_le_self _ this.2

theorem viab_empty : V (viabChoice T) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have := V_sub_iter (viabChoice T) (p.2 + 1) hp
  rw [iter_eq] at this
  exact Nat.not_succ_le_self _ this.2

theorem finiteSucc : ∀ s ∈ T.adm, (succSet T s).Finite := by
  intro s _
  apply Set.Finite.subset (Set.finite_singleton (s.1, s.2 - 1))
  rintro ⟨c, k⟩ ⟨_, _, hst⟩
  have hc : c = s.1 := (hst : c = s.1 ∧ k + 1 = s.2).1
  have hk : k + 1 = s.2 := (hst : c = s.1 ∧ k + 1 = s.2).2
  rw [Set.mem_singleton_iff, Prod.mk.injEq]
  omega

end Cascade.ChoiceSystem.Viability.Examples.Countdown

namespace Cascade.ChoiceSystem.Viability.Examples.InfiniteBranching
open Cascade.ChoiceSystem.Viability

def T : Sys (Option (ℕ × ℕ)) Unit where
  adm := {p | ∀ q, p = some q → q.2 ≤ q.1}
  step p _ q := match p, q with
    | none, some r => r.2 = r.1
    | some p, some r => r.1 = p.1 ∧ r.2 + 1 = p.2
    | _, none => False

theorem iter_some (n : ℕ) (c k : ℕ) : some (c, k) ∈ iter (viabChoice T) n ↔ k ≤ c ∧ n ≤ k := by
  induction n generalizing c k with
  | zero => simp [iter, viabChoice, T]
  | succ n ih =>
    rw [mem_iter_viabChoice_succ_iff]
    simp only [T, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hk, -, q, hst, hq⟩
      have hk' : k ≤ c := hk (c, k) rfl
      rcases q with _ | ⟨c', k'⟩
      · exact absurd hst (by simp [T])
      · have h2 : k' + 1 = k := hst.2
        have := (ih c' k').1 hq
        exact ⟨hk', by omega⟩
    · rintro ⟨hk, hn⟩
      have hstep : T.step (some (c, k)) () (some (c, k - 1)) := by
        show c = c ∧ k - 1 + 1 = k
        exact ⟨rfl, by omega⟩
      refine ⟨fun q hq => ?_, (), some (c, k - 1), hstep,
        (ih c (k - 1)).2 ⟨by omega, by omega⟩⟩
      cases hq; exact hk

theorem root_in_all (n : ℕ) : none ∈ iter (viabChoice T) n := by
  cases n with
  | zero => simp [iter, viabChoice, T]
  | succ n =>
    have hstep : T.step none () (some (n, n)) := by
      show n = n
      rfl
    exact (mem_iter_viabChoice_succ_iff T).2
      ⟨by simp [T], (), some (n, n), hstep, (iter_some n n n).2 ⟨le_rfl, le_rfl⟩⟩

theorem root_not_viab : none ∉ V (viabChoice T) := by
  intro h
  obtain ⟨_, q, hst, hq⟩ := exists_step_of_mem_V T h
  rcases q with _ | ⟨c, k⟩
  · exact (hst : False).elim
  · have := V_sub_iter (viabChoice T) (k + 1) hq
    rw [iter_some] at this
    omega

theorem viab_ne_iInter : V (viabChoice T) ≠ L (viabChoice T) := by
  intro h
  apply root_not_viab
  rw [h]
  exact Set.mem_iInter.2 root_in_all

end Cascade.ChoiceSystem.Viability.Examples.InfiniteBranching
