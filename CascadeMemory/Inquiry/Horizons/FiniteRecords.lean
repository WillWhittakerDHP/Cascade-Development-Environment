import CascadeMemory.Withdrawal.FollowUps.Referent
import Mathlib.Data.Finset.Max

/-!
# Two questions that agree on every finite record

Whether a branch has zero loss, and whether moreover its bypass does not leak, have the same verdicts on every finite
set of reports (`agree_on_finite`).  On the set of all positive reports the first is answered yes and the second is not
(`after_withdrawal`).
-/

namespace Cascade.Inquiry.Horizons.FiniteRecords

open Cascade.Support Withdrawal.FollowUps.Referent

/-- The loss of a branch, `none` for zero and `some k` for `1 / (k + 1)`, and whether its bypass leaks. -/
abbrev State := Option ℕ × Bool

/-- Report `0` says that the loss is zero and nothing leaks; report `n > 0` says that the loss is strictly below
`1 / n`, which for a positive loss `some k` is `n ≤ k`. -/
def report (n : ℕ) (x : State) : Prop :=
  if n = 0 then x = (none, false) else ∀ k, x.1 = some k → n ≤ k

/-- `false` asks whether the branch has zero loss, `true` whether moreover the bypass does not leak. -/
def question (whole : Bool) (x : State) : Prop :=
  x.1 = none ∧ (whole = true → x.2 = false)

abbrev live (S : Set ℕ) := fam Set.univ report S
abbrev answer (a : Bool) (S : Set ℕ) := verdict (question a) (live S)

theorem dry_live (S : Set ℕ) : (none, false) ∈ live S := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro n _
  simp [report]

theorem never_no (a : Bool) (S : Set ℕ) : ¬ (answer a S).2 := by
  intro h
  exact h _ (dry_live S) ⟨rfl, fun _ => rfl⟩

theorem yes_zero (a : Bool) {S : Set ℕ} (h : 0 ∈ S) : (answer a S).1 := by
  intro x hx
  have e : x = (none, false) := by simpa [report] using hx.2 0 h
  subst x
  exact ⟨rfl, fun _ => rfl⟩

theorem yes_iff (a : Bool) (S : Set ℕ) :
    (answer a S).1 ↔ 0 ∈ S ∨ (a = false ∧ ∀ k : ℕ, ∃ n ∈ S, k < n) := by
  constructor
  · intro h
    by_cases hz : 0 ∈ S
    · exact Or.inl hz
    right
    constructor
    · have hb : (none, true) ∈ live S := by
        refine ⟨Set.mem_univ _, ?_⟩
        intro n hn
        have hne : n ≠ 0 := fun e => hz (e ▸ hn)
        simp [report, hne]
      cases a with
      | false => rfl
      | true => exact absurd ((h _ hb).2 rfl) (by decide)
    · intro k
      by_contra! hbound
      have hl : (some k, false) ∈ live S := by
        refine ⟨Set.mem_univ _, ?_⟩
        intro n hn
        have hne : n ≠ 0 := fun e => hz (e ▸ hn)
        simp [report, hne, hbound n hn]
      exact absurd (h _ hl).1 (by simp)
  · rintro (hz | ⟨rfl, hu⟩)
    · exact yes_zero a hz
    intro x hx
    refine ⟨?_, by simp⟩
    cases e : x.1 with
    | none => rfl
    | some k =>
      obtain ⟨n, hn, hkn⟩ := hu k
      have hne : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn)
      have hp := hx.2 n hn
      simp [report, hne] at hp
      exact (Nat.not_le_of_gt hkn (hp k e)).elim

theorem finite_yes_iff (a : Bool) {S : Set ℕ} (hf : S.Finite) :
    (answer a S).1 ↔ 0 ∈ S := by
  refine ⟨fun h => ?_, yes_zero a⟩
  rcases (yes_iff a S).mp h with hzero | ⟨_, hu⟩
  · exact hzero
  obtain ⟨m, hm, _⟩ := hu 0
  have ne : hf.toFinset.Nonempty := ⟨m, hf.mem_toFinset.mpr hm⟩
  obtain ⟨n, hn, hkn⟩ := hu (hf.toFinset.max' ne)
  exact (Nat.not_le_of_gt hkn (Finset.le_max' _ n (hf.mem_toFinset.mpr hn))).elim

theorem agree_on_finite {S : Set ℕ} (hf : S.Finite) :
    answer false S = answer true S := by
  exact Prod.ext (propext ((finite_yes_iff false hf).trans (finite_yes_iff true hf).symm))
    (propext (iff_of_false (never_no false S) (never_no true S)))

theorem yes_support (a : Bool) (S : Set ℕ) :
    IsSupport Set.univ report (question a) {False} Set.univ S ↔ S = {0} := by
  constructor
  · rintro ⟨_, he, hm⟩
    have hy := (yes_iff_excludes Set.univ report question a S).mpr he
    rcases (yes_iff a S).mp hy with hz | ⟨ha, hu⟩
    · have hsub : ({0} : Set ℕ) ⊆ S := Set.singleton_subset_iff.mpr hz
      refine Set.Subset.antisymm ?_ hsub
      by_contra hnot
      exact hm {0} ⟨hsub, hnot⟩ ((yes_iff_excludes Set.univ report question a _).mp
        (yes_zero a (Set.mem_singleton 0)))
    · obtain ⟨m, hmS, _⟩ := hu 0
      have hlt : S \ {m} ⊂ S :=
        ⟨Set.sdiff_subset, fun h => (h hmS).2 (Set.mem_singleton m)⟩
      apply (hm _ hlt).elim
      apply (yes_iff_excludes Set.univ report question a _).mp
      apply (yes_iff a _).mpr
      refine Or.inr ⟨ha, fun k => ?_⟩
      obtain ⟨n, hn, hbig⟩ := hu (max k m)
      have hmn := lt_of_le_of_lt (le_max_right k m) hbig
      exact ⟨n, ⟨hn, hmn.ne'⟩, lt_of_le_of_lt (le_max_left k m) hbig⟩
  · rintro rfl
    refine ⟨Set.subset_univ _, (yes_iff_excludes Set.univ report question a _).mp
      (yes_zero a (Set.mem_singleton 0)), ?_⟩
    intro T hT he
    have hf := (Set.finite_singleton 0).subset hT.1
    have hz := (finite_yes_iff a hf).mp ((yes_iff_excludes Set.univ report question a T).mpr he)
    exact hT.2 (Set.singleton_subset_iff.mpr hz)

theorem no_support (a : Bool) (S : Set ℕ) :
    ¬ IsSupport Set.univ report (fun x => ¬ question a x) {False} Set.univ S :=
  fun h => never_no a S ((no_iff_excludes Set.univ report question a S).mpr h.2.1)

abbrev remaining : Set ℕ := Set.univ \ {0}

theorem after_withdrawal :
    (answer false remaining).1 ∧ ¬ (answer true remaining).1 := by
  constructor
  · apply (yes_iff false _).mpr
    exact Or.inr ⟨rfl, fun k => ⟨k+1, ⟨Set.mem_univ _, Nat.succ_ne_zero _⟩, Nat.lt_succ_self _⟩⟩
  · rw [yes_iff]
    simp [remaining]

theorem not_interchangeable : ¬ Interch Set.univ report Set.univ question false «true» := by
  intro hi
  have h : answer false remaining = answer true remaining :=
    hi remaining (Set.subset_univ _)
  exact after_withdrawal.2 (cast (congrArg Prod.fst h) after_withdrawal.1)

theorem survives_without_support :
    (answer false remaining).1 ∧
    ¬ ∃ S, IsSupport Set.univ report (question false) {False} Set.univ S ∧
      Disjoint S {0} := by
  refine ⟨after_withdrawal.1, ?_⟩
  rintro ⟨S, hs, hd⟩
  rw [(yes_support false S).mp hs] at hd
  exact Set.disjoint_left.mp hd (Set.mem_singleton 0) (Set.mem_singleton 0)

end Cascade.Inquiry.Horizons.FiniteRecords
