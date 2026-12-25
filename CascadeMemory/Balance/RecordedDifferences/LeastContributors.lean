import CascadeMemory.Balance.RecordedDifferences.ContributorCounts

/-!
# The least number of omitted contributors

The branches that passed something in at least one interval are the omitted contributors.  With `0 ≤ a i ≤ c i`, a
contributing branch passing between `a i` and `c i`, their least number over all histories with any number of branches
is the least `k` for which some numbers `n i ≤ k` meet the window inequalities (`isLeast_omitted_contributors`).
Without least shares it is the least `k` for which `WindowCondition` holds with the caps `k * c i`
(`isLeast_omitted_contributors_of_caps`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ} {L U r a c : ℕ → F}

open Classical in
/-- `t` branches in all, among any number `k`, pass something in at least one interval of some history. -/
def OmittedContributors (m : ℕ) (L U r a c : ℕ → F) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (s h : ℕ → F) (x : ℕ → Fin k → F), BranchHistory m k L U r a c s h x ∧
    #{j | ∃ i ∈ Ioc 0 m, 0 < x i j} = t

theorem isLeast_omitted_contributors (hac : ∀ i ∈ Ioc 0 m, 0 ≤ a i ∧ a i ≤ c i) {t : ℕ} :
    IsLeast {t | OmittedContributors m L U r a c t} t ↔ IsLeast {k | ∃ n, CountsFit m k L U r a c n} t := by
  have fit {t : ℕ} : OmittedContributors m L U r a c t → ∃ n, CountsFit m t L U r a c n := by
    rintro ⟨k, s, h, x, H, rfl⟩
    exact ⟨_, fun i hi => card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨i, hi, hj⟩, (H.countsFit hac).2⟩
  have hist {k : ℕ} : (∃ n, CountsFit m k L U r a c n) → ∃ t ≤ k, OmittedContributors m L U r a c t := by
    rintro ⟨n, hn⟩
    obtain ⟨A, hA⟩ := exists_card_eq n hn.1
    obtain ⟨s, h, x, H, -⟩ := (hn.congr hA).exists_branchHistory hac
    exact ⟨_, (card_le_univ _).trans (by simp), k, s, h, x, H, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fit h1, fun k hk => ?_⟩
    obtain ⟨t', h, h'⟩ := hist hk
    exact (h2 h').trans h
  · rintro ⟨h1, h2⟩
    obtain ⟨t', h, h'⟩ := hist h1
    obtain rfl := h.antisymm (h2 (fit h'))
    exact ⟨h', fun _ h => h2 (fit h)⟩

theorem isLeast_omitted_contributors_of_caps (hc : ∀ i ∈ Ioc 0 m, 0 ≤ c i) {t : ℕ} :
    IsLeast {t | OmittedContributors m L U r (fun _ => 0) c t} t ↔
      IsLeast {k : ℕ | WindowCondition m L U r fun i => k * c i} t := by
  rw [isLeast_omitted_contributors fun i hi => ⟨le_rfl, hc i hi⟩]
  have e : {k | ∃ n, CountsFit m k L U r (fun _ => 0) c n} = {k : ℕ | WindowCondition m L U r fun i => k * c i} := by
    ext k
    constructor
    · rintro ⟨n, h1, h2, h3⟩
      refine ⟨h2, fun i j hij hj => ?_⟩
      have := h3 i j hij hj
      simp only [mul_zero, sub_zero] at this
      refine ⟨this.1, this.2.trans (add_le_add_right (sum_le_sum fun l hl => ?_) _)⟩
      have hl : l ∈ Ioc 0 m := by simp only [mem_Ioc] at hl ⊢; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1 l hl) (hc l hl)
    · exact fun h => ⟨fun _ => k, fun _ _ => le_rfl, by simpa using h⟩
  rw [e]

end Cascade.Balance.RecordedDifferences
