import CascadeMemory.Organization.Occupancy.Attribution
import Mathlib.Algebra.Order.Group.Defs

/-!
# Correcting a replacement date, and correcting a report's own time

When conditions take at least two values, two occupancy histories have the same admitted condition
assignments, given the reports, iff both have none or each constituent receives the same claims
(`admittedOcc_same_iff`); a corrected replacement date is the case of two histories `repl a b d` and
`repl a b d'`.

With distinct occupants, correcting the time of a report from `t` to `t'` changes its bearer iff the
replacement date lies in `(min t t', max t t']` (`repl_time_eq_iff`).  For one report this is a shift of
the replacement date (`repl_add`); for several it need not be (`redated_list_ne_corrected_date`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Attribution

universe u v w

variable {T : Type u} {K : Type v} {V : Type w}

theorem admittedOcc_iff_claims (occ : T → K) (rs : List (Attribution.Report T V)) (c : K → V) :
    AdmittedOcc occ rs c ↔ ∀ k, ∀ x ∈ Report.claim '' attributed occ rs k, c k = x := by
  constructor
  · rintro h _ _ ⟨r, ⟨hr, rfl⟩, rfl⟩
    exact h r hr
  · exact fun h r hr => h _ _ ⟨r, ⟨hr, rfl⟩, rfl⟩

theorem admittedOcc_same_iff [Nontrivial V] (occ occ' : T → K) (rs : List (Attribution.Report T V)) :
    (∀ c, AdmittedOcc occ rs c ↔ AdmittedOcc occ' rs c) ↔
      ((∀ c, ¬ AdmittedOcc occ rs c) ∧ ∀ c, ¬ AdmittedOcc occ' rs c) ∨
        ∀ k, Report.claim '' attributed occ rs k = Report.claim '' attributed occ' rs k := by
  classical
  have key : ∀ {o o' : T → K}, (∀ c, AdmittedOcc o rs c ↔ AdmittedOcc o' rs c) →
      ∀ {c₀}, AdmittedOcc o rs c₀ → ∀ k,
        Report.claim '' attributed o rs k ⊆ Report.claim '' attributed o' rs k := by
    intro o o' h c₀ h₀ k x hx
    have h₀' := (h c₀).1 h₀
    simp only [admittedOcc_iff_claims] at h h₀ h₀'
    by_contra hx'
    obtain ⟨y, hy⟩ := exists_ne x
    refine hy ?_
    have := (h (Function.update c₀ k y)).2 (fun k' z hz => ?_) k x hx
    · simpa using this
    · by_cases e : k' = k
      · subst e
        exact absurd ((h₀ _ _ hx).symm.trans (h₀' _ _ hz) ▸ hz) hx'
      · rw [Function.update_of_ne e]
        exact h₀' k' z hz
  constructor
  · intro h
    by_cases hc : ∃ c, AdmittedOcc occ rs c
    · obtain ⟨c, hc⟩ := hc
      exact .inr fun k => (key h hc k).antisymm (key (fun c => (h c).symm) ((h c).1 hc) k)
    · push Not at hc
      exact .inl ⟨hc, fun c hc' => hc c ((h c).2 hc')⟩
  · rintro (⟨h, h'⟩ | h) c
    · exact iff_of_false (h c) (h' c)
    · simp only [admittedOcc_iff_claims, h]

section Replacement

variable [LinearOrder T]

theorem repl_time_eq_iff (a b : K) (hab : a ≠ b) (d t t' : T) :
    repl a b d t = repl a b d t' ↔ d ∉ Set.Ioc (min t t') (max t t') := by
  simp only [repl, Set.mem_Ioc, min_lt_iff, le_max_iff, not_and, not_or, not_le]
  by_cases h : t < d <;> by_cases h' : t' < d <;> simp [h, h', hab, hab.symm]

theorem repl_add {G : Type u} [AddGroup G] [LinearOrder G] [AddRightMono G] (a b : K) (d t s : G) :
    repl a b d (t + s) = repl a b (d - s) t := by
  simp only [repl, lt_sub_iff_add_lt]

theorem redated_list_ne_corrected_date (d : ℕ) :
    [0, 2, 4].map (repl false true d) ≠ [0, 2, 0].map (repl false true 1) := by
  simp only [repl, List.map, ne_eq, List.cons.injEq]
  split_ifs <;> simp_all
  omega

end Replacement

end Cascade.Organization.Occupancy.Attribution
