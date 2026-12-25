import CascadeMemory.ChoiceSystem.Predecessor.Basic
import Mathlib.Data.Set.Card

/-!
# The horizons at a state depend on what is reachable from it

On a set `R` closed under the responses of enabled choices, the horizons and the kernel are those of
the system confined to `R`.  When `R` is finite, whether a state of `R` lies in the kernel is
settled at stage `|R|`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

variable {S C : Type} (M : ChoiceSys S C) {R : Set S}

/-- The system with only the states of `R` admitted. -/
def confine (R : Set S) : ChoiceSys S C := { M with adm := M.adm ∩ R }

theorem iter_inter_eq_confine (hR : ∀ s ∈ R, ∀ c, M.en s c → M.resp s c ⊆ R) (n : ℕ) :
    iter M n ∩ R = iter (confine M R) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext s
    constructor
    · rintro ⟨⟨hs, c, hc, h⟩, hsR⟩
      exact ⟨⟨hs, hsR⟩, c, hc, ih ▸ Set.subset_inter h (hR s hsR c hc)⟩
    · rintro ⟨⟨hs, hsR⟩, c, hc, h⟩
      exact ⟨⟨hs, c, hc, (ih ▸ h : _ ⊆ iter M n ∩ R).trans Set.inter_subset_left⟩, hsR⟩

theorem V_inter_eq_confine (hR : ∀ s ∈ R, ∀ c, M.en s c → M.resp s c ⊆ R) :
    V M ∩ R = V (confine M R) := by
  apply Set.Subset.antisymm
  · refine (P (confine M R)).le_gfp ?_
    rintro s ⟨hs, hsR⟩
    obtain ⟨ha, c, hc, h⟩ := (P M).map_gfp.ge hs
    exact ⟨⟨ha, hsR⟩, c, hc, Set.subset_inter h (hR s hsR c hc)⟩
  · refine Set.subset_inter ((P M).le_gfp fun s hs => ?_) fun s hs => (V_sub_adm _ hs).2
    obtain ⟨ha, c, hc, h⟩ := (P (confine M R)).map_gfp.ge hs
    exact ⟨ha.1, c, hc, h⟩

theorem V_eq_iter_ncard (h : M.adm.Finite) : V M = iter M M.adm.ncard := by
  have key : ∀ n, V M = iter M n ∨ (iter M n).ncard + n ≤ M.adm.ncard := by
    intro n
    induction n with
    | zero => exact .inr le_rfl
    | succ n ih =>
      by_cases e : iter M (n + 1) = iter M n
      · exact .inl (e ▸ V_eq_iter_of_stable M e)
      · have hlt := Set.ncard_lt_ncard ((iter_succ_sub M n).ssubset_of_ne e)
          (h.subset (iter_antitone M n.zero_le))
        rcases ih with ih | ih
        · exact absurd ((iter_succ_sub M n).antisymm (ih ▸ V_sub_iter M (n + 1))) e
        · exact .inr (by omega)
  refine (key _).elim id fun hn => (V_sub_iter M _).antisymm ?_
  rw [(Set.ncard_eq_zero (h.subset (iter_antitone M (Nat.zero_le _)))).1 (by omega)]
  exact Set.empty_subset _

theorem mem_V_iff_mem_iter_ncard (hR : ∀ s ∈ R, ∀ c, M.en s c → M.resp s c ⊆ R) (hf : R.Finite)
    {s : S} (hs : s ∈ R) : s ∈ V M ↔ s ∈ iter M R.ncard := by
  refine ⟨fun h => V_sub_iter M _ h, fun h => ?_⟩
  have h' : s ∈ iter (confine M R) R.ncard := iter_inter_eq_confine M hR _ ▸ ⟨h, hs⟩
  have h'' := iter_antitone _ (Set.ncard_le_ncard (s := M.adm ∩ R) Set.inter_subset_right hf) h'
  rw [show iter (confine M R) (M.adm ∩ R).ncard = _ from
    (V_eq_iter_ncard (confine M R) (hf.subset Set.inter_subset_right)).symm,
    ← V_inter_eq_confine M hR] at h''
  exact h''.1

end Cascade.ChoiceSystem.Predecessor
