import CascadeMemory.ChoiceSystem.Simulation.Basic
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Impossibility certificates

* `Q M W = admᶜ ∪ {s | ∀ c enabled, resp s c meets W}`: the dual of `P` (`compl_P`:
  `(P D)ᶜ = Q Dᶜ`), so `(iter M n)ᶜ = Q^[n] admᶜ` (`compl_iter`).
* `IsCert M W r`: every admitted `w ∈ W` and every enabled choice at `w` has a response
  `w' ∈ W` with `r w' w` (non-admitted members of `W` need nothing).
* `not_mem_P_gfpApprox_iff`: `s` is lost at stage `o` of Mathlib's descending ordinal iteration
  `gfpApprox (P M) univ` iff some `W ∋ s` is certified by `ρ w' < ρ w` for an ordinal rank
  `ρ : S → Ordinal.{0}` with `ρ s ≤ o`.  The least such stage is `rank M s`; it certifies the complement of
  the kernel (`rank_isRanking`), and no ranking gives `s` less (`rank_le`).
* `not_mem_V_iff_ranking`, `not_mem_V_iff_wf`: `s ∉ V` iff some `W ∋ s` is certified by an ordinal rank,
  or by a well-founded relation.
* `le_of_mem_iter`: a state that survives horizon `n` has rank at least `n` in every ranking that certifies it.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor Ordinal OrdinalApprox

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- The dual of `P`: non-admitted states, and states every enabled choice of which meets `W`. -/
def Q (W : Set S) : Set S := M.admᶜ ∪ {s | ∀ c, M.en s c → (M.resp s c ∩ W).Nonempty}

theorem compl_P (D : Set S) : (P M D)ᶜ = Q M Dᶜ := by
  ext s
  by_cases hs : s ∈ M.adm
  · rw [Set.mem_compl_iff, not_mem_P_iff M hs]
    constructor
    · exact fun h => Or.inr h
    · rintro (h | h)
      · exact absurd hs h
      · exact h
  · exact iff_of_true (fun h => hs h.1) (Or.inl hs)

theorem compl_iter : ∀ n, (iter M n)ᶜ = (Q M)^[n] M.admᶜ
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← compl_iter n]
    exact compl_P M (iter M n)

/-- `W` is certified losing along `r`: each admitted member, for each enabled choice, has a
response in `W` that is `r`-below it. -/
def IsCert (W : Set S) (r : S → S → Prop) : Prop :=
  ∀ w ∈ W, w ∈ M.adm → ∀ c, M.en w c → ∃ w' ∈ M.resp w c, w' ∈ W ∧ r w' w

/-- An ordinal ranking certificate: whatever choice is made at
an admitted member of `W`, some response in `W` has smaller rank. -/
def IsRanking (W : Set S) (ρ : S → Ordinal.{0}) : Prop := IsCert M W (fun a b => ρ a < ρ b)

theorem not_mem_V_of_cert {W : Set S} {r : S → S → Prop} (hwf : WellFounded r)
    (h : IsCert M W r) : ∀ w ∈ W, w ∉ V M := by
  intro w
  refine hwf.induction (C := fun w => w ∈ W → w ∉ V M) w ?_
  intro w ih hw hV
  obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge hV
  obtain ⟨w', hw', hw'W, hr'⟩ := h w hw ha c hc
  exact ih w' hr' hw'W (hr hw')

theorem not_mem_P_gfpApprox_of_ranking {W : Set S} {ρ : S → Ordinal.{0}} (h : IsRanking M W ρ) {w : S}
    (hw : w ∈ W) : w ∉ P M (gfpApprox (P M) Set.univ (ρ w)) := by
  induction hρ : ρ w using WellFoundedLT.induction generalizing w with
  | ind o ih =>
  subst hρ
  rintro ⟨ha, c, hc, hr⟩
  obtain ⟨w', hw', hW, hlt⟩ := h w hw ha c hc
  exact ih _ hlt hW rfl (gfpApprox_le_apply_gfpApprox_of_lt (P M) hlt (hr hw'))

/-- The least stage at which `s` is lost; `0` for a state of the kernel. -/
noncomputable def rank (s : S) : Ordinal.{0} := sInf {o | s ∉ P M (gfpApprox (P M) Set.univ o)}

theorem rank_le {W : Set S} {ρ : S → Ordinal.{0}} (h : IsRanking M W ρ) {w : S} (hw : w ∈ W) :
    rank M w ≤ ρ w := csInf_le' (not_mem_P_gfpApprox_of_ranking M h hw)

theorem not_mem_P_gfpApprox_rank {s : S} (hs : s ∉ V M) :
    s ∉ P M (gfpApprox (P M) Set.univ (rank M s)) := by
  refine csInf_mem (s := {o | s ∉ P M (gfpApprox (P M) Set.univ o)}) ?_
  by_contra! h
  refine hs ((gfpApprox_ord_eq_gfp (P M)).le ?_)
  rw [gfpApprox]
  exact ⟨trivial, by simpa using fun a _ => not_not.1 (Set.eq_empty_iff_forall_notMem.1 h a)⟩

theorem V_subset_gfpApprox (o : Ordinal.{0}) : V M ⊆ gfpApprox (P M) Set.univ o :=
  le_gfpApprox_of_mem_fixedPoints _ (P M).map_gfp (Set.subset_univ _) _

theorem rank_isRanking : IsRanking M (V M)ᶜ (rank M) := by
  intro w hw ha c hc
  obtain ⟨t, ht, hn⟩ := (not_mem_P_iff M ha).1 (not_mem_P_gfpApprox_rank M hw) c hc
  rw [Set.mem_compl_iff, gfpApprox] at hn
  simp only [Set.univ_inter, Set.iInf_eq_iInter, Set.mem_iInter, not_forall] at hn
  obtain ⟨p, hp, hn⟩ := hn
  exact ⟨t, ht, fun hV => hn ((P M).mono (V_subset_gfpApprox M _) ((P M).map_gfp.ge hV)),
    (csInf_le' hn).trans_lt hp⟩

theorem not_mem_P_gfpApprox_iff (o : Ordinal.{0}) (s : S) : s ∉ P M (gfpApprox (P M) Set.univ o) ↔
    ∃ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W ∧ IsRanking M W ρ ∧ ρ s ≤ o := by
  refine ⟨fun h => ⟨(V M)ᶜ, rank M, fun hV => h ?_, rank_isRanking M, csInf_le' h⟩, ?_⟩
  · exact (P M).mono (V_subset_gfpApprox M _) ((P M).map_gfp.ge hV)
  · rintro ⟨W, ρ, hs, h, ho⟩ hP
    exact not_mem_P_gfpApprox_of_ranking M h hs ((P M).mono (gfpApprox_anti_right _ ho) hP)

theorem not_mem_V_iff_ranking (s : S) :
    s ∉ V M ↔ ∃ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W ∧ IsRanking M W ρ :=
  ⟨fun hs => ⟨_, rank M, hs, rank_isRanking M⟩,
    fun ⟨_, ρ, hs, h⟩ => not_mem_V_of_cert M (InvImage.wf ρ wellFounded_lt) h s hs⟩

theorem not_mem_V_iff_wf (s : S) :
    s ∉ V M ↔ ∃ (W : Set S) (r : S → S → Prop), WellFounded r ∧ s ∈ W ∧ IsCert M W r :=
  ⟨fun hs => ⟨_, _, InvImage.wf (rank M) wellFounded_lt, hs, rank_isRanking M⟩,
    fun ⟨_, _, hwf, hs, h⟩ => not_mem_V_of_cert M hwf h s hs⟩

theorem iter_interleave_gfpApprox (n : ℕ) : P M (gfpApprox (P M) Set.univ n) ⊆ iter M n ∧
    iter M n ⊆ gfpApprox (P M) Set.univ n := by
  induction n with
  | zero => exact ⟨P_sub_adm M _, by simp [gfpApprox_zero]⟩
  | succ n ih =>
    rw [Nat.cast_succ, gfpApprox_add_one _ (Set.subset_univ _)]
    exact ⟨(P M).mono ih.1, (P M).mono ih.2⟩

theorem le_of_mem_iter {W : Set S} {ρ : S → Ordinal.{0}} (h : IsRanking M W ρ) {s : S} (hs : s ∈ W)
    {n : ℕ} (hn : s ∈ iter M n) : (n : Ordinal.{0}) ≤ ρ s := by
  obtain _ | n := n
  · simp
  · by_contra hlt
    rw [Nat.cast_succ, not_le, Order.lt_add_one_iff] at hlt
    exact (not_mem_P_gfpApprox_iff M n s).2 ⟨W, ρ, hs, h, hlt⟩
      ((P M).mono (iter_interleave_gfpApprox M n).2 hn)

end General

end Cascade.ChoiceSystem.Simulation
