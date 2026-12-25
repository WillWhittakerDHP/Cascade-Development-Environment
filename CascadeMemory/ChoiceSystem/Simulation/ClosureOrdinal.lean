import CascadeMemory.ChoiceSystem.Simulation.Certificates
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The closure ordinal and the size of menus

Mathlib's `gfpApprox (P M) M.adm` continues the horizons `iter M` through the ordinals.  If at each state
that survives to a regular cardinal `κ` fewer than `κ` choices serve for all, the iteration has reached
the kernel by stage `κ`; if this holds at every admitted state, every state outside the kernel has least
rank below `κ`.  On the ordinals below `κ`, where each may step to any smaller one, menus have fewer than
`κ` choices and the kernel is not reached before `κ`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor Ordinal OrdinalApprox Cardinal

section

variable {S C : Type} (M : ChoiceSys S C)

/-- Fewer than `κ` enabled choices at `s` serve for all of them.  For `κ = ℵ₀` this is
`HasFiniteBasis`. -/
def HasBasisBelow (κ : Cardinal.{0}) (s : S) : Prop :=
  ∃ B : Set C, #B < κ ∧ (∀ b ∈ B, M.en s b) ∧ ∀ c, M.en s c → ∃ b ∈ B, M.resp s b ⊆ M.resp s c

theorem gfpApprox_eq_V {κ : Cardinal.{0}} (hκ : κ.IsRegular) {A : Set S} (hA : V M ⊆ A)
    (h : ∀ s ∈ gfpApprox (P M) A κ.ord, s ∈ M.adm → HasBasisBelow M κ s) :
    gfpApprox (P M) A κ.ord = V M := by
  have hlim := isSuccLimit_ord hκ.aleph0_le
  refine Set.Subset.antisymm ((P M).le_gfp fun s hs => ?_)
    (le_gfpApprox_of_mem_fixedPoints _ (P M).map_gfp hA _)
  have hP : ∀ a < κ.ord, s ∈ P M (gfpApprox (P M) A a) := fun a ha =>
    gfpApprox_le_apply_gfpApprox_of_lt (P M) ha hs
  have ha := (hP 0 hlim.bot_lt).1
  obtain ⟨B, hBκ, hB, hb⟩ := h s hs ha
  by_contra hn
  have hbad : ∀ b : B, ∃ a < κ.ord, ¬ M.resp s b ⊆ gfpApprox (P M) A a := fun b => by
    by_contra hb'
    push Not at hb'
    refine hn ⟨ha, b, hB b b.2, fun t ht => ?_⟩
    rw [gfpApprox_of_isSuccLimit _ hlim]
    exact Set.mem_iInter.2 fun a => hb' a a.2 ht
  choose f hf hfr using hbad
  have hsup : iSup f < κ.ord := iSup_lt_of_lt_cof (by rwa [hκ.cof_ord]) hf
  obtain ⟨-, c, hc, hr⟩ := hP _ hsup
  obtain ⟨b, hbB, hbc⟩ := hb c hc
  exact hfr ⟨b, hbB⟩ ((hbc.trans hr).trans
    (gfpApprox_anti_right _ (le_ciSup (bddAbove_of_small (s := Set.range f)) ⟨b, hbB⟩)))

theorem rank_lt_ord {κ : Cardinal.{0}} (hκ : κ.IsRegular) (h : ∀ s ∈ M.adm, HasBasisBelow M κ s)
    {s : S} (hs : s ∉ V M) : rank M s < κ.ord := by
  rw [← gfpApprox_eq_V M hκ (Set.subset_univ _) fun s _ => h s, gfpApprox] at hs
  simp only [Set.univ_inter, Set.iInf_eq_iInter, Set.mem_iInter, not_forall] at hs
  obtain ⟨o, ho, hs⟩ := hs
  exact (csInf_le' hs).trans_lt ho

end

namespace Examples.Descent

/-- Each member of a linear order may step to any smaller one. -/
def M (S : Type) [LinearOrder S] : ChoiceSys S S := ⟨Set.univ, fun s c => c < s, fun _ c => {c}⟩

theorem mem_gfpApprox_iff {S : Type} [LinearOrder S] [WellFoundedLT S] (a : Ordinal.{0}) (s : S) :
    s ∈ gfpApprox (P (M S)) Set.univ a ↔ a ≤ typein (α := S) (· < ·) s := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
  rw [gfpApprox]
  simp only [Set.univ_inter, Set.iInf_eq_iInter, Set.mem_iInter]
  constructor
  · intro h
    by_contra hlt
    obtain ⟨-, c, hc, hr⟩ := h _ (not_le.1 hlt)
    exact ((ih _ (not_le.1 hlt) c).1 (hr rfl)).not_gt ((typein_lt_typein _).2 hc)
  · intro h b hb
    obtain ⟨c, hc⟩ := typein_surj (α := S) (· < ·) ((hb.trans_le h).trans (typein_lt_type _ s))
    exact ⟨trivial, c, (typein_lt_typein (· < ·)).1 (hc ▸ hb.trans_le h),
      Set.singleton_subset_iff.2 ((ih b hb c).2 hc.ge)⟩

theorem closure_eq_ord {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    (∀ s, #{c | (M κ.ord.ToType).en s c} < κ) ∧ ∀ a : Ordinal.{0},
      gfpApprox (P (M κ.ord.ToType)) Set.univ a = V (M κ.ord.ToType) ↔ κ.ord ≤ a := by
  have hmenu : ∀ s, #{c | (M κ.ord.ToType).en s c} < κ := fun s => by
    simpa using! mk_Iio_lt s (by simp)
  have hV := gfpApprox_eq_V (M κ.ord.ToType) hκ (Set.subset_univ _) fun s _ _ =>
    ⟨{c | (M κ.ord.ToType).en s c}, hmenu s, fun _ => id, fun c hc => ⟨c, hc, subset_rfl⟩⟩
  refine ⟨hmenu, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    obtain ⟨s, hs⟩ := typein_surj (α := κ.ord.ToType) (· < ·) (by simpa using hlt : a < _)
    have := (mem_gfpApprox_iff a s).2 hs.ge
    rw [h, ← hV, mem_gfpApprox_iff, hs] at this
    exact hlt this
  · exact ((gfpApprox_anti_right _ h).trans hV.le).antisymm
      (le_gfpApprox_of_mem_fixedPoints _ (P _).map_gfp (Set.subset_univ _) _)

end Examples.Descent

end Cascade.ChoiceSystem.Simulation
