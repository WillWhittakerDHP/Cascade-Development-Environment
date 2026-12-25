import CascadeMemory.AskScoped.ScopeReport.EighthRival
import CascadeMemory.Support.Comparisons.Menus

/-!
# The sufficient families of eight questions with one report

The families of premise sets that determine `yes` for the questions `witness s`, `s < 8`, are the members of `R₈`, each
once (`bijOn_yesFamily`).  The questions have one scope report (`witness_report`).
-/

set_option autoImplicit false

namespace Cascade.AskScoped.ScopeReport.Collisions

open Cascade.Answer
open Cascade.Support.Comparisons (F3 R₈ bits bits_fam fam_bits fam_mem)

/-- The sets of premises of `a`, among the first three, that determine `yes`. -/
def yesFamily (a : RelationalAsk) : Set F3 := {K | yesOn a (∑ j ∈ K, 2 ^ j.val) = true}

theorem yesFamily_witness {s : ℕ} (hs : s < 8) :
    yesFamily (witness s) = Support.Comparisons.fam (Finset.univ.filter fun j => s.testBit j) := by
  ext K
  have h : ∀ s < 8, ∀ K : F3, (∑ j ∈ K, 2 ^ j.val) < 8 ∧ (inR8 s (∑ j ∈ K, 2 ^ j.val) = true ↔
      2 ≤ K.card ∨ K.Nonempty ∧ K ⊆ Finset.univ.filter fun j => s.testBit j) := by decide
  rw [yesFamily, Set.mem_setOf_eq, witness_family s hs _ (h s hs K).1]
  exact (h s hs K).2

theorem bijOn_yesFamily : Set.BijOn (fun s => yesFamily (witness s)) (Set.Iio 8) R₈ := by
  have hb : ∀ s < 8, ∀ t < 8, (Finset.univ.filter fun j : Fin 3 => s.testBit j) =
      (Finset.univ.filter fun j : Fin 3 => t.testBit j) → s = t := by decide
  have hs : ∀ S : F3, ∃ s < 8, (Finset.univ.filter fun j : Fin 3 => s.testBit j) = S := by decide
  refine ⟨fun s h => ?_, fun s h t h' e => hb s h t h' ?_, fun U hU => ?_⟩
  · simp only [yesFamily_witness h, fam_mem]
  · simpa only [yesFamily_witness h, yesFamily_witness h', bits_fam] using congrArg bits e
  · obtain ⟨s, h, e⟩ := hs (bits U)
    exact ⟨s, h, by simp only [yesFamily_witness h, e, fam_bits hU]⟩

end Cascade.AskScoped.ScopeReport.Collisions
