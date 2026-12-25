import CascadeMemory.RankedRuns.ChangeVersusError.PresentReadings
import CascadeMemory.Inquiry.ChangeVersusRevision.Boundaries

/-!
# When "changed" and "wrong" agree about the present

For two reports, `ψ` and then `φ`, "changed" leaves the end states of the cheapest steps from `ψ` into `φ`
(`changed_present`) and, if the error cost of `ψ` is finite, "wrong" those of the cheapest steps from outside `ψ`
(`wrong_present`). In that case the two differ about the present if staying is the only free step, some allowed step
leads from `ψ` into `φ`, and none leads from `ψ` to some state of `φ` outside `ψ` (`present_ne_of_forbidden`); they can
also differ when no step is forbidden (`Limits.Graded.changed_vs_wrong_present`). For any number of reports about one
part of a subject whose parts the law charges separately, every reading of finite cost leaves the other part to its own
cheapest runs (`image_snd_bestWith`).

A law that only permits or forbids and permits staying in every state, followed by a satisfiable report made
infallible, is update with the fallback revision `reviseFB` when the earlier report can be doubted at a finite price
other than `0` (`presentRec_eq_reviseFB`). When the earlier report cannot be doubted and some permitted step fits both
reports, it is plain `update`, whether or not the law permits staying (`presentRec_eq_update`). With three reports the
ranking and `reviseFB` can differ (`presentRec_ne_reviseFB`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

namespace TwoReport

variable {W : Type*} {c : W → W → ℕ∞} {ψ φ : Set W} {eψ eφ : ℕ∞}

theorem present_bestWith {A B : Set W} {F : Finset Bool} (he : errCost (reports ψ φ eψ eφ) F ≠ ⊤)
    (hF : ∀ h, Consistent (reports ψ φ eψ eφ) h F ↔ h 0 ∈ A ∧ h 1 ∈ B) :
    (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) F = {b ∈ B | ∃ a ∈ A, c a b = gap c A B} := by
  rw [image_one]
  ext b
  simp only [mem_bestWith, hF, run2_zero, run2_one, ENat.add_le_add_iff_right he, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, h⟩
    exact ⟨hb, a, ha, (le_iInf fun p => h _ _ p.2).antisymm (gap_le ha hb)⟩
  · rintro ⟨hb, a, ha, h⟩
    exact ⟨a, ⟨ha, hb⟩, fun a' b' h' => h.le.trans (gap_le h'.1 h'.2)⟩

theorem changed_present : (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) ∅ =
    {b ∈ φ | ∃ a ∈ ψ, c a b = gap c ψ φ} :=
  present_bestWith (by simp [errCost]) fun h => by simp [consistent_two]

theorem wrong_present (he : eψ ≠ ⊤) : (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) {false} =
    {b ∈ φ | ∃ a ∈ ψᶜ, c a b = gap c ψᶜ φ} :=
  present_bestWith (by rwa [errCost_false]) fun h => by simp [consistent_two]

theorem wrong_present_of_refl (he : eψ ≠ ⊤) (hc : ∀ a b, c a b = 0 ↔ a = b) (hne : (φ \ ψ).Nonempty) :
    (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) {false} = φ \ ψ := by
  obtain ⟨w, hw⟩ := hne
  rw [wrong_present he, gap_eq_zero_of_refl (fun w => (hc w w).2 rfl) hw.2 hw.1]
  ext b
  simp [hc]

theorem present_ne_of_forbidden (he : eψ ≠ ⊤) (hc : ∀ a b, c a b = 0 ↔ a = b) {b : W} (hb : b ∈ φ \ ψ)
    (hf : ∀ a ∈ ψ, c a b = ⊤) (hd : gap c ψ φ < ⊤) :
    (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) ∅ ≠
      (fun h : Run W 1 => h 1) '' bestWith (law c) (reports ψ φ eψ eφ) {false} := by
  rw [changed_present, wrong_present_of_refl he hc ⟨b, hb⟩]
  intro h
  obtain ⟨-, a, ha, h'⟩ := h ▸ hb
  exact hd.ne (h' ▸ hf a ha)

end TwoReport

namespace Limits.Graded

open TwoReport

/-- Staying free, `0 → 1` costs `1`, every other change costs `5`; nothing is forbidden. -/
def g (a b : Fin 3) : ℕ∞ := if a = b then 0 else if a = 0 ∧ b = 1 then 1 else 5

abbrev ψ : Set (Fin 3) := {w | w = 0}
abbrev φ : Set (Fin 3) := {w | w ≠ 0}

theorem changed_vs_wrong_present :
    (fun h : Run (Fin 3) 1 => h 1) '' bestWith (law g) (reports ψ φ 2 2) ∅ = {1} ∧
      (fun h : Run (Fin 3) 1 => h 1) '' bestWith (law g) (reports ψ φ 2 2) {false} = φ := by
  rw [image_one, image_one]
  constructor <;> ext w <;>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_bestWith, consistent_two,
      run2_zero, run2_one, errCost_empty, errCost_false, g] <;> revert w <;> decide

end Limits.Graded

section Uncoupled

variable {A B J : Type*} {n : ℕ}

theorem image_snd_bestWith (cA : Law A n) (cB : Law B n) (t : J → Fin (n + 1))
    (S : J → Set A) (e : J → ℕ∞) (F : Finset J) {h₀ : Run (A × B) n}
    (hF : Consistent (fun j => ⟨t j, Prod.fst ⁻¹' S j, e j⟩) h₀ F)
    (hfin : cost (fun i w w' => cA i w.1 w'.1 + cB i w.2 w'.2) (fun j => ⟨t j, Prod.fst ⁻¹' S j, e j⟩) h₀ F < ⊤) :
    (fun h : Run (A × B) n => Prod.snd ∘ h) ''
        bestWith (fun i w w' => cA i w.1 w'.1 + cB i w.2 w'.2) (fun j => ⟨t j, Prod.fst ⁻¹' S j, e j⟩) F =
      {g | ∀ g', stepCost cB g ≤ stepCost cB g'} := by
  set r : J → Report (A × B) n := fun j => ⟨t j, Prod.fst ⁻¹' S j, e j⟩
  have hcost (a : Run A n) (b : Run B n) :
      cost (fun i w w' => cA i w.1 w'.1 + cB i w.2 w'.2) r (fun i => (a i, b i)) F =
      stepCost cA a + errCost r F + stepCost cB b := by
    simp only [cost, stepCost, Finset.sum_add_distrib, add_right_comm]
  ext g
  constructor
  · rintro ⟨h, ⟨hh, hb⟩, rfl⟩ g'
    have h1 := hb (fun i => ((h i).1, g' i)) hh
    have h2 := (hb _ hF).trans_lt hfin
    erw [hcost (Prod.fst ∘ h) (Prod.snd ∘ h)] at h1 h2
    erw [hcost (Prod.fst ∘ h) g'] at h1
    exact (ENat.add_le_add_iff_left (ENat.add_lt_top.1 h2).1.ne).1 h1
  · intro hg
    have : Nonempty {h : Run (A × B) n // Consistent r h F} := ⟨⟨h₀, hF⟩⟩
    obtain ⟨⟨h, hh⟩, hm⟩ := ciInf_mem fun h : {h : Run (A × B) n // Consistent r h F} => stepCost cA (Prod.fst ∘ h.1)
    refine ⟨fun i => ((h i).1, g i), ⟨hh, fun h' hh' => ?_⟩, rfl⟩
    erw [hcost (Prod.fst ∘ h) g, hcost (Prod.fst ∘ h') (Prod.snd ∘ h')]
    exact add_le_add (add_le_add (hm.le.trans (iInf_le (fun h : {h : Run (A × B) n // Consistent r h F} =>
      stepCost cA (Prod.fst ∘ h.1)) ⟨h', hh'⟩)) le_rfl) (hg _)

end Uncoupled

section Recency

open Inquiry.ChangeVersusRevision (reviseFB update)
open _root_.Organization.Incidence (exImg)

open Classical in
theorem presentRec_eq_reviseFB {W : Type} {τ : W → W → Prop} (hτ : ∀ w, τ w w) (A : Set W) {φ : Set W}
    (hφ : φ.Nonempty) {e : ℕ∞} (h0 : e ≠ 0) (ht : e ≠ ⊤) (e' : ℕ∞) :
    presentRec (TwoReport.law fun w w' => if τ w w' then 0 else ⊤) [⟨0, A, e⟩] ⟨1, φ, e'⟩ = reviseFB (exImg τ A) φ := by
  have hr (a b : W) : rankRec (TwoReport.law fun w w' => if τ w w' then 0 else ⊤) [⟨0, A, e⟩] ⟨1, φ, e'⟩
      (TwoReport.run2 a b) = if τ a b ∧ b ∈ φ then (if a ∈ A then 0 else e) else ⊤ := by
    by_cases h1 : τ a b <;> by_cases h2 : b ∈ φ <;> by_cases h3 : a ∈ A <;>
      simp [rankRec, rankSeq, stepCost, TwoReport.law, pen, h1, h2, h3]
  have hmem (a b : W) : TwoReport.run2 a b ∈ bestRec (TwoReport.law fun w w' => if τ w w' then 0 else ⊤)
      [⟨0, A, e⟩] ⟨1, φ, e'⟩ ↔ ∀ a' b', (if τ a b ∧ b ∈ φ then (if a ∈ A then 0 else e) else ⊤) ≤
        if τ a' b' ∧ b' ∈ φ then (if a' ∈ A then 0 else e) else (⊤ : ℕ∞) := by
    simp only [bestRec, Set.mem_ofPred_eq, ← hr]
    exact ⟨fun H a' b' => H _, fun H h' => by rw [← TwoReport.run2_eta h']; exact H _ _⟩
  rw [presentRec, show Fin.last 1 = 1 from rfl, TwoReport.image_one]
  ext b
  simp only [Set.mem_ofPred_eq, hmem, reviseFB]
  obtain ⟨w, hw⟩ := hφ
  split_ifs with hn
  · obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := hn
    constructor
    · rintro ⟨a, H⟩
      have := H x y
      simp only [hxy, hy, hx, and_self, if_true, nonpos_iff_eq_zero] at this
      split_ifs at this with h1 h2
      · exact ⟨⟨a, h2, h1.1⟩, h1.2⟩
      · exact absurd this h0
      · exact absurd this (by simp)
    · rintro ⟨⟨a, ha, hab⟩, hb⟩
      exact ⟨a, fun _ _ => by simp [ha, hab, hb]⟩
  · constructor
    · rintro ⟨a, H⟩
      by_contra hb
      have := H w w
      rw [if_neg fun h => hb h.2, if_pos ⟨hτ w, hw⟩, top_le_iff] at this
      split_ifs at this
      · exact absurd this (by simp)
      · exact ht this
    · refine fun hb => ⟨b, fun a' b' => ?_⟩
      have hbA : b ∉ A := fun h => hn ⟨b, ⟨b, h, hτ b⟩, hb⟩
      rw [if_pos ⟨hτ b, hb⟩, if_neg hbA]
      split_ifs with h1 h2
      · exact absurd ⟨b', ⟨a', h2, h1.1⟩, h1.2⟩ hn
      · exact le_rfl
      · exact le_top

open Classical in
theorem presentRec_eq_update {W : Type} {τ : W → W → Prop} {A φ : Set W} (h : (update τ A φ).Nonempty) (e' : ℕ∞) :
    presentRec (TwoReport.law fun w w' => if τ w w' then 0 else ⊤) [⟨0, A, ⊤⟩] ⟨1, φ, e'⟩ = update τ A φ := by
  have hr (a b : W) : rankRec (TwoReport.law fun w w' => if τ w w' then 0 else ⊤) [⟨0, A, ⊤⟩] ⟨1, φ, e'⟩
      (TwoReport.run2 a b) = if a ∈ A ∧ τ a b ∧ b ∈ φ then 0 else ⊤ := by
    by_cases h1 : τ a b <;> by_cases h2 : b ∈ φ <;> by_cases h3 : a ∈ A <;>
      simp [rankRec, rankSeq, stepCost, TwoReport.law, pen, h1, h2, h3]
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := h
  rw [presentRec, show Fin.last 1 = 1 from rfl, TwoReport.image_one]
  ext b
  constructor
  · rintro ⟨a, H⟩
    have := H (TwoReport.run2 x y)
    rw [hr a b, hr x y, if_pos (c := x ∈ A ∧ τ x y ∧ y ∈ φ) ⟨hx, hxy, hy⟩] at this
    split_ifs at this with h
    · exact ⟨⟨a, h.1, h.2.1⟩, h.2.2⟩
    · simp at this
  · rintro ⟨⟨a, ha, hab⟩, hb⟩
    exact ⟨a, fun h' => by rw [hr a b, if_pos ⟨ha, hab, hb⟩]; exact zero_le⟩

theorem presentRec_ne_reviseFB :
    presentRec (fun i => i.elim0 : Law (Fin 3) 0) [⟨0, {0}, 1⟩, ⟨0, {2}, 1⟩] ⟨0, {0, 1}, 1⟩ = {0} ∧
      reviseFB (reviseFB {0} {2}) {0, 1} = ({0, 1} : Set (Fin 3)) := by
  constructor
  · ext w
    simp only [presentRec, bestRec, rankRec, rankSeq, stepCost, pen, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_image,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    revert w; decide
  · simp [reviseFB, Set.Nonempty]

end Recency

end Cascade.RankedRuns
