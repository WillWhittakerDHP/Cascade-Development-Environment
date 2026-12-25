import CascadeMemory.Inquiry.Schema.Resolves
import Inquiry.Resolution

/-!
# Situations in which a schema predicts nothing

`Rel.AllResolve` asks about the situations left after each outcome, and says nothing of those that predict no outcome.
Accepting the absence of every outcome as a report of its own adds one outcome, `none` (`withSilence`).  The schema then
resolves the question exactly when it did before and the silent situations share one answer
(`allResolve_withSilence_iff`); silence can itself give the answer (`silence_can_resolve`).  For a schema that resolved
the question before, the silent situations share one answer exactly when reading the outcome, silence included, resolves
the question on the whole admissible family (`resolves_reading_iff`).  When the type of answers is nonempty, a schema
resolves exactly when the situations left by each outcome settle the partition issue of the answer
(`allResolve_iff_partIssue`).

When a situation accepts several answers there are two forms of covering: every acceptable answer survives under some
outcome, or each situation keeps one of its own (`covers_graph_iff`, `coversEach_not_coversAll`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Bridge.Rel

open Cascade.Observation (Resolves)
open _root_.Inquiry.Resolution (partIssue)

variable {W O A : Type} {Adm : W → Prop} {P : W → O → Prop} {ans : W → A}

/-- The schema with one more outcome, `none`, predicted where `P` predicts nothing.  It supposes that the absence of
every outcome would be noticed and accepted. -/
def withSilence (P : W → O → Prop) (w : W) (c : Option O) : Prop := c.elim (∀ o, ¬ P w o) (P w)

theorem withSilence_total (w : W) : ∃ c, withSilence P w c := by
  by_cases h : ∃ o, P w o
  · exact h.imp' some fun _ => id
  · exact ⟨none, not_exists.1 h⟩

theorem exists_selection [Nonempty O] (Adm : W → Prop) (P : W → O → Prop) : ∃ obs, Rel.Selection Adm P obs :=
  ⟨fun w => Classical.epsilon (P w), fun _ _ => Classical.epsilon_spec⟩

theorem allResolve_withSilence_iff :
    AllResolve Adm (withSilence P) ans ↔
      AllResolve Adm P ans ∧ Resolves {w | Adm w ∧ ∀ o, ¬ P w o} (fun _ => ()) ans := by
  rw [AllResolve, Option.forall, and_comm]
  refine and_congr_right fun _ => ⟨fun h w hw w' hw' _ => h _ _ ⟨w, hw.1, rfl, hw.2⟩ ⟨w', hw'.1, rfl, hw'.2⟩, ?_⟩
  rintro h _ _ ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
  exact h w ⟨hw, hp⟩ w' ⟨hw', hp'⟩ rfl

theorem resolves_reading_iff (h : AllResolve Adm P ans) {obs : W → Option O}
    (hobs : Rel.Selection Adm (withSilence P) obs) :
    Resolves {w | Adm w} obs ans ↔ Resolves {w | Adm w ∧ ∀ o, ¬ P w o} (fun _ => ()) ans := by
  have silent : ∀ w, Adm w → (∀ o, ¬ P w o) → obs w = none := fun w hw hn => by
    have := hobs w hw (withSilence_total w)
    cases e : obs w with
    | none => rfl
    | some o => rw [e] at this; exact (hn o this).elim
  refine ⟨fun hr w hw w' hw' _ => hr w hw.1 w' hw'.1 ((silent w hw.1 hw.2).trans (silent w' hw'.1 hw'.2).symm),
    fun hs w hw w' hw' he => ?_⟩
  exact allResolve_withSilence_iff.2 ⟨h, hs⟩ (obs w) _ _ ⟨w, hw, rfl, hobs w hw (withSilence_total w)⟩
    ⟨w', hw', rfl, he ▸ hobs w' hw' (withSilence_total w')⟩

theorem allResolve_iff_partIssue [Nonempty A] :
    AllResolve Adm P ans ↔ ∀ o, {w | Adm w ∧ P w o} ∈ partIssue ans := by
  refine forall_congr' fun o => ⟨fun h => ?_, ?_⟩
  · by_cases hn : ∃ w, Adm w ∧ P w o
    · obtain ⟨w, hw, hp⟩ := hn
      exact ⟨ans w, fun w' hw' => h _ _ ⟨w', hw'.1, rfl, hw'.2⟩ ⟨w, hw, rfl, hp⟩⟩
    · exact ⟨Classical.arbitrary A, fun w hw => (hn ⟨w, hw⟩).elim⟩
  · rintro ⟨b, hb⟩ _ _ ⟨w, hw, rfl, hp⟩ ⟨w', hw', rfl, hp'⟩
    exact (hb w ⟨hw, hp⟩).trans (hb w' ⟨hw', hp'⟩).symm

theorem silence_can_resolve :
    let P : Bool → Unit → Prop := fun w _ => w = true
    AllResolve (fun _ => True) (withSilence P) id ∧ ¬ ∀ w, ∃ o, P w o := by
  refine ⟨allResolve_withSilence_iff.2 ⟨?_, ?_⟩, by simp⟩
  · rintro _ _ _ ⟨w, _, rfl, rfl⟩ ⟨w', _, rfl, rfl⟩; rfl
  · simp [Resolves]

/-! ## Covering when several answers are acceptable -/

/-- Every answer acceptable in some admissible situation is acceptable in one that predicts an outcome. -/
def CoversAll (Adm : W → Prop) (P : W → O → Prop) (R : W → A → Prop) : Prop :=
  ∀ a, (∃ w, Adm w ∧ R w a) → ∃ w ∈ Dom Adm P, R w a

/-- Every admissible situation has an acceptable answer that is acceptable in one that predicts an outcome. -/
def CoversEach (Adm : W → Prop) (P : W → O → Prop) (R : W → A → Prop) : Prop :=
  ∀ w, Adm w → ∃ a, R w a ∧ ∃ w' ∈ Dom Adm P, R w' a

theorem covers_graph_iff :
    (CoversAll Adm P (fun w a => ans w = a) ↔ Covers Adm P ans) ∧
      (CoversEach Adm P (fun w a => ans w = a) ↔ Covers Adm P ans) := by
  have h : ∀ a, (∃ w ∈ Dom Adm P, ans w = a) ↔ ∃ o, Fld Adm P ans a o := fun a =>
    ⟨fun ⟨w, ⟨hw, o, hp⟩, e⟩ => ⟨o, w, hw, e, hp⟩, fun ⟨o, w, hw, e, hp⟩ => ⟨w, ⟨hw, o, hp⟩, e⟩⟩
  simp [CoversAll, CoversEach, Covers, h]

theorem coversEach_not_coversAll :
    let P : Bool → Unit → Prop := fun w _ => w = true
    let R : Bool → Bool → Prop := fun w a => w = false ∨ a = true
    CoversEach (fun _ => True) P R ∧ ¬ CoversAll (fun _ => True) P R := by
  simp [CoversEach, CoversAll, Dom]

end Cascade.Inquiry.Schema.Bridge.Rel
