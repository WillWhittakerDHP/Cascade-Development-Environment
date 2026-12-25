import CascadeMemory.Correspondence.Harel.Configurations

/-!
# When a result question is not a present-configuration question

`stepS` reads a status: the configuration and whether `β` occurs in this step (a fragment of Harel–Naamad's status).

* With the configuration determined as `(C, G)` and the occurrence of `β` open, every question about the
  configuration is determined while "in `B` after the step?" is not (`config_determined_result_open`).
* That result question does not factor through the configuration (`result_not_config_question`), and
  no update of the configuration image computes the statuses in which `β` fires (`no_update_from_config`).
* Evidence of the event settles it without changing the configuration family (`event_evidence_settles`).
-/

namespace Cascade.Correspondence.Harel.Configurations

open Cascade Cascade.Answer Cascade.Family Cascade.Sufficiency

/-- A status: the bearer's configuration and whether `β` occurs in this step. -/
abbrev Status := Cfg × Bool

/-- The step on statuses: `β` acts only if it occurs; otherwise nothing changes. -/
def stepS (s : Configurations.Status) : Cfg × Bool := if s.2 then stepβ s.1 else (s.1, false)

def afterBS (s : Configurations.Status) : Bool := inB (stepS s).1
def firedS (s : Configurations.Status) : Prop := (stepS s).2 = true

instance : DecidablePred firedS := fun s => by unfold firedS; infer_instance

/-- The configuration is `(C, G)`; whether `β` occurs is open. -/
def Γev : Set Configurations.Status := {s | s.1 = (.C, .G)}

theorem config_determined_result_open :
    (∀ {A : Type} (q : Cfg → A), Answer.Field.Determined Γev (fun s => q s.1) (q (.C, .G))) ∧
      Answer.Field Γev afterBS = {true, false} := by
  refine ⟨fun q => ⟨⟨((.C, .G), true), rfl⟩, fun s hs => by
    show q s.1 = _; rw [show s.1 = _ from hs]⟩, ?_⟩
  ext b
  simp only [Answer.Field, Set.mem_image, Γev, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨c, e⟩, h, rfl⟩
    simp only at h; subst h
    cases e <;> simp [afterBS, stepS, stepβ, inB]
  · rintro (rfl | rfl)
    · exact ⟨((.C, .G), true), rfl, rfl⟩
    · exact ⟨((.C, .G), false), rfl, rfl⟩

theorem result_not_config_question :
    ¬ ∃ q' : Cfg → Bool, SuffOn Set.univ afterBS Prod.fst q' := by
  rintro ⟨q', h⟩
  have h1 := h ((.C, .G), true) trivial
  have h2 := h ((.C, .G), false) trivial
  simp only at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

theorem no_update_from_config :
    ¬ ∃ Φ : Set Cfg → Set Cfg, ∀ Γ ⊆ (Set.univ : Set Configurations.Status),
      Φ (Prod.fst '' Γ) = Prod.fst '' restrict Γ firedS := by
  rw [image_update_iff]
  intro h
  have := (h ((.C, .G), true) trivial ((.C, .G), false) trivial rfl).mp (by decide)
  exact absurd this (by decide)

theorem event_evidence_settles :
    Prod.fst '' restrict Γev (fun s => s.2 = true) = Prod.fst '' Γev ∧
      Answer.Field.Determined (restrict Γev (fun s => s.2 = true)) afterBS true ∧
      Answer.Field.Determined (restrict Γev (fun s => s.2 = false)) afterBS «false» := by
  refine ⟨?_, ⟨⟨((.C, .G), true), rfl, rfl⟩, ?_⟩, ⟨⟨((.C, .G), false), rfl, rfl⟩, ?_⟩⟩
  · ext c
    simp only [Set.mem_image, restrict, Γev, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, ⟨hs, -⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨(s.1, true), ⟨hs, rfl⟩, rfl⟩
  · rintro ⟨c, e⟩ ⟨hc, he⟩
    simp only [Γev] at hc he; simp only [Set.mem_ofPred_eq] at hc; subst hc; subst he; rfl
  · rintro ⟨c, e⟩ ⟨hc, he⟩
    simp only [Γev] at hc he; simp only [Set.mem_ofPred_eq] at hc; subst hc; subst he; rfl

end Cascade.Correspondence.Harel.Configurations
