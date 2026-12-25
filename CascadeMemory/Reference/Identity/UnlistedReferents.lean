import Cascade.Answer.Field
import Cascade.Observation
import Cascade.Reference.Supplier
import CascadeMemory.Reference.Identity.JointReference

/-!
# Referents outside the list

A record of which listed candidate a description denotes, if any, is the referent `r : Option K` filtered by a list
`L : K → Bool`.  If something is unlisted, the record does not say whether there is a bearer; if two things are, it does
not say whether two descriptions with bearers have the same one; and with one listed candidate left, it can remain open
whether that is the bearer (`listed_view_limits`).

An input of the reference language admits no referent outside the candidate lists.  Without constraints and reports,
and with no candidate list empty, each listed referent is possible (`ref_field`), so whether `d` denotes is open exactly
when its list has both a bearer and nothing (`denotes_possible`): a token that stands for an unlisted bearer is told
apart from nothing.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.UnlistedReferents
open Cascade.Answer (Field)
open Cascade.Observation (Resolves)

theorem listed_view_limits {K : Type} {L : K → Bool} {c u v : K} (hc : L c = true) (hu : L u = false)
    (hv : L v = false) (huv : u ≠ v) :
    ¬ Resolves Set.univ (Option.filter L) Option.isSome ∧
      ¬ Resolves {p : Option K × Option K | p.1.isSome ∧ p.2.isSome} (fun p => (p.1.filter L, p.2.filter L))
        (fun p => p.1 = p.2) ∧
      ({k | L k = true ∧ some k ∈ ({some c, some u} : Set (Option K))} = {c} ∧
        Field.Underdetermined {some c, some u} (· = some c)) := by
  have hcu : u ≠ c := by rintro rfl; simp [hc] at hu
  refine ⟨fun h => ?_, fun h => ?_, ?_, some c, by simp, some u, by simp, by simp [hcu]⟩
  · simpa using h (some u) trivial none trivial (by simp [Option.filter, hu])
  · simpa [huv] using h (some u, some u) (by simp) (some u, some v) (by simp) (by simp [Option.filter, hu, hv])
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Option.some.injEq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hk, h⟩ => h.resolve_right (by rintro rfl; simp [hu] at hk), by rintro rfl; exact ⟨hc, .inl rfl⟩⟩

variable {A : Atoms} {I : InputA}

theorem ref_field (hc : I.constraints = []) (hr : I.reports = []) (hne : ∀ d, I.candOf d ≠ []) (d : ℕ) :
    Field {W | AdmissibleA A I W} (·.ref d) = {o | o ∈ I.candOf d} := by
  rw [show (fun W : World => W.ref d) = Function.eval d ∘ World.ref from rfl, Field.comp]
  exact (congrArg _ (JointReference.field_ref hc hr)).trans
    (Set.eval_image_univ_pi (Set.univ_pi_nonempty_iff.2 fun e => List.exists_mem_of_ne_nil _ (hne e)))

theorem denotes_possible (hc : I.constraints = []) (hr : I.reports = []) (hne : ∀ d, I.candOf d ≠ []) (d : ℕ) :
    (PossibleAnsA A I ⟨.tt, .denotes (.d d)⟩ .yes ↔ ∃ b, some b ∈ I.candOf d) ∧
      (PossibleAnsA A I ⟨.tt, .denotes (.d d)⟩ .no ↔ none ∈ I.candOf d) ∧
      ¬ PossibleAnsA A I ⟨.tt, .denotes (.d d)⟩ .inapplicable := by
  have h (o) : o ∈ I.candOf d ↔ ∃ W, AdmissibleA A I W ∧ W.ref d = o := (Set.ext_iff.1 (ref_field hc hr hne d) o).symm
  simp only [h, PossibleAnsA, answerOfA, fsemA, Tm.eval, if_true]
  refine ⟨⟨fun ⟨W, hW, e⟩ => ?_, fun ⟨b, W, hW, e⟩ => ⟨W, hW, by simp [e]⟩⟩,
    ⟨fun ⟨W, hW, e⟩ => ⟨W, hW, ?_⟩, fun ⟨W, hW, e⟩ => ⟨W, hW, by simp [e]⟩⟩, fun ⟨W, _, e⟩ => ?_⟩
  · cases hb : W.ref d with
    | none => simp [hb] at e
    | some b => exact ⟨b, W, hW, hb⟩
  · by_contra h'; simp [h'] at e
  · split_ifs at e

end Cascade.Reference.Identity.UnlistedReferents
