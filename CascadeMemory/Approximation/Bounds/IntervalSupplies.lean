import Cascade.Approximation
import Cascade.Reference.Varying
import Mathlib.Data.Fintype.Basic

/-!
# Bounds given by two interval supplies

A family of interpretations is bounded inside and outside by the families of two interval supplies `V` and `W`.  For a
question in the extremal class of both, three extreme evaluations of each give the two verdicts, and comparing
their answers by `evalBounds` gives a bounded answer (`evalIntervals`), with the contract of the listed evaluator
(`evalIntervals_contract`).  When the first family is inside the second and the outcome is not exact, the two have
different fields, and every answer set between these is the field of a family between them
(`Cascade.Approximation.field_attained`).  Nesting is a comparison of the two tables when there are no constraints
(`family_subset_iff`).
-/

set_option autoImplicit false

namespace Cascade.Approximation.Bounds.IntervalSupplies
open Cascade.Language Cascade.Answer

variable {σ : Signature} [DecidableEq σ.rel] {V W : IntervalSpec σ}

theorem family_subset_iff (hV : V.constraints = []) (hW : W.constraints = []) : V.family ⊆ W.family ↔
    (∀ s, V.known.dom s ⊆ W.known.dom s ∧ W.known.dom s ⊆ V.known.dom s) ∧ V.known.const = W.known.const ∧
      (∀ r, W.known.holds r ⊆ V.known.holds r) ∧
      (∀ r, V.known.holds r ⊆ (W.withOpen W.openTuples).holds r) ∧
      ∀ p ∈ V.openTuples, p.2 ∈ (W.withOpen W.openTuples).holds p.1 := by
  constructor
  · intro h
    have h1 : V.known.toInterp ∈ W.family := h ⟨⟨rfl, rfl, fun _ _ => id, V.lo_up⟩, by simp [hV]⟩
    have h2 : (V.withOpen V.openTuples).toInterp ∈ W.family :=
      h ⟨V.withOpen_mem_interval (mem_subsets (List.Sublist.refl _)), by simp [hV]⟩
    obtain ⟨⟨hd, hc, hl, -⟩, -⟩ := h1
    have hu := h2.1.2.2.2
    refine ⟨fun s => ⟨fun e he => ?_, fun e he => ?_⟩, hc, fun r es => hl r es, fun r es he => ?_, fun p hp => ?_⟩
    · exact (congrFun hd s).le he
    · exact (congrFun hd s).ge he
    · exact (W.mem_withOpen_holds _ r es).2 (hu r es ((V.mem_withOpen_holds _ r es).2 (.inl he)))
    · exact (W.mem_withOpen_holds _ _ _).2 (hu _ _ ((V.mem_withOpen_holds _ _ _).2 (.inr hp)))
  · rintro ⟨hd, hc, hl, hk, ho⟩ J ⟨⟨h1, h2, h3, h4⟩, -⟩
    refine ⟨⟨h1.trans ?_, h2.trans hc, fun r es h => h3 r es (hl r h), fun r es h => ?_⟩, by simp [hW]⟩
    · funext s
      exact Set.Subset.antisymm (hd s).1 (hd s).2
    · exact (W.mem_withOpen_holds _ r es).1 ((h4 r es h).elim (fun h => hk r h) fun h => ho _ h)

/-- Nesting is decided by comparing the tables when the denotations are known to agree outside a finite list. -/
def decidableNested [Fintype σ.sort] [Fintype σ.rel] (hV : V.constraints = []) (hW : W.constraints = [])
    (ns : List ℕ) (h : ∀ c ∉ ns, V.known.const c = W.known.const c) : Decidable (V.family ⊆ W.family) :=
  haveI : Decidable (V.known.const = W.known.const) :=
    decidable_of_iff (∀ c ∈ ns, V.known.const c = W.known.const c)
      ⟨fun h' => funext fun c => if hc : c ∈ ns then h' c hc else h c hc, fun e _ _ => congrFun e _⟩
  decidable_of_iff _ (family_subset_iff hV hW).symm

/-- The answers a verdict leaves possible, as a list. -/
def answers (v : Cascade.Verdict) : List Ans := [.yes, .no, .inapplicable].filter v.toPoss.has

/-- **Bounds from two interval supplies**: the extremal verdict of each, compared as the listed evaluator compares its
two lists, or `inconsistent` when the first family is not inside the second.  It declines outside the extremal class. -/
def evalIntervals (V W : IntervalSpec σ) [Decidable (V.family ⊆ W.family)] (q : Language.Question σ) :
    Option (Bounded Ans) :=
  match V.extremalVerdict q, W.extremalVerdict q with
  | some v, some w => some (if V.family ⊆ W.family then evalBounds (answers v) (answers w) id else .inconsistent)
  | _, _ => none

omit [DecidableEq σ.rel] in
theorem setOf_answers (q : Language.Question σ) (Γ : Set (Interp σ ℕ)) : setOf (answers (q.verdict Γ)) = q.field Γ := by
  ext a
  rw [Language.Question.verdict, setOf, Set.mem_ofPred_eq, answers, Cascade.Verdict.toPoss_ofPoss, List.mem_filter,
    q.poss_has_iff]
  exact and_iff_right (by cases a <;> decide)

theorem sound_field {M A : Type} {Γ : Set M} {q : M → A} : ∀ {b : Bounded A}, b.Sound (Field Γ q) id → b.Sound Γ q := by
  have e : Field (Field Γ q) id = Field Γ q := Set.image_id _
  rintro ((_ | a | l) | a | ⟨l, p⟩ | _) h
  · exact Set.image_eq_empty.1 h
  · exact ⟨h.1.of_image, fun m hm => h.2 _ ⟨m, hm, rfl⟩⟩
  · obtain ⟨h, _, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, hn⟩ := h
    exact ⟨e ▸ h, m, hm, m', hm', hn⟩
  · exact e.symm.subset.trans h
  · exact ⟨h.1.trans e.subset, e.symm.subset.trans h.2⟩
  · exact h

variable [Decidable (V.family ⊆ W.family)] {q : Language.Question σ}

theorem evalIntervals_isSome_iff :
    (evalIntervals V W q).isSome ↔ V.extremalApplies q = true ∧ W.extremalApplies q = true := by
  unfold evalIntervals IntervalSpec.extremalVerdict
  split_ifs <;> simp_all

theorem evalIntervals_contract {b : Bounded Ans} (h : evalIntervals V W q = some b) :
    (b = .inconsistent ↔ ¬ V.family ⊆ W.family) ∧ (∀ Γ, Bounds V.family Γ W.family → b.Sound Γ q.answer) ∧
      (V.family ⊆ W.family → ((∃ v, b = .exact v) ↔ q.field V.family = q.field W.family)) := by
  unfold evalIntervals at h
  split at h
  on_goal 2 => cases h
  rename_i v w hv hw
  obtain rfl := V.extremalVerdict_eq hv
  obtain rfl := W.extremalVerdict_eq hw
  cases h
  by_cases hVW : V.family ⊆ W.family
  · have hb {Γ} (h : Bounds V.family Γ W.family) :
        Bounds (setOf (answers (q.verdict V.family))) (q.field Γ) (setOf (answers (q.verdict W.family))) := by
      rw [setOf_answers, setOf_answers]
      exact field_bounds h q.answer
    have hs := (hb ⟨le_rfl, hVW⟩).1.trans (hb ⟨le_rfl, hVW⟩).2
    rw [if_pos hVW]
    refine ⟨?_, fun Γ h => sound_field (evalBounds_sound (hb h) id), fun _ => ?_⟩
    · rw [evalBounds_inconsistent_iff]
      exact not_congr (iff_of_true (fun _ h => hs h) hVW)
    · rw [evalBounds_exact_iff (fun _ h => hs h), setOf_answers, setOf_answers, Field, Field, Set.image_id,
        Set.image_id]
  · rw [if_neg hVW]
    exact ⟨by simp [hVW], fun Γ h => absurd (h.1.trans h.2) hVW, fun h => absurd h hVW⟩

end Cascade.Approximation.Bounds.IntervalSupplies
