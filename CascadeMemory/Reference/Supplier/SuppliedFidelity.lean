import Cascade.Answer.Readings
import CascadeMemory.Support.Relevance.QuestionRelevance
import CascadeMemory.Support.Separation.Transfer

/-!
# Fidelity of supplied structural relations, relative to a question

The suppliers of the structural relations are the readings of a space whose members are the situations that meet the
candidate lists, existence and the reports (`supplierSpace`).  A pair of a key and a bearer is essential at a situation
when changing the supplier there alone can change what the situation contributes.  The essential pairs are the least set
determining the contribution, and each has a relevant key and a bearer that the situation refers to
(`isLeast_essentialAt`, `essentialAt_mem`).  Given lower and upper bounds on the relations, a supplier within them at
the essential pairs has the verdict of every such choice of suppliers, situation by situation, exactly when each
possible answer is forced (`adequate_iff_forced`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open Cascade.Support.Relevance Cascade.Support.Separation.Transfer Cascade.Answer.Readings

variable (I : InputA) (q : Question)

open Classical in
/-- What a situation contributes under a supplier: its answer if the constraints hold there, else nothing. -/
noncomputable def contribution (W : World) (x : Key × ℕ → Prop) : Option Ans :=
  if ∀ c ∈ I.constraints, premA (.ofHolds fun k b => x (k, b)) I c W then
    some (answerOfA (.ofHolds fun k b => x (k, b)) I q W) else none

/-- Two suppliers that differ only at the pair give `W` different contributions. -/
def EssentialAt (W : World) (p : Key × ℕ) : Prop := Flip Set.univ (contribution I q W) p

/-- The reading space of a question over suppliers, with bounds `lo` and `hi` judged at the essential pairs. -/
noncomputable def supplierSpace (lo hi : World → Key → ℕ → Prop) : Space World Atoms Ans where
  base W := W ∈ baseA I
  within W A := ∀ k b, EssentialAt I q W (k, b) → (lo W k b → A.holds k b) ∧ (A.holds k b → hi W k b)
  cons W A := ∀ c ∈ I.constraints, premA A I c W
  ans W A := answerOfA A I q W

variable {I q} {W : World} {lo hi : World → Key → ℕ → Prop}

theorem determines_referents (W : World) :
    Determines Set.univ (contribution I q W) {p | p.1 ∈ relevantKeys I q ∧ ∃ d, W.ref d = some p.2} := by
  intro x _ y _ h
  have e (φ : Fml) (hφ : ∀ k ∈ φ.keys ++ lawKeys I.laws, k ∈ relevantKeys I q) :
      fsemA (.ofHolds fun k b => x (k, b)) I.nDesc W I.laws [] φ ↔
        fsemA (.ofHolds fun k b => y (k, b)) I.nDesc W I.laws [] φ :=
    fsemA_congr I.laws [] φ fun k hk d b hb => by simpa using Iff.of_eq (h (k, b) ⟨hφ k hk, d, hb⟩)
  have hc : (∀ c ∈ I.constraints, premA (.ofHolds fun k b => x (k, b)) I c W) ↔
      ∀ c ∈ I.constraints, premA (.ofHolds fun k b => y (k, b)) I c W :=
    forall₂_congr fun c hc => e c fun k hk => by
      simp only [relevantKeys, List.mem_append, List.mem_flatMap] at hk ⊢
      exact hk.imp (fun h => .inr ⟨c, hc, h⟩) id
  unfold contribution answerOfA
  classical exact if_congr hc (congrArg some (if_congr
    (e q.presup fun k hk => by simp only [relevantKeys, List.mem_append] at hk ⊢; tauto) (if_congr
      (e q.body fun k hk => by simp only [relevantKeys, List.mem_append] at hk ⊢; tauto) rfl rfl) rfl)) rfl

theorem essentialAt_mem {p : Key × ℕ} (h : EssentialAt I q W p) :
    p.1 ∈ relevantKeys I q ∧ ∃ d, W.ref d = some p.2 :=
  flip_mem_of_determines (determines_referents W) h

theorem isLeast_essentialAt (hW : W ∈ baseA I) :
    IsLeast {E | Determines Set.univ (contribution I q W) E} {p | EssentialAt I q W p} := by
  refine flip_least_of_finite ((relevantKeys I q).toFinset ×ˢ I.candBearers.toFinset)
    ((determines_referents W).mono ?_)
  rintro p ⟨hk, d, hd⟩
  simpa [hk] using ref_mem_candBearers' hW.1 hd

theorem mem_field_const {A : Atoms} {a : Ans} :
    a ∈ (supplierSpace I q lo hi).field (fun _ => A) ↔ PossibleAnsA A I q a := by
  rw [possibleAnsA_iff_mem_image, Space.field_mem_iff]
  exact ⟨fun ⟨W, hb, hc, h⟩ => ⟨W, ⟨hb, hc⟩, h⟩, fun ⟨W, ⟨hb, hc⟩, h⟩ => ⟨W, hb, hc, h⟩⟩

theorem semanticAnswerA_congr_essential {A A' : Atoms}
    (h : ∀ W ∈ baseA I, ∀ k b, EssentialAt I q W (k, b) → (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have of (A : Atoms) : (Atoms.ofHolds fun k b => A.holds k b) = A := Atoms.ext_holds fun k b => by simp
  have key W (hW : W ∈ baseA I) : contribution I q W (fun p => A.holds p.1 p.2) =
      contribution I q W fun p => A'.holds p.1 p.2 :=
    (isLeast_essentialAt hW).1 _ trivial _ trivial fun p hp => propext (h W hW p.1 p.2 hp)
  have mem (A : Atoms) (a : Ans) : PossibleAnsA A I q a ↔
      ∃ W ∈ baseA I, contribution I q W (fun p => A.holds p.1 p.2) = some a := by
    rw [possibleAnsA_iff_mem_image]
    refine exists_congr fun W => ?_
    simp only [contribution, of, Option.ite_none_right_eq_some, Option.some.injEq]
    exact and_assoc
  refine semanticAnswerA_eq_of_poss fun a => ?_
  rw [mem, mem]
  exact exists_congr fun W => and_congr_right fun hW => by rw [key W hW]

theorem adequate_iff_forced {A : Atoms} (hA : (supplierSpace I q lo hi).Relative fun _ => A) :
    (∀ M, (supplierSpace I q lo hi).Relative M → (supplierSpace I q lo hi).verdict M = semanticAnswerA A I q) ↔
      ∀ a, (supplierSpace I q lo hi).Possible a → (supplierSpace I q lo hi).Forced a := by
  rw [← Space.invariant_iff]
  refine ⟨Space.invariant_of_verdicts, fun h M hM => (Space.verdict_congr (h M _ hM hA)).trans ?_⟩
  exact congrArg Verdict.ofPoss (Poss.mk.injEq .. ▸ ⟨decide_eq_decide.2 mem_field_const,
    decide_eq_decide.2 mem_field_const, decide_eq_decide.2 mem_field_const⟩)

end Cascade.Reference
