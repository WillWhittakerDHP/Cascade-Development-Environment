import CascadeMemory.Reference.Supplier.ConstrainedIntervals
import CascadeMemory.Representatives.Verdicts.Basic
import Cascade.Examples.Supplied
import Cascade.Examples.SuppliedLanding

/-!
# When one supplier gives the verdict of a family of suppliers

A supplier gives the verdict of a family on a question exactly when it decides, as a representative, which
answers are possible (`semanticAnswerA_eq_over_iff`).  A member does so exactly when every answer possible at some
member is possible at it (`semanticAnswerA_eq_over_iff_of_mem`).

* The upper end of a consistent interval gives the verdict when the constraints read the structural relations
  positively, or only through assemblies `a(t) ↔ κ(t)` with an attribute that every report on it affirms, and no
  condition for an answer reads a structural relation, or such an attribute, negatively
  (`AtomInterval.upper_verdict`).
* The condition on the question is needed: over an interval, with no constraint and no report, a question that
  reads one class positively can have a verdict that no supplier gives (`DecidingMember.interval_exceeds_suppliers`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open Language Language.Referential

variable {𝒜 : Set Atoms} {A U : Atoms} {I : InputA} {q : Cascade.Question} {a : Ans}

theorem semanticAnswerA_eq_over_iff : semanticAnswerA U I q = semanticAnswerOver 𝒜 I q ↔
    Representatives.Decides (fun A => PossibleAnsA A I q) 𝒜 Set.univ (PossibleAnsA U I q) := by
  refine ⟨fun h a _ => ?_, fun h => ofPoss_eq_of_has fun a => ?_⟩
  · have h := Function.LeftInverse.injective Verdict.toPoss_ofPoss h
    exact (possSemOver_has 𝒜 I q a).symm.trans (h ▸ possSemA_has U I q a)
  · rw [possSemA_has, possSemOver_has]
    exact (h a trivial).symm

theorem semanticAnswerA_eq_over_iff_of_mem (hU : U ∈ 𝒜) : semanticAnswerA U I q = semanticAnswerOver 𝒜 I q ↔
    ∀ A ∈ 𝒜, ∀ a, PossibleAnsA A I q a → PossibleAnsA U I q a := by
  rw [semanticAnswerA_eq_over_iff, Representatives.member_decides_iff hU]
  simp

/-- A structural symbol may occur only positively, and so may an attribute to which `κ` assigns a relation:
its value `true` positively, its value `false` negatively. -/
def mayOccur (κ : ℕ → Option Key) (b : Bool) : RefRel → Bool
  | .ref | .exists_ => true
  | .attr a v => (κ a).isNone || v == b
  | _ => b

/-- The formula reads the structural relations, and the attributes to which `κ` assigns one, only positively. -/
def Rising (κ : ℕ → Option Key) (φ : Formula refSig) : Prop := ∀ b, (φ.occ b).all (mayOccur κ b) = true

variable {κ : ℕ → Option Key}

theorem Carries.of_rising (hle : ∀ k b, A.holds k b → U.holds k b) {φ : Formula refSig} (hφ : Rising κ φ) :
    Carries κ A U φ := by
  refine ⟨fun k => ⟨fun _ => hle k, fun hr => ?_⟩, fun a v ha p hr => ?_⟩
  · have := List.all_eq_true.1 (hφ _) _ hr
    cases k <;> simp [Key.rel, mayOccur] at this
  · have := List.all_eq_true.1 (hφ _) _ hr
    simpa [mayOccur, Option.isNone_iff_eq_none, ha] using this

theorem AtomInterval.upper_verdict {V : AtomInterval} (hV : V.Consistent)
    (hcons : ∀ c ∈ I.constraints, Rising κ (translate I.laws c) ∨ ∃ a, ∃ k ∈ κ a, ∃ t, c = assembly a k t)
    (hrep : ∀ r ∈ I.reports, κ r.attr ≠ none → r.claim = true)
    (hq : ∀ a, Rising κ ((translateQ I.laws q).condOf a)) :
    semanticAnswerA (⟨V.wholes, V.possible⟩ : AtomTable).toAtoms I q = semanticAnswerOver V.family I q :=
  have h (k b) : (⟨V.wholes, V.possible⟩ : AtomTable).toAtoms.holds k b ↔ (k, b) ∈ V.possible := by
    simp [AtomTable.toAtoms]
  (semanticAnswerA_eq_over_iff_of_mem (𝒜 := V.family)
    ⟨fun e he => (h _ _).2 (hV e he), fun k b => (h k b).1⟩).2 fun _ hA a =>
      have hle k b hb := (h k b).2 (hA.2 k b hb)
      .of_occ_raise (fun c hc => (hcons c hc).imp (.of_rising hle) fun ⟨a, k, hk, t, h⟩ => ⟨a, k, hk, hle k, t, h⟩)
        hrep (.of_rising hle (hq a))

namespace DecidingMember

/-- Bearer `0` is known to be in whole `0` and may be in whole `1`. -/
def twoWholes : AtomInterval := ⟨2, [(.constituent 0, 0)], [(.constituent 0, 0), (.constituent 1, 0)]⟩

open Cascade.Examples.Supplied in
theorem interval_exceeds_suppliers :
    semanticAnswerOver twoWholes.family Ione qExt = .underdetermined ⟨true, true, false⟩ ∧
      ∀ A, semanticAnswerA A Ione qExt ≠ semanticAnswerOver twoWholes.family Ione qExt := by
  have h : semanticAnswerOver twoWholes.family Ione qExt = .underdetermined ⟨true, true, false⟩ := by
    rw [← varying_semantic]
    have key {A B : Atoms} (h : A.constituent 1 0 ↔ B.constituent 1 0) (a) (hA : PossibleAnsA A Ione qExt a) :
        PossibleAnsA B Ione qExt a := by
      have : semanticAnswerA A Ione qExt = semanticAnswerA B Ione qExt := by
        by_cases h1 : A.constituent 1 0
        · simp [qExt_semantic, h1, h.1 h1]
        · simp [qExt_semantic, h1, mt h.2 h1]
      have := Function.LeftInverse.injective Verdict.toPoss_ofPoss this
      rwa [← possSemA_has, ← this, possSemA_has]
    refine semanticAnswerOver_congr fun a => ⟨?_, ?_⟩
    · rintro ⟨A, -, hA⟩
      by_cases h1 : A.constituent 1 0
      · exact ⟨_, ⟨Text, by simp, rfl⟩, key (by simp [h1, table_constituent, Text]) a hA⟩
      · exact ⟨_, ⟨Told, by simp, rfl⟩, key (by simp [h1, table_constituent, Told]) a hA⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
      refine ⟨_, ?_, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> simp [twoWholes, AtomInterval.family, AtomTable.toAtoms, Told, Text]
  exact ⟨h, fun A => by rw [h, qExt_semantic]; simp⟩

open Cascade.Examples.SuppliedLanding in
/-- The union of the suppliers of the landing gives the family's verdict for every selection of premises. -/
example (P : Premises) : semanticAnswerA (upper P).toAtoms (input P) qLand =
    semanticAnswerOver (family P).denote (input P) qLand := by
  refine AtomInterval.upper_verdict (V := ⟨5, [], classEntries (supplyRange P) (bodyRange P)⟩)
    (κ := fun a => if a = 0 then some supplyClass else if a = 1 then some bodyClass else none)
    (by simp [AtomInterval.Consistent]) (fun c hc => ?_) (by simp [input, reportA, reportB]) fun a => ?_
  · rcases mem_constraints hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl (by simp [Rising, translate, tr, licF, Formula.occ]; exact ⟨rfl, rfl⟩)
    · exact .inl (by simp [Rising, translate, tr, identF, Formula.occ]; exact ⟨rfl, rfl⟩)
    · exact .inr ⟨0, _, rfl, .d 0, rfl⟩
    · exact .inr ⟨1, _, rfl, .d 1, rfl⟩
  · cases a <;> simp [Rising, translateQ, translate, tr, qLand, Formula.occ, Question.condOf,
      Question.yesCond, Question.noCond, Question.inapCond] <;> exact ⟨rfl, rfl⟩

end DecidingMember

end Cascade.Reference
