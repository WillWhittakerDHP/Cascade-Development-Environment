import Cascade.Answer.Relational
import Cascade.Answer.Scope

/-!
# Cascade.Answer.RelationalScope — the scope of a relational answer

The premises of a relational question are its constraint sentences, numbered in order; the tables of a
listed family and the known and open tuples of interval supply are the declared model, not premises.
`relationalCatalogue` keeps a subset of the constraint sentences, and the scope report of
`Cascade.Answer.Scope` then says whether the verdict is established by the warranted sentences alone.

**The kept question is the question over the family the kept sentences admit**
(`mem_keepConstraints_denote`): a structure belongs to it exactly when it belongs to the model with no
constraint and satisfies every kept sentence.  This is the family `Γ_S` of a premise set `S` in
`Cascade.Support`, with the constraint-free model as background; so the warranted-only answer is the
answer over the family of the warranted premises, and `restsOnAdded` says that no support of the
exclusion lies inside the premises that were not added (`Cascade.Support.recorded_iff_support`).
-/

namespace Cascade.Answer
open Cascade Cascade.Language

/-- A relational family with only the kept constraint sentences. -/
def RelationalFamily.keepConstraints {arity : ℕ → List ℕ} (K : ℕ → Bool) :
    RelationalFamily arity → RelationalFamily arity
  | .listed L => .listed ⟨L.tables, keepFrom K 0 L.constraints⟩
  | .interval V => .interval ⟨V.known, V.openTuples, keepFrom K 0 V.constraints⟩

/-- The relational question with only the kept constraint sentences. -/
def RelationalAsk.keepPremises (a : RelationalAsk) (K : ℕ → Bool) : RelationalAsk :=
  { a with family := a.family.keepConstraints K }

theorem RelationalFamily.constraints_keep {arity : ℕ → List ℕ} (f : RelationalFamily arity) (K : ℕ → Bool) :
    (f.keepConstraints K).constraints = keepFrom K 0 f.constraints := by
  cases f <;> rfl

/-- **The catalogue of a relational question**: its constraint sentences. -/
def relationalCatalogue : Catalogue Setting.relational where
  size a := a.family.constraints.length
  keep := RelationalAsk.keepPremises
  keep_all a := by
    rcases a with ⟨ar, cs, f, q⟩
    cases f with
    | listed L => simp only [RelationalAsk.keepPremises, RelationalFamily.keepConstraints, keepFrom_all]
    | interval V =>
      simp only [RelationalAsk.keepPremises, RelationalFamily.keepConstraints, keepFrom_all]
  keep_congr a K K' h := by
    rcases a with ⟨ar, cs, f, q⟩
    have hc := keepFrom_congr (K := K) (K' := K') 0 f.constraints
      (fun i _ hi => h i (by simpa using hi))
    cases f with
    | listed L =>
      simp only [RelationalAsk.keepPremises, RelationalFamily.keepConstraints]
      simp only [RelationalFamily.constraints] at hc; rw [hc]
    | interval V =>
      simp only [RelationalAsk.keepPremises, RelationalFamily.keepConstraints]
      simp only [RelationalFamily.constraints] at hc; rw [hc]

/-- **The kept family is the family the kept sentences admit**: membership in the model with no
constraint, and every kept sentence. -/
theorem mem_keepConstraints_denote {arity : ℕ → List ℕ} (f : RelationalFamily arity) (K : ℕ → Bool)
    (J : Interp (codedSig arity) ℕ) :
    J ∈ (f.keepConstraints K).denote ↔
      J ∈ (f.keepConstraints (fun _ => false)).denote ∧
        ∀ i (h : i < f.constraints.length), K i = true → sat J Assign.empty f.constraints[i] := by
  have none_kept : ∀ (l : List (Formula (codedSig arity))), keepFrom (fun _ => false) 0 l = [] := by
    intro l
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    obtain ⟨i, _, hK, _⟩ := (mem_keepFrom 0 l).1 hx
    cases hK
  cases f with
  | listed L =>
    simp only [RelationalFamily.keepConstraints, RelationalFamily.denote, Listed.family, familyOf,
      Set.mem_ofPred_eq, none_kept, List.not_mem_nil, false_imp_iff, implies_true, true_and,
      RelationalFamily.constraints]
    constructor
    · rintro ⟨T, hT, hc, rfl⟩
      refine ⟨⟨T, hT, rfl⟩, fun i h hK => hc _ ((mem_keepFrom 0 _).2 ⟨i, h, by simpa using hK, rfl⟩)⟩
    · rintro ⟨⟨T, hT, rfl⟩, hk⟩
      refine ⟨T, hT, fun c hc => ?_, rfl⟩
      obtain ⟨i, h, hK, rfl⟩ := (mem_keepFrom 0 _).1 hc
      exact hk i h (by simpa using hK)
  | interval V =>
    simp only [RelationalFamily.keepConstraints, RelationalFamily.denote, IntervalSpec.family,
      Set.mem_ofPred_eq, none_kept, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      RelationalFamily.constraints]
    constructor
    · rintro ⟨hi, hc⟩
      refine ⟨hi, fun i h hK => hc _ ((mem_keepFrom 0 _).2 ⟨i, h, by simpa using hK, rfl⟩)⟩
    · rintro ⟨hi, hk⟩
      refine ⟨hi, fun c hc => ?_⟩
      obtain ⟨i, h, hK, rfl⟩ := (mem_keepFrom 0 _).1 hc
      exact hk i h (by simpa using hK)

/-- The kept question asks the same question of the kept family. -/
theorem keepPremises_correct_iff (a : RelationalAsk) (K : ℕ → Bool) (v : Verdict) :
    RelationalCorrect (a.keepPremises K) v ↔ v = a.q.verdict (a.family.keepConstraints K).denote :=
  Iff.rfl

/-- **Ask a relational question with a scope report.** -/
def askRelationalScoped (a : RelationalAsk) (tags : List Status) : ScopeReport RelationalRoute Verdict :=
  Setting.askScoped relationalCatalogue Setting.relational.default a tags

end Cascade.Answer
