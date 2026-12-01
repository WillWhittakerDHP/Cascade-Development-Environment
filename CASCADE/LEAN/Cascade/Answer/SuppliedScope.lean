import Cascade.Answer.Supplied
import Cascade.Answer.Scope

/-!
# Cascade.Answer.SuppliedScope — the scope of an answer over declared suppliers

The premises of a reference question over a declared family of suppliers are its constraints,
numbered `0 … c - 1`, then its reports, numbered `c … c + r - 1`; the candidate lists, the source
policies, the laws and the declared suppliers are the model.  `suppliedCatalogue` keeps a subset of
the premises.  An interpretation is admissible for the kept input under a supplier exactly when it
meets the candidate lists and existence, every kept constraint and every kept report
(`admissibleA_keepPremises_iff`).
-/

namespace Cascade.Answer
open Cascade Cascade.Reference

/-- The reference input with only the kept premises. -/
def keepInputPremises (I : InputA) (K : ℕ → Bool) : InputA :=
  { I with constraints := keepFrom K 0 I.constraints,
           reports := keepFrom K I.constraints.length I.reports }

/-- The supplied question with only the kept premises. -/
def SuppliedAsk.keepPremises (a : SuppliedAsk) (K : ℕ → Bool) : SuppliedAsk :=
  { a with input := keepInputPremises a.input K }

/-- **The catalogue of a supplied question**: constraints, then reports. -/
def suppliedCatalogue : Catalogue Setting.supplied where
  size a := a.input.constraints.length + a.input.reports.length
  keep := SuppliedAsk.keepPremises
  keep_all a := by
    rcases a with ⟨⟨nD, cands, reps, pol, cons, laws⟩, fam, q⟩
    simp only [SuppliedAsk.keepPremises, keepInputPremises, keepFrom_all]
  keep_congr a K K' h := by
    rcases a with ⟨⟨nD, cands, reps, pol, cons, laws⟩, fam, q⟩
    have h1 := keepFrom_congr (K := K) (K' := K') 0 cons (fun i _ hi => h i (by simp at hi ⊢; omega))
    have h2 := keepFrom_congr (K := K) (K' := K') cons.length reps
      (fun i hi1 hi2 => h i (by simp; omega))
    simp only [SuppliedAsk.keepPremises, keepInputPremises, h1, h2]

/-- **The kept family is the family the kept premises admit**, under every supplier. -/
theorem admissibleA_keepPremises_iff (A : Atoms) (I : InputA) (K : ℕ → Bool) (W : World) :
    AdmissibleA A (keepInputPremises I K) W ↔
      (∀ d, W.ref d ∈ I.candOf d) ∧
      (∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) ∧
      (∀ i (h : i < I.constraints.length), K i = true →
          fsemA A I.nDesc W I.laws [] I.constraints[i]) ∧
      (∀ j (h : j < I.reports.length), K (I.constraints.length + j) = true →
          reportHolds W I.reports[j] (I.policyOf I.reports[j].source)) := by
  constructor
  · rintro ⟨hdom, hex, hcons, hrep⟩
    refine ⟨hdom, hex, fun i h hK => hcons _ ((mem_keepFrom 0 _).2 ⟨i, h, by simpa using hK, rfl⟩),
      fun j h hK => hrep _ ((mem_keepFrom _ _).2 ⟨j, h, hK, rfl⟩)⟩
  · rintro ⟨hdom, hex, hcons, hrep⟩
    refine ⟨hdom, hex, fun c hc => ?_, fun r hr => ?_⟩
    · obtain ⟨i, h, hK, rfl⟩ := (mem_keepFrom 0 _).1 hc
      exact hcons i h (by simpa using hK)
    · obtain ⟨j, h, hK, rfl⟩ := (mem_keepFrom _ _).1 hr
      exact hrep j h hK

/-- **Ask a supplied question with a scope report.** -/
def askSuppliedScoped (a : SuppliedAsk) (tags : List Status) : ScopeReport SuppliedRoute Verdict :=
  Setting.askScoped suppliedCatalogue Setting.supplied.default a tags

end Cascade.Answer
