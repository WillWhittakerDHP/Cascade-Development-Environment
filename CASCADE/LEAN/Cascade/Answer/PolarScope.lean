import Cascade.Answer.Polar
import Cascade.Answer.Scope
import Organization.Atoms

/-!
# Cascade.Answer.PolarScope — the scope of a polar answer about one interpreted organization

The premises of a polar question are its **constraints**, numbered `0 … c - 1`, then its **reports**,
numbered `c … c + r - 1`.  The candidate lists, the organization, the source policies and the
definitional laws are the declared model, not premises; a closure of a candidate list that should be
analysed is written as a constraint ("`d` does not denote the extra candidate").  `polarCatalogue` keeps
a subset of the premises; removing a report removes what it imposes.

**The kept question is the question over the family the kept premises admit**
(`admissible_keepPremises_iff`): an interpretation is admissible for it exactly when it meets the
candidate lists and existence, every kept constraint, and every kept report under its source's policy.
With the background "candidate lists and existence", this is the family `Γ_S` of `Cascade.Support`.
-/

namespace Cascade.Answer
open Cascade

/-- The number of premises of a polar question: its constraints, then its reports. -/
def PolarAsk.premiseCount (a : PolarAsk) : ℕ := a.I.constraints.length + a.I.reports.length

/-- The polar question with only the kept premises. -/
def PolarAsk.keepPremises (a : PolarAsk) (K : ℕ → Bool) : PolarAsk :=
  ⟨{ a.I with constraints := keepFrom K 0 a.I.constraints,
               reports := keepFrom K a.I.constraints.length a.I.reports }, a.q⟩

/-- **The catalogue of a polar question**: constraints, then reports. -/
def polarCatalogue : Catalogue Setting.polar where
  size := PolarAsk.premiseCount
  keep := PolarAsk.keepPremises
  keep_all a := by
    rcases a with ⟨⟨nD, cands, org, reps, pol, cons, laws⟩, q⟩
    simp only [PolarAsk.keepPremises, keepFrom_all]
  keep_congr a K K' h := by
    rcases a with ⟨⟨nD, cands, org, reps, pol, cons, laws⟩, q⟩
    simp only [PolarAsk.premiseCount] at h
    have h1 := keepFrom_congr (K := K) (K' := K') 0 cons (fun i _ hi => h i (by omega))
    have h2 := keepFrom_congr (K := K) (K' := K') cons.length reps (fun i hi1 hi2 => h i (by omega))
    simp only [PolarAsk.keepPremises, h1, h2]

/-- Formula meaning does not read the constraints or the reports of an input. -/
theorem fsem_keepPremises (a : PolarAsk) (K : ℕ → Bool) (W : World) (L : List Law) (env : List ℕ)
    (φ : Fml) : fsem (a.keepPremises K).I W L env φ ↔ fsem a.I W L env φ := by
  rw [Organization.Atoms.fsem_iff_fsemA, Organization.Atoms.fsem_iff_fsemA]
  rfl

/-- **The kept family is the family the kept premises admit.** -/
theorem admissible_keepPremises_iff (a : PolarAsk) (K : ℕ → Bool) (W : World) :
    Admissible (a.keepPremises K).I W ↔
      (∀ d, W.ref d ∈ a.I.candOf d) ∧
      (∀ d b, d < a.I.nDesc → W.ref d = some b → W.ex b = true) ∧
      (∀ i (h : i < a.I.constraints.length), K i = true →
          fsem a.I W a.I.laws [] a.I.constraints[i]) ∧
      (∀ j (h : j < a.I.reports.length), K (a.I.constraints.length + j) = true →
          reportHolds W a.I.reports[j] (a.I.policyOf a.I.reports[j].source)) := by
  constructor
  · rintro ⟨hdom, hex, hcons, hrep⟩
    refine ⟨hdom, hex, fun i h hK => ?_, fun j h hK => ?_⟩
    · have hm : a.I.constraints[i] ∈ (a.keepPremises K).I.constraints :=
        (mem_keepFrom 0 _).2 ⟨i, h, by simpa using hK, rfl⟩
      exact (fsem_keepPremises a K W _ _ _).1 (hcons _ hm)
    · have hm : a.I.reports[j] ∈ (a.keepPremises K).I.reports :=
        (mem_keepFrom _ _).2 ⟨j, h, hK, rfl⟩
      exact hrep _ hm
  · rintro ⟨hdom, hex, hcons, hrep⟩
    refine ⟨hdom, hex, fun c hc => ?_, fun r hr => ?_⟩
    · obtain ⟨i, h, hK, rfl⟩ := (mem_keepFrom 0 _).1 hc
      exact (fsem_keepPremises a K W _ _ _).2 (hcons i h (by simpa using hK))
    · obtain ⟨j, h, hK, rfl⟩ := (mem_keepFrom _ _).1 hr
      exact hrep j h hK

/-- **Ask a polar question with a scope report.** -/
def askPolarScoped (a : PolarAsk) (tags : List Status) : ScopeReport PolarRoute Verdict :=
  Setting.askScoped polarCatalogue Setting.polar.default a tags

end Cascade.Answer
