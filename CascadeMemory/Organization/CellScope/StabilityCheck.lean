import CascadeMemory.Organization.CellScope.PrefixExtensions

/-!
# An executable check over finitely many classifications

`sameVerdicts` runs the public evaluator over a classification and a list of others.  When it answers, it says whether
the verdicts agree (`sameVerdicts_sound`), so it decides any stability that a finite criterion reduces to such a list,
here listing stability on class blobs (`stableCheck_sound`) and stability over cell-preserving extensions on the blobs
of `S` (`cpStableCheck_sound`).  It may return `none`: the evaluator can refuse.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Answer Cascade.Reference _root_.Organization.CellGen

/-- The verdict of the public polar evaluator, if it answers. -/
def verdictOf (I : Input) (q : Question) : Option Verdict :=
  match askIn Setting.polar ⟨I, q⟩ with
  | .answered v _ => some v
  | .refused _ => none

theorem verdictOf_sound {I : Input} {q : Question} {v : Verdict} (h : verdictOf I q = some v) :
    v = semanticAnswer I q := by
  unfold verdictOf at h
  split at h
  · rename_i v' r hask
    cases h
    exact askIn_sound hask
  · cases h

/-- `none` if the evaluator refuses over `S` or a member of `L`, otherwise whether every verdict over `L` is that over
`S`. -/
def sameVerdicts (S : Spec) (L : List Spec) (I : Input) (q : Question) : Option Bool := do
  let v ← verdictOf { I with org := S.org } q
  let vs ← L.mapM fun T => verdictOf { I with org := T.org } q
  return vs.all (· = v)

theorem sameVerdicts_sound {S : Spec} {L : List Spec} {I : Input} {q : Question} {r : Bool}
    (h : sameVerdicts S L I q = some r) :
    (∀ T ∈ L, semanticAnswer { I with org := T.org } q = semanticAnswer { I with org := S.org } q) ↔ r = true := by
  simp only [sameVerdicts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨v, hv, vs, hvs, rfl⟩ := h
  rw [← verdictOf_sound hv]
  have hvs : vs = L.map fun T => semanticAnswer { I with org := T.org } q := by
    clear hv
    induction L generalizing vs with
    | nil => simpa using hvs
    | cons T L ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hvs
      obtain ⟨w, hw, ws, hws, rfl⟩ := hvs
      rw [List.map_cons, ← ih ws hws, verdictOf_sound hw]
  simp [hvs]

/-- The evaluator run over `S` and over each canonical extension of `stable_iff_finite`. -/
def stableCheck (S : Spec) (I : Input) (q : Question) : Option Bool :=
  sameVerdicts S ((assigns (unlistedCands S I) S.K).map (extend S (unlistedCands S I))) I q

theorem stableCheck_sound (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) {r : Bool}
    (h : stableCheck S I q = some r) : ListingStable S I q ↔ r = true := by
  rw [stable_iff_finite S I q hk, ← sameVerdicts_sound h]
  simp

/-- `stableCheck` for cell-preserving extensions. -/
def cpStableCheck (S : Spec) (I : Input) (q : Question) : Option Bool :=
  sameVerdicts S ((assigns (unlistedCands S I) S.K).map (extendCP S (unlistedCands S I))) I q

theorem cpStableCheck_sound {S : Spec} {I : Input} {q : Question} {r : Bool}
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) (h : cpStableCheck S I q = some r) :
    CPStable S I q ↔ r = true := by
  rw [cpStable_iff_finite S I q hk, ← sameVerdicts_sound h]
  simp

open Counterexamples in
#eval (stableCheck S Ib qGas, stableCheck S Ib2 qTaut, stableCheck S Ib2 qGas,
  (assigns (unlistedCands S Ib2) S.K).length)

end Cascade.Organization.CellScope.Listing
