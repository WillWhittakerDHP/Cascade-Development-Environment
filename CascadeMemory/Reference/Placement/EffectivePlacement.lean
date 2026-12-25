import Cascade.Reference.Varying
import CascadeMemory.Reference.Placement.ExistenceRule

open Cascade.Reference.Placement.ExistenceRule (Wnone PossibleAnsWhere possibleAnsWhere_sub)

/-!
# Potential placement, effective placement, and placement that requires existence

Placement is read through the supplier of structural atoms, `Cascade.Reference.Atoms`; uncertain placement is a family
of suppliers (`Cascade.Reference.PossibleAnsOver`).  Existence is `Cascade.World.ex`, read by `Fml.exists_`.

* Potential placement: pairs `(A, W)` with `A ∈ 𝒜` and `W` admissible under `A`, as in `PossibleAnsOver`.
* Effective placement: the supplier at `W` is `effA A W`, under which bearers that do not exist in `W` are at no place.
  It gives the same possible answers to every polar question, for every input and family (`possibleAnsOver_iff_eff`).
* Placement that requires existence: only the pairs in which every member exists (`PlacedExists`); the possible answers
  are `PossibleAnsWhere PlacedExists`.  This can remove an answer (`not_possible_no_of_forces_exists`), or all of
  them (`law_test_changes`); both are in `ConservativeClause`.

A clause that holds after erasing the placements of non-existent bearers changes no possible answer over a family closed
under that erasing (`possibleAnsWhere_iff_of_effA_closed`).  `PlacedExists` is such a clause, and so is the clause for
one bearer, `ExistenceRule.Rule b`.
-/

namespace Cascade.Reference.Placement.EffectivePlacement
open Cascade Cascade.Reference

/-- Effective supplier: every structural relation restricted to bearers existing in `W`. -/
def effA (A : Atoms) (W : World) : Atoms where
  constituent X b := A.constituent X b ∧ W.ex b = true
  member X b := A.member X b ∧ W.ex b = true
  inComponent X c b := A.inComponent X c b ∧ W.ex b = true
  reaches b Y ℓ := A.reaches b Y ℓ ∧ W.ex b = true

theorem effA_holds (A : Atoms) (W : World) (k : Key) (b : Nat) :
    (effA A W).holds k b ↔ A.holds k b ∧ W.ex b = «true» := by
  cases k <;> rfl

theorem ref_ex {I : InputA} {W : World} (dom : ∀ d, W.ref d ∈ I.candOf d)
    (ex : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) {d b : Nat}
    (h : W.ref d = some b) : W.ex b = «true» := by
  by_cases hd : d < I.nDesc
  · exact ex d b hd h
  · have := dom d
    simp [InputA.candOf, hd, h] at this

theorem fsem_eff {I : InputA} {W : World} (dom : ∀ d, W.ref d ∈ I.candOf d)
    (ex : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) (A : Atoms)
    (L : List Law) (env : List Nat) (φ : Fml) :
    fsemA (effA A W) I.nDesc W L env φ ↔ fsemA A I.nDesc W L env φ :=
  fsemA_congr L env φ (fun k _ d b h => by
    rw [effA_holds]; simp [ref_ex dom ex h])

theorem adm_eff {I : InputA} {W : World} {A : Atoms} :
    AdmissibleA (effA A W) I W ↔ AdmissibleA A I W := by
  constructor
  · intro h
    exact ⟨h.dom, h.exist, fun c hc => (fsem_eff h.dom h.exist A _ _ c).1 (h.cons c hc), h.rep⟩
  · intro h
    exact ⟨h.dom, h.exist, fun c hc => (fsem_eff h.dom h.exist A _ _ c).2 (h.cons c hc), h.rep⟩

theorem ans_eff {I : InputA} {W : World} {A : Atoms} (h : AdmissibleA A I W) (q : Question) :
    answerOfA (effA A W) I q W = answerOfA A I q W := by
  unfold answerOfA
  rw [propext (fsem_eff h.dom h.exist A I.laws [] q.presup),
    propext (fsem_eff h.dom h.exist A I.laws [] q.body)]

theorem possibleAnsOver_iff_eff (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver 𝒜 I q a ↔
      ∃ A ∈ 𝒜, ∃ W, AdmissibleA (effA A W) I W ∧ answerOfA (effA A W) I q W = a := by
  constructor
  · rintro ⟨A, hA, W, hW, he⟩
    exact ⟨A, hA, W, adm_eff.2 hW, (ans_eff hW q).symm ▸ he⟩
  · rintro ⟨A, hA, W, hW, he⟩
    have hW' := adm_eff.1 hW
    exact ⟨A, hA, W, hW', (ans_eff hW' q) ▸ he⟩

/-- Every member of a whole exists. -/
def PlacedExists (A : Atoms) (W : World) : Prop := ∀ X b, A.member X b → W.ex b = true

theorem possibleAnsWhere_iff_of_effA_closed {R : Atoms → World → Prop} (hR : ∀ A W, R (effA A W) W)
    {𝒜 : Set Atoms} (hc : ∀ A ∈ 𝒜, ∀ W, effA A W ∈ 𝒜) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsWhere R 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  refine ⟨possibleAnsWhere_sub, ?_⟩
  rintro ⟨A, hA, W, hW, he⟩
  exact ⟨_, hc A hA W, W, adm_eff.2 hW, hR A W, (ans_eff hW q).trans he⟩

/-! ## Example -/

/-- Bearer 7 placed in whole 0; nothing else. -/
def A0 : Atoms where
  constituent _ _ := False
  member X b := X = 0 ∧ b = 7
  inComponent _ _ _ := False
  reaches _ _ _ := False

/-- No descriptions, nothing else. -/
def I0 : InputA := ⟨0, [], [], [], [], []⟩

theorem adm_Wnone (A : Atoms) (e : Bool) : AdmissibleA A EffectivePlacement.I0 (Wnone e) :=
  ⟨fun d => by simp [InputA.candOf, EffectivePlacement.I0, Wnone], fun d b hd => by simp [EffectivePlacement.I0] at hd,
    fun c hc => by simp [EffectivePlacement.I0] at hc, fun r hr => by simp [EffectivePlacement.I0] at hr⟩

def qTT : Question := ⟨.tt, .tt⟩

end Cascade.Reference.Placement.EffectivePlacement
