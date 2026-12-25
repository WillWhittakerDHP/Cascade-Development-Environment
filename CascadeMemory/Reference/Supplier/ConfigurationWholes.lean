import Cascade.Correspondence.Harel
import Cascade.Examples.Inference
import Cascade.Examples.Supplied
import Organization.Atoms

/-!
# Asking whether a bearer occurs in some configuration of a whole

When one component of a product is emptied the product loses all its configurations, while a bearer of a component that
keeps its bearers is a constituent of the product before and after, and an element of it neither time
(`Examples.Inference.annihilation_run`).  A supplier can give each whole `X` of an organization with `n` blobs a second
whole `n + X` whose constituents are the bearers occurring in the configurations of `X` (`configAtoms`).  Questions
about the original wholes keep their verdicts (`semanticAnswerA_configAtoms`), and the question about the second whole
separates the two models (`configuration_separates`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open FinHigraph Cascade.Examples

/-- The supplier of an organization with a further whole `O.n + X` for each blob `X`, whose constituents are the
bearers that occur, at any depth, in some value of the ordered meaning of `X`. -/
def configAtoms (O : Org) : Atoms :=
  { O.atoms with constituent := (fun X b => O.atoms.constituent X b ∨
      ∃ Y : Fin O.n, X = O.n + Y ∧ ∃ v, OrdMeans O.H O.μ Y v ∧ b ∈ Correspondence.Harel.entries v) }

theorem semanticAnswerA_configAtoms (O : Org) (I : InputA) (q : Question)
    (h : ∀ k ∈ relevantKeys I q, k.whole < O.n) :
    semanticAnswerA (configAtoms O) I q = semanticAnswerA O.atoms I q := by
  refine semanticAnswerA_congr fun k hk b _ => ?_
  have := h k hk
  cases k <;> try exact Iff.rfl
  exact or_iff_left (by rintro ⟨Y, rfl, -⟩; simp [Key.whole] at this)

/-- "Does the bearer of `d0` occur in some configuration of blob `1`?", for eleven blobs. -/
def qConfig : Question := ⟨.tt, .constituent 12 (.d 0)⟩

theorem qConfig_iff (A : Atoms) (a : Ans) : PossibleAnsA A Supplied.Ione qConfig a ↔
    (a = .yes ∧ A.constituent 12 0) ∨ (a = .no ∧ ¬ A.constituent 12 0) := by
  have key {W} (hW : AdmissibleA A Supplied.Ione W) :
      fsemA A Supplied.Ione.nDesc W Supplied.Ione.laws [] qConfig.body ↔ A.constituent 12 0 := by
    simp [qConfig, fsemA, Tm.eval, Supplied.ref_Ione hW]
  have h0 : AdmissibleA A Supplied.Ione (Supplied.world [some 0]) :=
    Supplied.world_admissible rfl rfl _ rfl (by decide)
  constructor
  · rintro ⟨W, hW, rfl⟩
    rw [Supplied.answer_tt rfl, key hW]
    split <;> simp_all
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨_, h0, by rw [Supplied.answer_tt rfl, key h0]; simp [h]⟩

theorem configuration_separates :
    semanticAnswerA (configAtoms Inference.OHx) (Inference.Iann Inference.OHx).toA qConfig = .determined .yes ∧
      semanticAnswerA (configAtoms Inference.OHv) (Inference.Iann Inference.OHv).toA qConfig = .determined .no := by
  have hx : (configAtoms Inference.OHx).constituent 12 0 := by
    refine .inr ⟨(1 : Fin 11), rfl, .tup [.atom 0, .atom 2], ?_, by simp [Correspondence.Harel.entries,
      Correspondence.Harel.entriesList]⟩
    exact (mem_ordMeaning _ _ (by decide) _ _).1 (by decide)
  have hv : ¬ (configAtoms Inference.OHv).constituent 12 0 := by
    rintro (⟨h, -⟩ | ⟨Y, h, v, hv, -⟩)
    · exact absurd h (by decide)
    · obtain rfl : Y = (1 : Fin 11) := Fin.ext (by simp [Inference.OHv] at h ⊢; omega)
      exact Inference.ann_meaning_empty v hv
  constructor
  · refine Supplied.verdict_of ⟨true, false, false⟩ fun a => .trans ?_ (qConfig_iff _ a).symm
    cases a <;> simp [Poss.has, hx]
  · refine Supplied.verdict_of ⟨false, true, false⟩ fun a => .trans ?_ (qConfig_iff _ a).symm
    cases a <;> simp [Poss.has, hv]

end Cascade.Reference
