import Cascade.Assembly
import Cascade.Observation
import Form.OpenGlue.Excursion

/-!
# Restricted evidence, and functional dependencies on the interface value

* Every question, a constant one included, forces amalgamation if its field equation holds for all evidences
  (`LocalAmalgamation.fieldEqQ_iff_amalg`).  If the inside evidence may only be a condition on the question's own
  answer, the equations say only local amalgamation (`LocalAmalgamation.fieldEqQ_answer_iff`), which every constant
  question has (`LocalAmalgamation.localAmalg_const`).
* If the outside or the inside part is a function of the interface value on the family, the family amalgamates
  (`Observation.FibreConstancy.amalg_of_fd`, `amalg_of_fdins`): a functional dependency gives the multivalued one, with
  no closure clause.  The converse fails for the product over a one-point interface, which amalgamates with neither
  dependency (`Observation.FibreConstancy.amalg_without_fd`,
  `Observation.PointDetermination.Correspondences.prod_no_fdins`).  `Cascade.Assembly.Unsaturated.S` has both
  (`unsaturated_has_fds`), so only the closure clause keeps it from being saturated.
* On `Reentry`, plain field locality through the interface value fails for the inside route question
  (`Reentry.plain_locality_fails`).
-/

open Cascade.Observation (Resolves)

namespace Cascade.Assembly.FieldLocality.Dependencies
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

theorem amalg_of_fdins (S : PreSurgery Γ X Y I) (h : Resolves Γ (val S) S.ins) : Amalg S := by
  intro m hm m' hm' he
  have hv : val S m = val S m' := by unfold val; rw [he, S.compat m' hm']
  exact ⟨m', hm', (h m hm m' hm' hv).symm, rfl⟩

theorem unsaturated_has_fds :
    Resolves {true} (val Unsaturated.S) Unsaturated.S.out ∧
      Resolves {true} (val Unsaturated.S) Unsaturated.S.ins :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end Cascade.Assembly.FieldLocality.Dependencies

namespace Cascade.Assembly.FieldLocality.Dependencies.Reentry
open Form.Pres.Open Form.Pres.Open.Reentry Cascade.Answer Cascade.Family

theorem plain_locality_fails :
    Field (restrict (C.fam nm) (fun G => C.ins G = C.ins G2 ∧ C.out G = C.out G2))
        (fun G => R.Ans G [1] [4] 4) ≠
      ⋃ v ∈ {v | ∃ G ∈ C.fam nm, C.out G = C.out G2 ∧ C.face (C.out G) = v},
        Field (restrict (C.fam nm) (fun G => C.ins G = C.ins G2 ∧ C.face (C.ins G) = v))
          (fun G => R.Ans G [1] [4] 4) := by
  intro h
  have hT : True ∈ ⋃ v ∈ {v | ∃ G ∈ C.fam nm, C.out G = C.out G2 ∧ C.face (C.out G) = v},
      Field (restrict (C.fam nm) (fun G => C.ins G = C.ins G2 ∧ C.face (C.ins G) = v))
        (fun G => R.Ans G [1] [4] 4) := by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨C.face (C.out G2), ⟨G2, G2_fam, rfl, rfl⟩, G1, ⟨G1_fam, same_ins, ?_⟩, ?_⟩
    · rw [C.face_ins, C.face_out]; exact same_face
    · exact propext ⟨fun _ => trivial, fun _ => route_G1⟩
  rw [← h] at hT
  obtain ⟨G, ⟨hG, hi, ho⟩, hA⟩ := hT
  have hAns : R.Ans G [1] [4] 4 := of_eq_true hA
  have hx : C.exc (C.out G) = C.exc (C.out G2) := by rw [ho]
  exact no_route_G2 ((C.ans_inside_congr hG.1 G2_completes hi hx (by decide) (by decide) 4).1 hAns)

end Cascade.Assembly.FieldLocality.Dependencies.Reentry
