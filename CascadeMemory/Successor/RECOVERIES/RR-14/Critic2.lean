import Cascade.Assembly
import Form.OpenGlue.Excursion

/-!
# RR-14 critic-2: checks on three lead records

(1) `FieldEqQ` (copied verbatim from RR14 AnyQuestion.lean) at `q = id` is `FieldEq` by `rfl`;
    the forcing of amalgamation does not even need a nonconstant question; and under the
    alternative reading "inside evidence = a condition on the question's answer", the Book's
    non-necessity sentence becomes true (diagonal witness).
(2) FD on the family alone gives amalgamation (classical FD ⇒ MVD, no closure clause); the
    one-point product amalgamates with neither FD (the right strictness witness);
    `Unsaturated.S` satisfies both FDs, so it witnesses only the closure clause.
(3) On `Reentry`, plain interface-value field locality for the inside route question fails.
-/

namespace RR14C2
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

/-- (1a) At the identity question `FieldEqQ` is literally `FieldEq`. -/
theorem fieldEqQ_id (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S id i o ↔ FieldEq S i o := Iff.rfl

/-- (1b) Even a constant question, with every inside evidence allowed, forces amalgamation. -/
theorem const_forces (S : PreSurgery Γ X Y I) (h : ∀ i o, FieldEqQ S (fun _ => ()) i o) :
    Amalg S := by
  intro m hm m' hm' he
  have key := h (fun x => x = S.ins m) (fun y => y = S.out m')
  have hin : () ∈ ⋃ v ∈ {v | ∃ m₀ ∈ Γ, (S.out m₀ = S.out m') ∧ S.κ (S.out m₀) = v},
      Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v))
        ((fun _ => ()) ∘ S.ins) := by
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨S.κ (S.out m'), ⟨m', hm', rfl, rfl⟩, m, ⟨hm, rfl, he⟩, rfl⟩
  rw [FieldEqQ] at key
  rw [← key] at hin
  obtain ⟨m'', ⟨hm'', h1, h2⟩, -⟩ := hin
  exact ⟨m'', hm'', h1, h2⟩

/-- (1c) Alternative reading: inside evidence restricted to conditions on the question's
answer (`i = p ∘ q`).  For the constant question on the non-amalgamating diagonal, the field
equation holds under every such inside evidence and every outside evidence. -/
theorem diag_answer_evidence :
    (∀ (p : Unit → Prop) (o : Bool → Prop),
      FieldEqQ diagS (fun _ : Bool => ()) (p ∘ fun _ => ()) o) ∧ ¬ Amalg diagS := by
  refine ⟨fun p o => ?_, fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)⟩
  ext u
  simp only [Field, restrict, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    Function.comp]
  constructor
  · rintro ⟨m, ⟨hm, hp, ho⟩, -⟩
    exact ⟨(), ⟨m, hm, ho, trivial⟩, m, ⟨hm, hp, trivial⟩, trivial⟩
  · rintro ⟨v, ⟨m', hm', ho, -⟩, m, ⟨hm, hp, -⟩, -⟩
    exact ⟨m', ⟨hm', hp, ho⟩, trivial⟩

/-- Functional dependency of the outside part on the interface value, on the family. -/
def FDout (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m'
/-- Functional dependency of the inside part on the interface value, on the family. -/
def FDins (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.ins m = S.ins m'

/-- (2a) Classical "every FD is an MVD", with no closure clause. -/
theorem amalg_of_fdout (S : PreSurgery Γ X Y I) (h : FDout S) : Amalg S := by
  intro m hm m' hm' he
  have hv : val S m = val S m' := by unfold val; rw [he, S.compat m' hm']
  exact ⟨m, hm, rfl, h m hm m' hm' hv⟩

theorem amalg_of_fdins (S : PreSurgery Γ X Y I) (h : FDins S) : Amalg S := by
  intro m hm m' hm' he
  have hv : val S m = val S m' := by unfold val; rw [he, S.compat m' hm']
  exact ⟨m', hm', (h m hm m' hm' hv).symm, rfl⟩

/-- The full product `Bool × Bool` over a one-point interface. -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- (2b) Strictness of FD ⇒ MVD: amalgamation with neither FD. -/
theorem prod_amalg_no_fd : Amalg prodS ∧ ¬ FDout prodS ∧ ¬ FDins prodS := by
  refine ⟨fun m _ m' _ _ => ⟨(m.1, m'.2), trivial, rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · have := h (true, true) trivial (true, false) trivial rfl
    simp [prodS] at this
  · have := h (true, true) trivial (false, true) trivial rfl
    simp [prodS] at this

/-- (2c) The release's `Unsaturated.S` satisfies both FDs: its failure of saturation is the
closure clause alone, so it does not witness "an MVD that is not an FD". -/
theorem unsaturated_has_fds : FDout Unsaturated.S ∧ FDins Unsaturated.S :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end RR14C2

namespace RR14C2.Reentry
open Form.Pres.Open Form.Pres.Open.Reentry Cascade.Answer Cascade.Family

/-- (3) Plain field locality through the interface value fails for the inside route question
`Ans · [1] [4] 4` on `Reentry`, under point evidences on the parts of `G2`. -/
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

end RR14C2.Reentry
