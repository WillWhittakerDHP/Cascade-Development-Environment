import Cascade.Assembly

/-!
# RR-13 critic-2: independent checks of RR-14 Chapter 10 records

Claims under test (written before building):
* (Q) RR-14 says "only for a fixed pair of evidences is amalgamation unnecessary" and that the
  identity readout "plays no role". Prediction: with a class of evidences that is universal on
  one side only, the question DOES matter: a constant question satisfies the equation on the
  diagonal for every outside evidence (inside evidence trivial), the identity question does not.
* (FD) The functional dependency interface → outside on Γ alone gives amalgamation (FD ⇒ MVD),
  and the full product over a one-point interface amalgamates with neither FD.
-/

namespace CriticRR13
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- Same as RR-14's `FieldEqQ`. -/
def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

/-- (Q) A constant question, trivial inside evidence, EVERY outside evidence: the equation holds on
the diagonal, which does not amalgamate. So non-necessity is not confined to a fixed pair. -/
theorem const_allOuts_diag :
    (∀ o : Bool → Prop, FieldEqQ diagS (fun _ => ()) (fun _ => True) o) ∧ ¬ Amalg diagS := by
  refine ⟨fun o => ?_, fun h => ?_⟩
  · ext u
    constructor
    · rintro ⟨m, ⟨hm, -, ho⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨m, hm, ho, rfl⟩, ⟨m, ⟨hm, trivial, rfl⟩, rfl⟩⟩⟩
    · intro hu
      obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hu
      obtain ⟨⟨m', hm', ho, -⟩, -⟩ := Set.mem_iUnion.1 hv
      exact ⟨m', ⟨hm', trivial, ho⟩, rfl⟩
  · obtain ⟨m, hm, e1, e2⟩ := h (true, true) rfl (false, false) rfl rfl
    have hm' : m.1 = m.2 := hm
    simp [diagS] at e1 e2
    rw [e1, e2] at hm'
    exact Bool.noConfusion hm'

/-- (Q) Same evidence class (trivial inside, a point outside evidence), identity question: fails. -/
theorem id_pointOut_diag_fails :
    ¬ FieldEqQ diagS id (fun _ => True) (fun y => y = true) := by
  intro h
  have hf : (false : Bool) ∈ ⋃ v ∈ {v | ∃ m ∈ diag, (diagS.out m = true) ∧ diagS.κ (diagS.out m) = v},
      Field (restrict diag (fun m => True ∧ diagS.ι (diagS.ins m) = v)) (id ∘ diagS.ins) := by
    refine Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨(true, true), rfl, rfl, rfl⟩, ?_⟩⟩
    exact ⟨(false, false), ⟨rfl, trivial, rfl⟩, rfl⟩
  rw [FieldEqQ] at h
  rw [← h] at hf
  obtain ⟨m, ⟨hm, -, ho⟩, hm2⟩ := hf
  have hm' : m.1 = m.2 := hm
  simp [diagS] at ho hm2
  rw [hm2, ho] at hm'
  exact Bool.noConfusion hm'

/-- (FD) The FD interface → outside on Γ gives amalgamation. -/
theorem amalg_of_fdout (S : PreSurgery Γ X Y I)
    (hf : ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m') : Amalg S := by
  intro m hm m' hm' he
  have hv : val S m = val S m' := by
    unfold val; rw [he, S.compat m' hm']
  exact ⟨m, hm, rfl, hf m hm m' hm' hv⟩

/-- (FD) Full product over a one-point interface. -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem prod_amalg_no_fd :
    Amalg prodS ∧ ¬ (∀ m ∈ (Set.univ : Set (Bool × Bool)), ∀ m' ∈ (Set.univ : Set (Bool × Bool)),
      val prodS m = val prodS m' → prodS.out m = prodS.out m') := by
  refine ⟨fun m _ m' _ _ => ⟨(m.1, m'.2), trivial, rfl, rfl⟩, fun h => ?_⟩
  have := h (true, true) trivial (true, false) trivial rfl
  simp [prodS] at this

end CriticRR13
