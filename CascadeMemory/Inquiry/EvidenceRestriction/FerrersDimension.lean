import CascadeMemory.Inquiry.EvidenceRestriction.Counterexamples

/-!
# Ferrers dimension and interface values

The Ferrers dimension of a relation is the least number of Ferrers relations whose intersection it is.  If an
interface has Ferrers fibres, so that every target descends stably, it takes at least that many values
(`FiberFerrers.ferrersInter`), and the dimension is at most two if the interface is also compatible
(`FiberFerrers.ferrersInter_two`).  On the diagonal of any set only injective interfaces have Ferrers fibres
(`fiberFerrers_eq_iff_injective`).  Whatever values a coordinate may take, the least number of coordinates that gives
the diagonal of some finite set Ferrers fibres is not its Ferrers dimension (`coordinates_ne_ferrersDimension`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Organization.Correspondence.Wholes (Pres1)

variable {X Y V : Type*} {R : X → Y → Prop} {I : X → V} {J : Y → V}

/-- `R` is an intersection of Ferrers relations indexed by `K`; its Ferrers dimension is the least size of such
a `K`. -/
def FerrersInter (R : X → Y → Prop) (K : Type*) : Prop :=
  ∃ F : K → X → Y → Prop, (∀ k, Ferrers (F k)) ∧ ∀ x y, R x y ↔ ∀ k, F k x y

theorem FiberFerrers.ferrersInter (h : FiberFerrers R I) : FerrersInter R V := by
  refine ⟨fun v x y => I x = v → R x y, fun v x x' y y' hxy hx'y' => ?_, fun x y => by simp⟩
  by_cases hx : I x = v
  · by_cases hx' : I x' = v
    · exact (h x x' y y' (hxy hx) (hx'y' hx') (hx.trans hx'.symm)).imp (fun h _ => h) fun h _ => h
    · exact .inr fun h => absurd h hx'
  · exact .inl fun h => absurd h hx

theorem FiberFerrers.ferrers_or_lt [LinearOrder V] (h : FiberFerrers R I) (hc : Pres1 R I J) :
    Ferrers fun x y => R x y ∨ J y < I x := by
  intro x x' y y' hxy hx'y'
  have h₁ : J y ≤ I x := hxy.elim (fun h => (hc _ _ h).ge) le_of_lt
  have h₂ : J y' ≤ I x' := hx'y'.elim (fun h => (hc _ _ h).ge) le_of_lt
  rcases lt_trichotomy (I x) (I x') with hI | hI | hI
  · exact .inr (.inr (h₁.trans_lt hI))
  · rcases hxy with hxy | hxy
    · rcases hx'y' with hx'y' | hx'y'
      · exact (h x x' y y' hxy hx'y' hI).imp .inl .inl
      · exact .inl (.inr (hI ▸ hx'y'))
    · exact .inr (.inr (hI ▸ hxy))
  · exact .inl (.inr (h₂.trans_lt hI))

theorem FiberFerrers.ferrersInter_two (h : FiberFerrers R I) (hc : Pres1 R I J) : FerrersInter R (Fin 2) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  refine ⟨![fun x y => R x y ∨ J y < I x, fun x y => R x y ∨ I x < J y],
    Fin.forall_fin_two.2 ⟨h.ferrers_or_lt hc, ?_⟩, fun x y => ?_⟩
  · exact FiberFerrers.ferrers_or_lt (V := Vᵒᵈ) (I := I) (J := J) h hc
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => ⟨.inl h, .inl h⟩, fun h => h.1.elim id fun h₁ => h.2.elim id fun h₂ => (h₁.asymm h₂).elim⟩

theorem fiberFerrers_eq_iff_injective {I : X → V} :
    FiberFerrers (fun x y : X => x = y) I ↔ Function.Injective I :=
  ⟨fun h x x' hI => (h x x' x x' rfl rfl hI).elim id Eq.symm, Counterexamples.fiberFerrers_of_injective _ I⟩

theorem coordinates_ne_ferrersDimension (A : Type*) : ∃ n c : ℕ,
    ¬ ((∃ I : Fin n → Fin c → A, FiberFerrers (fun x y : Fin n => x = y) I) ↔
      FerrersInter (fun x y : Fin n => x = y) (Fin c)) := by
  simp only [fiberFerrers_eq_iff_injective]
  cases finite_or_infinite A
  · have := Fintype.ofFinite A
    refine ⟨Fintype.card (Fin 2 → A) + 1, 2, fun h => ?_⟩
    obtain ⟨I, hI⟩ := h.2 ((fiberFerrers_eq_iff_injective.2 Function.injective_id).ferrersInter_two
      (J := id) fun _ _ h => h)
    simpa using Fintype.card_le_of_injective I hI
  · refine ⟨2, 1, fun h => ?_⟩
    obtain ⟨F, hF, hR⟩ := h.1 ⟨fun x _ => Infinite.natEmbedding A x, fun x x' h =>
      Fin.val_injective ((Infinite.natEmbedding A).injective (congrFun h 0))⟩
    simp only [Fin.forall_fin_one] at hF hR
    have := hF 0 1 0 1 ((hR 0 0).1 rfl) ((hR 1 1).1 rfl)
    simp [← hR] at this

end Cascade.Inquiry.EvidenceRestriction.StableDescent
