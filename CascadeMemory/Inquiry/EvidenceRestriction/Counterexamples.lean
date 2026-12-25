import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent

/-!
# Limits of stable descent: the two conditions, compatibility, and evidence on readings only

1. Under a constant interface neither condition of `descent_all_targets_iff_retains_and_compFerrers` gives the other.
   `P4` is a single component, so `RetainsComp` holds (`P4_retains`), and it is not Ferrers (`P4_not_noSplit`).
   The components of the diagonal `E1` are Ferrers and the constant interface does not retain them
   (`E1_compFerrers_not_retains`).
2. An injective interface always has Ferrers fibres, whether or not it is compatible.  So without compatibility a
   restriction can split a component although every target descends stably (`P4_id_stable_but_splits`), and
   `descent_all_targets_iff_retains_and_compFerrers` needs its hypothesis of compatibility.
3. One-sided evidence (only readings restricted): every target into a nontrivial type descends stably iff any two
   readings realized in a fibre share an inside neighbour (`descentStableW_all_iff`), and a triangle separates this
   condition from `FiberFerrers`.
4. No condition on the realized inside values and readings alone decides whether every target descends stably for the
   constant interface: the diagonal and the full square realize the same ones (`no_range_criterion_for_stableDescent`).
-/

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent.Counterexamples

open StableDescent

/-! ## 1. Retaining components and Ferrers components -/

/-- The pairs `A0, A1, B1, B2` with `A, B = 0, 1`. -/
def P4 : Fin 2 → Fin 3 → Prop := fun x y =>
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

instance : ∀ x y, Decidable (P4 x y) := fun _ _ => by unfold P4; infer_instance

theorem P4_retains : RetainsComp P4 (fun _ => ()) := by
  intro x x' y y' _ _ _
  have h01 : Comp P4 (Sum.inl 0) (Sum.inl 1) :=
    comp_of_common_reading (y := 1) (by decide) (by decide)
  fin_cases x <;> fin_cases x'
  · exact Relation.EqvGen.refl _
  · exact h01
  · exact h01.symm
  · exact Relation.EqvGen.refl _

theorem P4_not_noSplit : ¬ CompFerrers P4 := by
  intro h
  have := h 0 1 0 2 (by decide) (by decide)
    (comp_of_common_reading (y := 1) (by decide) (by decide))
  revert this; decide

theorem E1_compFerrers_not_retains : CompFerrers E1 ∧ ¬ RetainsComp E1 (fun _ => ()) := by
  have h : CompFerrers E1 := by
    rintro x x' _ _ rfl rfl hc
    exact .inl ((comp_invariant (Sum.elim (x = ·) (x = ·)) (fun _ _ e => by cases e; rfl) hc).1 rfl)
  exact ⟨h, fun h' => E1_not_stableDescent ((descent_all_targets_iff_retains_and_compFerrers (B := Fin 2)
    (J := fun _ => ()) fun _ _ _ => rfl).2 ⟨h', h⟩ id)⟩

/-! ## 2. Injective interfaces without compatibility -/

theorem fiberFerrers_of_injective {X Y V : Type*} (R : X → Y → Prop) (I : X → V)
    (hI : Function.Injective I) : FiberFerrers R I := by
  intro x x' y y' _ h' hxx
  cases hI hxx
  exact Or.inl h'

theorem P4_id_stable_but_splits :
    (∀ q : Fin 2 → Bool, DescentStable P4 id q) ∧ ¬ CompFerrers P4 := by
  refine ⟨(descent_all_targets_iff_fiberFerrers P4 id).2
    (fiberFerrers_of_injective P4 id Function.injective_id), P4_not_noSplit⟩

/-! ## 3. One-sided evidence -/

/-- Stable descent when evidence restricts readings only. -/
def DescentStableW {X Y V B : Type*} (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ W : Set Y, ExtDet (Restrict R Set.univ W) q → IfaceDet (Restrict R Set.univ W) I q

/-- Fibre condition for one-sided evidence: readings realized in one fibre share an
inside neighbour. -/
def FiberCommonValue {X Y V : Type*} (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → ∃ x'', R x'' y ∧ R x'' y'

theorem descentStableW_of_commonValue {X Y V B : Type*} {R : X → Y → Prop} {I : X → V}
    (h : FiberCommonValue R I) (q : X → B) : DescentStableW R I q := by
  rintro W hext x x' y y' ⟨hxy, -, hy⟩ ⟨hx'y', -, hy'⟩ hI
  obtain ⟨z, hz, hz'⟩ := h x x' y y' hxy hx'y' hI
  exact (hext x z y ⟨hxy, trivial, hy⟩ ⟨hz, trivial, hy⟩).trans
    (hext z x' y' ⟨hz', trivial, hy'⟩ ⟨hx'y', trivial, hy'⟩)

theorem descentStableW_all_iff {X Y V B : Type*} [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → B, DescentStableW R I q) ↔ FiberCommonValue R I := by
  classical
  refine ⟨fun h x x' y y' hxy hx'y' hI => ?_, fun h q => descentStableW_of_commonValue h q⟩
  by_contra! hn
  obtain ⟨b, b', hb⟩ := exists_pair_ne B
  have := h (fun z => if R z y then b else b') {y, y'} (by
    rintro a c z ⟨ha, -, hz⟩ ⟨hc, -, -⟩
    obtain rfl | rfl := hz
    · simp [ha, hc]
    · have h1 : ¬ R a y := fun k => hn a k ha
      have h2 : ¬ R c y := fun k => hn c k hc
      simp [h1, h2]) x x' y y' ⟨hxy, trivial, by simp⟩ ⟨hx'y', trivial, by simp⟩ hI
  have h1 : ¬ R x' y := fun k => hn x' k hx'y'
  simp [hxy, h1, hb] at this

/-- The triangle: each inside value reads two of the three readings, `{0, 1}`, `{1, 2}` and `{0, 2}`. -/
def Tri' : Fin 3 → Fin 3 → Prop := fun x y =>
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨
  (x = 2 ∧ y = 0) ∨ (x = 2 ∧ y = 2)

instance : ∀ x y, Decidable (Tri' x y) := fun _ _ => by unfold Tri'; infer_instance

theorem Tri_commonValue : FiberCommonValue Tri' (fun _ => ()) := by
  intro x x' y y' _ _ _
  fin_cases y <;> fin_cases y' <;> decide

theorem Tri_not_fiberFerrers : ¬ FiberFerrers Tri' (fun _ => ()) := by
  intro h
  have := h 0 1 0 2 (by decide) (by decide) rfl
  revert this; decide

theorem Tri_oneSided_not_rectangle :
    (∀ q : Fin 3 → Prop, DescentStableW Tri' (fun _ => ()) q) ∧
      ¬ ∀ q : Fin 3 → Prop, DescentStable Tri' (fun _ => ()) q := by
  refine ⟨(descentStableW_all_iff _ _).2 Tri_commonValue, ?_⟩
  rw [descent_all_targets_iff_fiberFerrers]
  exact Tri_not_fiberFerrers

end Cascade.Inquiry.EvidenceRestriction.StableDescent.Counterexamples

/-! ## 4. Realized inside values and readings -/

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

theorem no_range_criterion_for_stableDescent :
    ¬ ∃ C : Set (Fin 2) → Set (Fin 2) → Prop, ∀ R : Fin 2 → Fin 2 → Prop,
      (∀ q : Fin 2 → Fin 2, DescentStable R (fun _ => ()) q) ↔ C {x | ∃ y, R x y} {y | ∃ x, R x y} := by
  rintro ⟨C, hC⟩
  have hfull := (hC fun _ _ => True).1 ((descent_all_targets_iff_fiberFerrers _ _).2
    fun _ _ _ _ _ _ _ => Or.inl trivial)
  refine E1_not_stableDescent ((hC E1).2 ?_ id)
  simpa [E1] using hfull

end Cascade.Inquiry.EvidenceRestriction.StableDescent
