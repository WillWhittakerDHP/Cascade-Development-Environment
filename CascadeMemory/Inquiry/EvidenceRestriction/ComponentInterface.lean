import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent

/-!
# The component as an interface

The component of an admitted pair can be read from either side, so it is itself a compatible interface, the
finest one (`iface_const_on_comp`: it determines every compatible interface value).  `I` retains components iff the
component factors through `I` on realized inside values (`retainsComp_iff_ifaceDet`).

For an arbitrary compatible interface `I`, at a realized reading, the answers
the component leaves open lie within those `I` leaves open, and are the same if `I` retains components.  The component
keeps every later uniform verdict, for all targets into a nontrivial type, exactly when each component is Ferrers.
When some component is not Ferrers, for every compatible interface there is evidence after which the component of the
restricted relation, which every reading settles and which determines the old one, does not factor through the
interface (`exists_restriction_comp_lost`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Organization.Correspondence.Wholes (Pres1)
open Organization.Incidence.TwoSortedRoutes (Step)

variable {X Y V B : Type*} {R : X → Y → Prop} {I : X → V} {J : Y → V}

/-- The component of an inside value. -/
def insideComp (R : X → Y → Prop) (x : X) : Quot (Step R) := Quot.mk _ (Sum.inl x)

/-- The component of a reading. -/
def outsideComp (R : X → Y → Prop) (y : Y) : Quot (Step R) := Quot.mk _ (Sum.inr y)

theorem insideComp_eq_iff {x x' : X} :
    insideComp R x = insideComp R x' ↔ StableDescent.Comp R (Sum.inl x) (Sum.inl x') :=
  Quot.eq

theorem pres1_comp (R : X → Y → Prop) : Pres1 R (insideComp R) (outsideComp R) :=
  fun _ _ h => Quot.sound h

theorem retainsComp_iff_ifaceDet : RetainsComp R I ↔ IfaceDet R I (insideComp R) := by
  simp only [RetainsComp, IfaceDet, insideComp_eq_iff]

/-! ## Without compatibility -/

theorem FiberFerrers.commonReading (h : FiberFerrers R I) {x x' : X} {y y' : Y} (hxy : R x y) (hx'y' : R x' y')
    (hI : I x = I x') : ∃ z, R x z ∧ R x' z :=
  (h x x' y y' hxy hx'y' hI).elim (⟨y', ·, hx'y'⟩) (⟨y, hxy, ·⟩)

theorem FiberFerrers.retainsComp (h : FiberFerrers R I) : RetainsComp R I :=
  fun _ _ _ _ hxy hx'y' hI =>
    let ⟨_, hz, hz'⟩ := h.commonReading hxy hx'y' hI
    comp_of_common_reading hz hz'

theorem RetainsComp.fiberFerrers (h : RetainsComp R I) (hF : CompFerrers R) : FiberFerrers R I :=
  fun x x' y y' hxy hx'y' hI => hF x x' y y' hxy hx'y' (h x x' y y' hxy hx'y' hI)

/-! ## Answers at a reading, in its component, and at its interface value -/

theorem ifaceField_comp_subset (hc : Pres1 R I J) (q : X → B) {y : Y} (hy : ∃ x, R x y) :
    IfaceField R (insideComp R) q (outsideComp R y) ⊆ IfaceField R I q (J y) := by
  obtain ⟨x₀, h₀⟩ := hy
  rintro _ ⟨x, y', hx, hK, rfl⟩
  exact ⟨x, y', hx, (iface_const_on_comp hc
    (insideComp_eq_iff.1 (hK.trans (pres1_comp R x₀ y h₀).symm))).trans (hc x₀ y h₀), rfl⟩

theorem ifaceField_comp_eq (hc : Pres1 R I J) (hr : RetainsComp R I) (q : X → B) {y : Y}
    (hy : ∃ x, R x y) : IfaceField R (insideComp R) q (outsideComp R y) = IfaceField R I q (J y) := by
  refine (ifaceField_comp_subset hc q hy).antisymm ?_
  obtain ⟨x₀, h₀⟩ := hy
  rintro _ ⟨x, y', hx, hI, rfl⟩
  exact ⟨x, y', hx, (retainsComp_iff_ifaceDet.1 hr x x₀ y' y hx h₀ (hI.trans (hc x₀ y h₀).symm)).trans
    (pres1_comp R x₀ y h₀), rfl⟩

/-! ## Interfaces fixed before the evidence -/

theorem descent_comp_iff_compFerrers [Nontrivial B] (R : X → Y → Prop) :
    (∀ q : X → B, DescentStable R (insideComp R) q) ↔ CompFerrers R := by
  rw [descent_all_targets_iff_retains_and_compFerrers (pres1_comp R), retainsComp_iff_ifaceDet]
  exact and_iff_right fun _ _ _ _ _ _ h => h

theorem exists_restriction_comp_lost (hc : Pres1 R I J) (hF : ¬ CompFerrers R) :
    ∃ U W, let R' := Restrict R U W
      ExtDet R' (insideComp R') ∧ IfaceDet R' (insideComp R') (insideComp R) ∧
        ¬ IfaceDet R' I (insideComp R') := by
  obtain ⟨x, x', y, y', hK, h, h', hn⟩ := not_compFerrers_box_splits hF
  exact ⟨_, _, fun _ _ _ ha hb => insideComp_eq_iff.2 (comp_of_common_reading ha hb),
    fun _ _ _ _ _ _ he => insideComp_eq_iff.2 (insideComp_eq_iff.1 he).of_restrict,
    fun hd => hn (insideComp_eq_iff.1 (hd x x' y y' h h' (iface_const_on_comp hc hK)))⟩

/-! ## Rectangular fibres -/

theorem FiberRect.fiberFerrers (h : FiberRect R I) : FiberFerrers R I :=
  fun x x' y y' hxy hx'y' hI => Or.inr (h x x' y y' hxy hx'y' hI)

theorem RetainsComp.iface_eq_iff (hr : RetainsComp R I) (hc : Pres1 R I J) {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') : I x = I x' ↔ insideComp R x = insideComp R x' :=
  ⟨retainsComp_iff_ifaceDet.1 hr x x' y y' hxy hx'y', fun h => iface_const_on_comp hc (insideComp_eq_iff.1 h)⟩

theorem FiberRect.difunctional (h : FiberRect R I) (hc : Pres1 R I J) {x x' : X} {y y' : Y}
    (h₁ : R x y) (h₂ : R x' y) (h₃ : R x' y') : R x y' :=
  h x' x y' y h₃ h₁ ((hc x' y h₂).trans (hc x y h₁).symm)

end Cascade.Inquiry.EvidenceRestriction.StableDescent
