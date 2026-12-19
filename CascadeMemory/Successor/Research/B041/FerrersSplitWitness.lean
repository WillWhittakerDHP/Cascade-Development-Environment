import Research.B041.StableDescent

/-!
# Critic probes for n87gt9ep (B041, critic-1)

1. `P4`: a single non-Ferrers component under a constant interface. RetainsComp holds,
   CompFerrers fails (a restriction splits the component, `compFerrers_iff_noSplit`), so stable descent of all targets fails for splitting alone
   (E3 of the card also fails RetainsComp, through its isolated component C3).
2. Without compatibility, an injective interface always has Ferrers fibres: the
   "timing matters" reading needs compatibility.
3. One-sided evidence (only readings restricted): exact all-target criterion
   "any two readings realized in a fibre share an inside neighbour", and the
   triangle witness separating it from FiberFerrers.
-/

namespace CascadeResearch.B041.StableDescent.Critic

open CascadeResearch.B041.StableDescent
open CascadeResearch.Wholes (Pres1)

/-! ## 1. Splitting alone breaks stable descent -/

/-- `P4`: A0, A1, B1, B2 (A = 0, B = 1). One component, not Ferrers. -/
def P4 : Fin 2 → Fin 3 → Prop := fun x y =>
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

instance : ∀ x y, Decidable (P4 x y) := fun _ _ => by unfold P4; infer_instance

theorem P4_pres1 : Pres1 P4 (fun _ => ()) (fun _ => ()) := fun _ _ _ => rfl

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

theorem P4_not_all_targets : ¬ ∀ q : Fin 2 → Bool, DescentStable P4 (fun _ => ()) q := by
  rw [descent_all_targets_iff_retains_and_compFerrers P4_pres1]
  exact fun h => P4_not_noSplit h.2

/-- Unrestricted descent (U = W = univ) holds on P4 for every target: the failure is
caused by evidence only. -/
theorem P4_unrestricted (q : Fin 2 → Bool) : ExtDet P4 q → IfaceDet P4 (fun _ => ()) q := by
  intro h x x' y y' _ _ _
  have e : q 0 = q 1 := h 0 1 1 (by decide) (by decide)
  fin_cases x <;> fin_cases x' <;> simp [e]

/-! ## 2. Without compatibility, a fine interface always works -/

theorem fiberFerrers_of_injective {X Y V : Type*} (R : X → Y → Prop) (I : X → V)
    (hI : Function.Injective I) : FiberFerrers R I := by
  intro x x' y y' _ h' hxx
  cases hI hxx
  exact Or.inl h'

/-- The title's second equivalence needs compatibility: with the identity interface on P4
(not compatible with any `J`, since reading 1 sees both inside values) every target is
stably descending, yet a restriction splits P4's component. -/
theorem P4_id_stable_but_splits :
    (∀ q : Fin 2 → Bool, DescentStable P4 id q) ∧ ¬ CompFerrers P4 := by
  refine ⟨(descent_all_targets_iff_fiberFerrers P4 id).2
    (fiberFerrers_of_injective P4 id Function.injective_id), P4_not_noSplit⟩

theorem P4_id_not_pres1 (J : Fin 3 → Fin 2) : ¬ Pres1 P4 id J := by
  intro h
  have h0 := h 0 1 (by decide)
  have h1 := h 1 1 (by decide)
  simp only [id] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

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

theorem commonValue_of_descentStableW {X Y V : Type*} {R : X → Y → Prop} {I : X → V}
    (h : ∀ q : X → Prop, DescentStableW R I q) : FiberCommonValue R I := by
  intro x x' y y' hxy hx'y' hI
  by_contra hn
  push Not at hn
  have hext : ExtDet (Restrict R Set.univ {y, y'}) (fun z => R z y) := by
    rintro a b c ⟨ha, -, hc⟩ ⟨hb, -, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact propext ⟨fun _ => hb, fun _ => ha⟩
    · exact propext ⟨fun h1 => absurd ha (hn a h1), fun h1 => absurd hb (hn b h1)⟩
  have := h (fun z => R z y) {y, y'} hext x x' y y' ⟨hxy, trivial, by simp⟩
    ⟨hx'y', trivial, by simp⟩ hI
  have t : R x y = R x' y := this
  have hx' : R x' y := t ▸ hxy
  exact hn x' hx' hx'y'

theorem descentStableW_all_iff {X Y V : Type*} (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → Prop, DescentStableW R I q) ↔ FiberCommonValue R I :=
  ⟨commonValue_of_descentStableW, fun h q => descentStableW_of_commonValue h q⟩

/-- Triangle: N(a) = {1,2}, N(b) = {2,3}, N(c) = {1,3} (readings 0,1,2 here). -/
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

end CascadeResearch.B041.StableDescent.Critic
