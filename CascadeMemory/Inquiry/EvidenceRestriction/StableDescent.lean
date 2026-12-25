import Mathlib
import Cascade.Assembly
import CascadeMemory.Organization.Correspondence.Wholes
import CascadeMemory.Organization.Incidence.TwoSortedRoutes
import CascadeMemory.Assembly.Surgery.Zigzag

/-!
# Stable descent under evidence restriction

Setting: inside values `X`, outside readings `Y`, admitted edges `R : X → Y → Prop`,
an interface `I : X → V` (with, where needed, a compatible `J : Y → V`), and a target `q : X → B`.
Evidence restricts the relation to `Restrict R U W x y := R x y ∧ x ∈ U ∧ y ∈ W`.

* `ExtDet R q`   : every reading settles `q` uniformly.
* `IfaceDet R I q` : `q` factors through `I` on realized inside values.

Main results:
* One target: `descent_iff_nested`, and `descent_all_restrictions_iff`: `q` descends stably iff, whenever `R x y`
  and `R x' y'` with `I x = I x'` and `q x ≠ q x'`, also `R x y'` or `R x' y`.
* All targets: `descent_all_targets_iff_fiberFerrers`.
* A restriction of a Ferrers relation is Ferrers (`Ferrers.restrict`).
* Components: `fiberFerrers_iff_retains_and_compFerrers`, `compFerrers_iff_noSplit`,
  `not_compFerrers_box_splits`, `descent_all_targets_iff_retains_and_compFerrers`.
* Examples `E1` (`E1_not_stableDescent`) and `E2` (`E2_stableDescent`).
* The answer field: `fieldStable_iff`, `verdictStable_iff`, `absorbing_iff_equal_readings`,
  `FieldStable.descentStable`, `fieldStable_all_targets_iff`; it asks more than stable descent (`E2_separates`).
* For a case family, two cases are joined by links exactly when their inside values lie in one component
  (`Bridge.eqvGen_link_iff_comp`), and retaining components is the zigzag condition `Assembly.Surgery.Zigzag.Zigzag`
  (`Bridge.zigzag_iff_retainsComp`).

Compatibility `Pres1 R I J`, that is `∀ x y, R x y → I x = J y`, is used only where a component must lie in one
interface fiber (`fiberFerrers_iff_retains_and_compFerrers` and its corollaries).
-/

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Relation
open Organization.Correspondence.Wholes (Pres1)
open Organization.Incidence.TwoSortedRoutes (Step)

variable {X Y V B : Type*}

/-- Restriction of the admitted edges by evidence `U ⊆ X` on inside values and `W ⊆ Y` on readings. -/
def Restrict (R : X → Y → Prop) (U : Set X) (W : Set Y) : X → Y → Prop :=
  fun x y => R x y ∧ x ∈ U ∧ y ∈ W

/-- The exterior reading settles `q` uniformly. -/
def ExtDet (R : X → Y → Prop) (q : X → B) : Prop :=
  ∀ x x' y, R x y → R x' y → q x = q x'

/-- `q` factors through `I` on realized inside values. -/
def IfaceDet (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → q x = q x'

/-! Compatibility of the interface pair `(I, J)` with `R` is `Pres1 R I J`
(`Cascade.Organization.Correspondence.Wholes.Pres1`): every admitted edge joins equal interface values. -/

/-- Ferrers relation: also called a biorder, or a perfect Guttman scale; as a bipartite graph, one with no
induced `2K₂` (a chain or difference graph). -/
def Ferrers (R : X → Y → Prop) : Prop :=
  ∀ x x' y y', R x y → R x' y' → (R x y' ∨ R x' y)

/-- Ferrers on each interface fiber. -/
def FiberFerrers (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → (R x y' ∨ R x' y)

/-- Stable descent for target `q`: under every restriction, exterior determination
implies interface determination. -/
def DescentStable (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ (U : Set X) (W : Set Y), ExtDet (Restrict R U W) q → IfaceDet (Restrict R U W) I q

/-! ## One target -/

theorem descent_all_restrictions_iff (R : X → Y → Prop) (I : X → V) (q : X → B) :
    DescentStable R I q ↔
      ∀ x x' y y', R x y → R x' y' → I x = I x' → q x ≠ q x' → (R x y' ∨ R x' y) := by
  constructor
  · intro h x x' y y' hxy hx'y' hI hq
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    have hext : ExtDet (Restrict R {x, x'} {y, y'}) q := by
      rintro a b z ⟨hRa, ha, hz⟩ ⟨hRb, hb, -⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hz
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hz with rfl | rfl <;>
        first
        | rfl
        | exact absurd hRa h1
        | exact absurd hRa h2
        | exact absurd hRb h1
        | exact absurd hRb h2
    exact hq (h _ _ hext x x' y y' ⟨hxy, by simp, by simp⟩ ⟨hx'y', by simp, by simp⟩ hI)
  · intro h U W hext x x' y y' ⟨hxy, hx, hy⟩ ⟨hx'y', hx', hy'⟩ hI
    by_contra hq
    rcases h x x' y y' hxy hx'y' hI hq with hc | hc
    · exact hq (hext x x' y' ⟨hc, hx, hy'⟩ ⟨hx'y', hx', hy'⟩)
    · exact hq (hext x x' y ⟨hxy, hx, hy⟩ ⟨hc, hx', hy⟩)

theorem descent_iff_nested (R : X → Y → Prop) (I : X → V) (q : X → B) :
    DescentStable R I q ↔
      ∀ x x', (∃ y, R x y) → (∃ y, R x' y) → I x = I x' → q x ≠ q x' →
        ({y | R x y} ⊆ {y | R x' y} ∨ {y | R x' y} ⊆ {y | R x y}) := by
  rw [descent_all_restrictions_iff]
  constructor
  · intro h x x' _ _ hI hq
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    obtain ⟨y', hy'x, hy'x'⟩ := Set.not_subset.mp h1
    obtain ⟨y, hyx', hyx⟩ := Set.not_subset.mp h2
    rcases h x x' y' y hy'x hyx' hI hq with hc | hc
    · exact hyx hc
    · exact hy'x' hc
  · intro h x x' y y' hxy hx'y' hI hq
    rcases h x x' ⟨y, hxy⟩ ⟨y', hx'y'⟩ hI hq with hs | hs
    · exact Or.inr (hs hxy)
    · exact Or.inl (hs hx'y')

/-! ## All targets -/

theorem descent_all_targets_iff_fiberFerrers [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → B, DescentStable R I q) ↔ FiberFerrers R I := by
  simp only [descent_all_restrictions_iff]
  constructor
  · intro h x x' y y' hxy hx'y' hI
    classical
    by_cases hxx : x = x'
    · subst hxx; exact Or.inl hx'y'
    obtain ⟨b0, b1, hb⟩ := exists_pair_ne B
    refine h (fun z => if z = x then b0 else b1) x x' y y' hxy hx'y' hI ?_
    simp [Ne.symm hxx, hb]
  · intro h q x x' y y' hxy hx'y' hI _
    exact h x x' y y' hxy hx'y' hI

/-! ## Components of the bipartite graph -/

/-- Components: the equivalence generated by the edges, in either direction (zigzag connectivity). -/
def Comp (R : X → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop :=
  EqvGen (Step R)

theorem comp_edge {R : X → Y → Prop} {x : X} {y : Y} (h : R x y) :
    StableDescent.Comp R (Sum.inl x) (Sum.inr y) :=
  EqvGen.rel _ _ h

theorem Comp.symm {R : X → Y → Prop} {a b : X ⊕ Y} (h : StableDescent.Comp R a b) : StableDescent.Comp R b a :=
  EqvGen.symm _ _ h

theorem Comp.trans {R : X → Y → Prop} {a b c : X ⊕ Y} (h : StableDescent.Comp R a b) (h' : StableDescent.Comp R b c) :
    StableDescent.Comp R a c :=
  EqvGen.trans _ _ _ h h'

theorem comp_of_common_reading {R : X → Y → Prop} {x x' : X} {y : Y}
    (h : R x y) (h' : R x' y) : StableDescent.Comp R (Sum.inl x) (Sum.inl x') :=
  (comp_edge h).trans (comp_edge h').symm

theorem Comp.mono {R R' : X → Y → Prop} (hRR : ∀ x y, R x y → R' x y) {a b : X ⊕ Y}
    (h : StableDescent.Comp R a b) : StableDescent.Comp R' a b := by
  refine EqvGen.mono ?_ a b h
  intro u v huv
  rcases u with u | u <;> rcases v with v | v <;> simp_all [Step]

theorem Comp.of_restrict {R : X → Y → Prop} {U : Set X} {W : Set Y} {a b : X ⊕ Y}
    (h : StableDescent.Comp (Restrict R U W) a b) : StableDescent.Comp R a b :=
  Comp.mono (fun _ _ h => h.1) h

theorem comp_invariant {R : X → Y → Prop} (P : X ⊕ Y → Prop)
    (hP : ∀ x y, R x y → (P (Sum.inl x) ↔ P (Sum.inr y))) {a b : X ⊕ Y}
    (h : StableDescent.Comp R a b) : (P a ↔ P b) := by
  induction h with
  | rel u v huv =>
    rcases u with u | u <;> rcases v with v | v <;> simp only [Step] at huv
    · exact hP u v huv
    · exact (hP v u huv).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem iface_const_on_comp {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) {x x' : X} (h : StableDescent.Comp R (Sum.inl x) (Sum.inl x')) : I x = I x' := by
  have key : ∀ v : V, (Sum.elim I J (Sum.inl x) = v ↔ Sum.elim I J (Sum.inl x') = v) :=
    fun v => comp_invariant (fun a => Sum.elim I J a = v)
      (fun x y hxy => by simp [hc x y hxy]) h
  simpa using (key (I x')).mpr rfl

/-! ## Restrictions of Ferrers relations -/

theorem Ferrers.restrict {R : X → Y → Prop} (hF : Ferrers R) (U : Set X) (W : Set Y) :
    Ferrers (Restrict R U W) := by
  rintro x x' y y' ⟨hxy, hx, hy⟩ ⟨hx'y', hx', hy'⟩
  rcases hF x x' y y' hxy hx'y' with h | h
  · exact Or.inl ⟨h, hx, hy'⟩
  · exact Or.inr ⟨h, hx', hy⟩

/-! ## Retaining components, and Ferrers components -/

/-- `I` retains components: two realized inside values in one interface fiber are connected. -/
def RetainsComp (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → StableDescent.Comp R (Sum.inl x) (Sum.inl x')

/-- Each component is Ferrers. -/
def CompFerrers (R : X → Y → Prop) : Prop :=
  ∀ x x' y y', R x y → R x' y' → StableDescent.Comp R (Sum.inl x) (Sum.inl x') → (R x y' ∨ R x' y)

theorem Ferrers.compFerrers {R : X → Y → Prop} (hF : Ferrers R) : CompFerrers R :=
  fun x x' y y' h h' _ => hF x x' y y' h h'

theorem fiberFerrers_iff_retains_and_compFerrers {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) : FiberFerrers R I ↔ RetainsComp R I ∧ CompFerrers R := by
  constructor
  · intro h
    refine ⟨fun x x' y y' hxy hx'y' hI => ?_, fun x x' y y' hxy hx'y' hcomp => ?_⟩
    · rcases h x x' y y' hxy hx'y' hI with h1 | h1
      · exact comp_of_common_reading h1 hx'y'
      · exact comp_of_common_reading hxy h1
    · exact h x x' y y' hxy hx'y' (iface_const_on_comp hc hcomp)
  · rintro ⟨hret, hcf⟩ x x' y y' hxy hx'y' hI
    exact hcf x x' y y' hxy hx'y' (hret x x' y y' hxy hx'y' hI)

theorem box_splits {R : X → Y → Prop} {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') (h1 : ¬ R x y') (h2 : ¬ R x' y) :
    Restrict R {x, x'} {y, y'} x y ∧ Restrict R {x, x'} {y, y'} x' y' ∧
      ¬ StableDescent.Comp (Restrict R {x, x'} {y, y'}) (Sum.inl x) (Sum.inl x') := by
  have hxx : x ≠ x' := by rintro rfl; exact h1 hx'y'
  have hyy : y ≠ y' := by rintro rfl; exact h1 hxy
  refine ⟨⟨hxy, by simp, by simp⟩, ⟨hx'y', by simp, by simp⟩, fun hc => ?_⟩
  let P : X ⊕ Y → Prop := Sum.elim (fun a => a = x) (fun b => b = y)
  have hP : ∀ a b, Restrict R {x, x'} {y, y'} a b → (P (Sum.inl a) ↔ P (Sum.inr b)) := by
    rintro a b ⟨hab, ha, hb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    simp only [P, Sum.elim_inl, Sum.elim_inr]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · exact absurd hab h1
    · exact absurd hab h2
    · simp [Ne.symm hxx, Ne.symm hyy]
  have := (comp_invariant P hP hc).mp (by simp [P])
  simp [P] at this
  exact hxx this.symm

theorem not_compFerrers_box_splits {R : X → Y → Prop} (h : ¬ CompFerrers R) :
    ∃ x x' y y', StableDescent.Comp R (Sum.inl x) (Sum.inl x') ∧
      Restrict R {x, x'} {y, y'} x y ∧ Restrict R {x, x'} {y, y'} x' y' ∧
      ¬ StableDescent.Comp (Restrict R {x, x'} {y, y'}) (Sum.inl x) (Sum.inl x') := by
  simp only [CompFerrers, not_forall, not_or] at h
  obtain ⟨x, x', y, y', hxy, hx'y', hcomp, h1, h2⟩ := h
  exact ⟨x, x', y, y', hcomp, box_splits hxy hx'y' h1 h2⟩

theorem compFerrers_iff_noSplit (R : X → Y → Prop) :
    CompFerrers R ↔
      ∀ (U : Set X) (W : Set Y) x x' y y', Restrict R U W x y → Restrict R U W x' y' →
        StableDescent.Comp R (Sum.inl x) (Sum.inl x') →
          StableDescent.Comp (Restrict R U W) (Sum.inl x) (Sum.inl x') := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h U W x x' y y' ⟨hxy, hx, hy⟩ ⟨hx'y', hx', hy'⟩ hcomp
    rcases h x x' y y' hxy hx'y' hcomp with h1 | h1
    · exact comp_of_common_reading (R := Restrict R U W) ⟨h1, hx, hy'⟩ ⟨hx'y', hx', hy'⟩
    · exact comp_of_common_reading (R := Restrict R U W) ⟨hxy, hx, hy⟩ ⟨h1, hx', hy⟩
  by_contra hn
  obtain ⟨x, x', y, y', hcomp, hr1, hr2, hsplit⟩ := not_compFerrers_box_splits hn
  exact hsplit (h _ _ x x' y y' hr1 hr2 hcomp)

theorem descent_all_targets_iff_retains_and_compFerrers [Nontrivial B]
    {R : X → Y → Prop} {I : X → V} {J : Y → V} (hc : Pres1 R I J) :
    (∀ q : X → B, DescentStable R I q) ↔ RetainsComp R I ∧ CompFerrers R := by
  rw [descent_all_targets_iff_fiberFerrers, fiberFerrers_iff_retains_and_compFerrers hc]

/-! ## Examples -/

/-- The diagonal `{00, 11}`. -/
def E1 : Fin 2 → Fin 2 → Prop := fun x y => x = y

theorem E1_not_stableDescent : ¬ DescentStable E1 (fun _ => ()) (id : Fin 2 → Fin 2) := by
  rw [descent_all_restrictions_iff]
  intro h
  have := h 0 1 0 1 rfl rfl rfl (by decide)
  simp [E1] at this

/-- The pairs `{00, 10, 11}`. -/
def E2 : Fin 2 → Fin 2 → Prop := fun x y => y ≤ x

theorem E2_ferrers : Ferrers E2 := by
  unfold Ferrers E2; decide

theorem E2_stableDescent (B : Type*) (q : Fin 2 → B) : DescentStable E2 (fun _ => ()) q := by
  rw [descent_all_restrictions_iff]
  intro x x' y y' h h' _ _
  exact E2_ferrers x x' y y' h h'

/-! ## The answer field at a reading, stable under evidence -/

/-- The answers the inside values admitted at reading `y` give. -/
def FieldAt (R : X → Y → Prop) (q : X → B) (y : Y) : Set B :=
  {b | ∃ x, R x y ∧ q x = b}

/-- The answers of realized inside values with interface value `v`. -/
def IfaceField (R : X → Y → Prop) (I : X → V) (q : X → B) (v : V) : Set B :=
  {b | ∃ x y', R x y' ∧ I x = v ∧ q x = b}

/-- Under every restriction, the answer field at each surviving reading equals the answer field
of its interface value. -/
def FieldStable (R : X → Y → Prop) (I : X → V) (J : Y → V) (q : X → B) : Prop :=
  ∀ (U : Set X) (W : Set Y) y, (∃ x, Restrict R U W x y) →
    FieldAt (Restrict R U W) q y = IfaceField (Restrict R U W) I q (J y)

/-- Verdict-only form: whenever a surviving reading settles `q` uniformly, every realized inside
value with that reading's interface value has the settled answer. -/
def VerdictStable (R : X → Y → Prop) (I : X → V) (J : Y → V) (q : X → B) : Prop :=
  ∀ (U : Set X) (W : Set Y) y x, Restrict R U W x y →
    (∀ x', Restrict R U W x' y → q x' = q x) →
    ∀ x' y', Restrict R U W x' y' → I x' = J y → q x' = q x

/-- In one interface fiber, an inside value with a different answer reads every reading the other one reads. -/
def Absorbing (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → q x ≠ q x' → R x' y

theorem _root_.Cascade.Organization.Correspondence.Wholes.Pres1.restrict {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) (U : Set X) (W : Set Y) : Pres1 (Restrict R U W) I J :=
  fun x y h => hc x y h.1

theorem fieldAt_subset_ifaceField {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) (q : X → B) (y : Y) :
    FieldAt R q y ⊆ IfaceField R I q (J y) := by
  rintro b ⟨x, hxy, rfl⟩; exact ⟨x, y, hxy, hc x y hxy, rfl⟩

theorem fieldStable_iff {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) (q : X → B) : FieldStable R I J q ↔ Absorbing R I q := by
  constructor
  · intro h x x' y y' hxy hx'y' hI hq
    by_contra hn
    have hfield := h {x, x'} {y, y'} y ⟨x, hxy, by simp, by simp⟩
    have hmem : q x' ∈ IfaceField (Restrict R {x, x'} {y, y'}) I q (J y) :=
      ⟨x', y', ⟨hx'y', by simp, by simp⟩, hI.symm.trans (hc x y hxy), rfl⟩
    rw [← hfield] at hmem
    obtain ⟨z, ⟨hzy, hz, -⟩, hqz⟩ := hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hq hqz
    · exact hn hzy
  · rintro h U W y ⟨x0, hx0y, hx0, hy⟩
    refine Set.Subset.antisymm (fieldAt_subset_ifaceField (hc.restrict U W) q y) ?_
    rintro b ⟨x', y', ⟨hx'y', hx', -⟩, hI, rfl⟩
    by_cases hq : q x0 = q x'
    · exact ⟨x0, ⟨hx0y, hx0, hy⟩, hq⟩
    · exact ⟨x', ⟨h x0 x' y y' hx0y hx'y' ((hc x0 y hx0y).trans hI.symm) hq, hx', hy⟩, rfl⟩

theorem verdictStable_iff {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) (q : X → B) : VerdictStable R I J q ↔ Absorbing R I q := by
  constructor
  · intro h x x' y y' hxy hx'y' hI hq
    by_contra hn
    refine hq (h {x, x'} {y, y'} y x ⟨hxy, by simp, by simp⟩ ?_ x' y'
      ⟨hx'y', by simp, by simp⟩ (hI.symm.trans (hc x y hxy))).symm
    rintro z ⟨hzy, hz, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact absurd hzy hn
  · rintro h U W y x ⟨hxy, hx, hy⟩ huni x' y' ⟨hx'y', hx', -⟩ hI
    by_contra hq
    exact hq (huni x' ⟨h x x' y y' hxy hx'y' ((hc x y hxy).trans hI.symm) (Ne.symm hq), hx', hy⟩)

theorem fieldStable_iff_verdictStable {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) (q : X → B) : FieldStable R I J q ↔ VerdictStable R I J q := by
  rw [fieldStable_iff hc, verdictStable_iff hc]

theorem absorbing_iff_equal_readings (R : X → Y → Prop) (I : X → V) (q : X → B) :
    Absorbing R I q ↔
      ∀ x x', (∃ y, R x y) → (∃ y, R x' y) → I x = I x' → q x ≠ q x' →
        {y | R x y} = {y | R x' y} := by
  constructor
  · rintro h x x' ⟨y0, hy0⟩ ⟨y1, hy1⟩ hI hq
    ext y; constructor
    · intro hy; exact h x x' y y1 hy hy1 hI hq
    · intro hy; exact h x' x y y0 hy hy0 hI.symm (Ne.symm hq)
  · intro h x x' y y' hxy hx'y' hI hq
    have he := h x x' ⟨y, hxy⟩ ⟨y', hx'y'⟩ hI hq
    have hy : y ∈ {y | R x y} := hxy
    rw [he] at hy; exact hy

theorem Absorbing.descentStable {R : X → Y → Prop} {I : X → V} {q : X → B}
    (h : Absorbing R I q) : DescentStable R I q :=
  (descent_all_restrictions_iff R I q).mpr
    fun x x' y y' hxy hx'y' hI hq => Or.inr (h x x' y y' hxy hx'y' hI hq)

theorem FieldStable.descentStable {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) {q : X → B} (h : FieldStable R I J q) : DescentStable R I q :=
  ((fieldStable_iff hc q).mp h).descentStable

/-- Each interface fiber's realized part is a full rectangle. -/
def FiberRect (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → R x' y

theorem fiberRect_iff_equal_readings (R : X → Y → Prop) (I : X → V) :
    FiberRect R I ↔
      ∀ x x', (∃ y, R x y) → (∃ y, R x' y) → I x = I x' → {y | R x y} = {y | R x' y} := by
  constructor
  · rintro h x x' ⟨y0, hy0⟩ ⟨y1, hy1⟩ hI
    ext y; constructor
    · intro hy; exact h x x' y y1 hy hy1 hI
    · intro hy; exact h x' x y y0 hy hy0 hI.symm
  · intro h x x' y y' hxy hx'y' hI
    have he := h x x' ⟨y, hxy⟩ ⟨y', hx'y'⟩ hI
    have hy : y ∈ {y | R x y} := hxy
    rw [he] at hy; exact hy

theorem fieldStable_all_targets_iff [Nontrivial B] {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Pres1 R I J) : (∀ q : X → B, FieldStable R I J q) ↔ FiberRect R I := by
  simp only [fieldStable_iff hc]
  constructor
  · intro h x x' y y' hxy hx'y' hI
    classical
    by_cases hxx : x = x'
    · subst hxx; exact hxy
    obtain ⟨b0, b1, hb⟩ := exists_pair_ne B
    exact h (fun z => if z = x then b0 else b1) x x' y y' hxy hx'y' hI
      (by simp [Ne.symm hxx, hb])
  · intro h q x x' y y' hxy hx'y' hI _
    exact h x x' y y' hxy hx'y' hI

theorem E2_separates :
    DescentStable E2 (fun _ => ()) (id : Fin 2 → Fin 2) ∧
      ¬ FieldStable E2 (fun _ => ()) (fun _ => ()) (id : Fin 2 → Fin 2) :=
  ⟨E2_stableDescent _ _, fun h => absurd ((fieldStable_iff (fun _ _ _ => rfl) _).1 h 1 0 1 0
    (Nat.le_refl 1) (Nat.le_refl 0) rfl (by decide)) (by unfold E2; decide)⟩

/-! ## Case families and the zigzag condition

`Cascade.Assembly.Surgery.Zigzag.Zigzag` is stated for a `Cascade.Assembly.PreSurgery` over a case family `Γ`.  It is
`RetainsComp` for the incidence relation of the family. -/

namespace Bridge

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

open Surgery.Zigzag (Link Zigzag)

/-- The incidence relation realized by the case family. -/
def incidence (S : PreSurgery Γ X Y I) : X → Y → Prop :=
  fun x y => ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y

theorem incidence_pres1 (S : PreSurgery Γ X Y I) : Pres1 (incidence S) S.ι S.κ := by
  rintro x y ⟨m, hm, rfl, rfl⟩; exact S.compat m hm

theorem comp_of_eqvGen_link (S : PreSurgery Γ X Y I) {m m' : M}
    (h : Relation.EqvGen (Link S) m m') :
    StableDescent.Comp (incidence S) (Sum.inl (S.ins m)) (Sum.inl (S.ins m')) := by
  induction h with
  | rel a b hl =>
    obtain ⟨ha, hb, hi | ho⟩ := hl
    · rw [hi]; exact EqvGen.refl _
    · exact comp_of_common_reading ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, ho.symm⟩
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqvGen_link_iff_comp (S : PreSurgery Γ X Y I) {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ) :
    EqvGen (Link S) m m' ↔ StableDescent.Comp (incidence S) (Sum.inl (S.ins m)) (Sum.inl (S.ins m')) := by
  refine ⟨comp_of_eqvGen_link S, fun h => ?_⟩
  have link {a b} (ha : a ∈ Γ) (hb : b ∈ Γ) (e : S.ins a = S.ins b ∨ S.out a = S.out b) :
    EqvGen (Link S) a b := .rel _ _ ⟨ha, hb, e⟩
  -- being the value of a case linked to `m` is invariant along the incidence
  obtain ⟨a, ha, e, h⟩ := (comp_invariant (Sum.elim (fun x => ∃ a ∈ Γ, S.ins a = x ∧ EqvGen (Link S) m a)
      fun y => ∃ a ∈ Γ, S.out a = y ∧ EqvGen (Link S) m a) (by
    rintro _ _ ⟨b, hb, rfl, rfl⟩
    exact ⟨fun ⟨a, ha, e, h⟩ => ⟨b, hb, rfl, h.trans _ _ _ (link ha hb (.inl e))⟩,
      fun ⟨a, ha, e, h⟩ => ⟨b, hb, rfl, h.trans _ _ _ (link ha hb (.inr e))⟩⟩) h).1 ⟨m, hm, rfl, .refl _⟩
  exact h.trans _ _ _ (link ha hm' (.inl e))

theorem zigzag_iff_retainsComp (S : PreSurgery Γ X Y I) :
    Zigzag S ↔ RetainsComp (incidence S) S.ι := by
  constructor
  · rintro hz x x' y y' ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ hI
    exact comp_of_eqvGen_link S (hz m hm m' hm' hI)
  · exact fun h m hm m' hm' hι =>
      (eqvGen_link_iff_comp S hm hm').2 (h _ _ _ _ ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ hι)

theorem descent_all_targets_iff_zigzag_and_compFerrers {B : Type*} [Nontrivial B]
    (S : PreSurgery Γ X Y I) :
    (∀ q : X → B, DescentStable (incidence S) S.ι q) ↔
      Zigzag S ∧ CompFerrers (incidence S) := by
  rw [descent_all_targets_iff_retains_and_compFerrers (incidence_pres1 S),
    zigzag_iff_retainsComp]

end Bridge

end Cascade.Inquiry.EvidenceRestriction.StableDescent
