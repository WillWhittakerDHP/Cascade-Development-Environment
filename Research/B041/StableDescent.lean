import Mathlib
import Cascade.Assembly

/-!
# Stable descent under evidence restriction (B041)

Setting: inside values `X`, outside readings `Y`, admitted edges `R : X → Y → Prop`,
an interface `I : X → V` (with, where needed, a compatible `J : Y → V`), and a target `q : X → B`.
Evidence restricts the relation to `Restrict R U W x y := R x y ∧ x ∈ U ∧ y ∈ W`.

* `ExtDet R q`   : every reading settles `q` uniformly.
* `IfaceDet R I q` : `q` factors through `I` on realized inside values.

Main results:
* `descent_all_restrictions_iff` (Theorem 1) and `crossing_iff_nested` (Theorem 1').
* `descent_all_targets_iff_fiberFerrers` (Theorem 2).
* `Ferrers.common_reading`, `Ferrers.comp`, `Ferrers.restrict` (Theorem 3a).
* `fiberFerrers_iff_retains_and_compFerrers`, `compFerrers_iff_noSplit`,
  `not_compFerrers_box_splits`, `descent_all_targets_iff_retains_and_noSplit` (Theorem 3b).
* Examples `E1`, `E2`, `E3`.
* Theorem 4 (answer field): `fieldStable_iff`, `verdictStable_iff`,
  `absorbing_iff_equal_readings`, `FieldStable.descentStable`, `fieldStable_all_targets_iff`,
  separation `E2_separates`.
* Bridge to B3-A06 `Zigzag`: `Bridge.zigzag_iff_retainsComp`.

Compatibility `∀ x y, R x y → I x = J y` is used only where a component must lie in one
interface fiber (`fiberFerrers_iff_retains_and_compFerrers` and its corollaries).
-/

namespace CascadeResearch.B041.StableDescent

open Relation

variable {X Y V B : Type*}

/-- Restriction of admitted edges by evidence `U ⊆ X`, `W ⊆ Y`. -/
def Restrict (R : X → Y → Prop) (U : Set X) (W : Set Y) : X → Y → Prop :=
  fun x y => R x y ∧ x ∈ U ∧ y ∈ W

/-- The exterior reading settles `q` uniformly. -/
def ExtDet (R : X → Y → Prop) (q : X → B) : Prop :=
  ∀ x x' y, R x y → R x' y → q x = q x'

/-- `q` factors through `I` on realized inside values. -/
def IfaceDet (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → q x = q x'

/-- Compatibility of the interface pair. -/
def Compatible (R : X → Y → Prop) (I : X → V) (J : Y → V) : Prop :=
  ∀ x y, R x y → I x = J y

/-- Crossing condition of Theorem 1 for a fixed target. -/
def Crossing (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → q x ≠ q x' → (R x y' ∨ R x' y)

/-- Ferrers relation. -/
def Ferrers (R : X → Y → Prop) : Prop :=
  ∀ x x' y y', R x y → R x' y' → (R x y' ∨ R x' y)

/-- Ferrers on each interface fiber. -/
def FiberFerrers (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → (R x y' ∨ R x' y)

/-- Stable descent for target `q`: under every restriction, exterior determination
implies interface determination. -/
def DescentStable (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ (U : Set X) (W : Set Y), ExtDet (Restrict R U W) q → IfaceDet (Restrict R U W) I q

/-! ## Theorem 1 -/

/-- **Theorem 1.** Stable descent of a fixed target under all restrictions is equivalent to
the crossing condition. -/
theorem descent_all_restrictions_iff (R : X → Y → Prop) (I : X → V) (q : X → B) :
    DescentStable R I q ↔ Crossing R I q := by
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

/-- **Theorem 1'.** Neighbourhood form: for realized `x, x'` in one interface fiber with
different targets, their reading sets are `⊆`-comparable. -/
theorem crossing_iff_nested (R : X → Y → Prop) (I : X → V) (q : X → B) :
    Crossing R I q ↔
      ∀ x x', (∃ y, R x y) → (∃ y, R x' y) → I x = I x' → q x ≠ q x' →
        ({y | R x y} ⊆ {y | R x' y} ∨ {y | R x' y} ⊆ {y | R x y}) := by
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

/-! ## Theorem 2 -/

/-- The crossing condition for every target into a nontrivial type is the fiberwise Ferrers
condition. -/
theorem crossing_all_targets_iff_fiberFerrers [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → B, Crossing R I q) ↔ FiberFerrers R I := by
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

/-- **Theorem 2.** Stable descent of every target (into any nontrivial type) under every
restriction is equivalent to `R` being Ferrers on each interface fiber. -/
theorem descent_all_targets_iff_fiberFerrers [Nontrivial B] (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → B, DescentStable R I q) ↔ FiberFerrers R I := by
  simp only [descent_all_restrictions_iff]
  exact crossing_all_targets_iff_fiberFerrers R I

/-- Theorem 2 for Boolean targets. -/
theorem descent_all_bool_targets_iff (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → Bool, DescentStable R I q) ↔ FiberFerrers R I :=
  descent_all_targets_iff_fiberFerrers R I

/-- Theorem 2 for Prop-valued targets. -/
theorem descent_all_prop_targets_iff (R : X → Y → Prop) (I : X → V) :
    (∀ q : X → Prop, DescentStable R I q) ↔ FiberFerrers R I :=
  descent_all_targets_iff_fiberFerrers R I

/-! ## Components of the bipartite graph -/

/-- The symmetric bipartite adjacency on `X ⊕ Y`. -/
def Adj (R : X → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | Sum.inl x, Sum.inr y => R x y
  | Sum.inr y, Sum.inl x => R x y
  | _, _ => False

/-- Components: the equivalence generated by edges (zigzag connectivity). -/
def Comp (R : X → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop :=
  EqvGen (Adj R)

theorem comp_edge {R : X → Y → Prop} {x : X} {y : Y} (h : R x y) :
    Comp R (Sum.inl x) (Sum.inr y) :=
  EqvGen.rel _ _ h

theorem Comp.symm {R : X → Y → Prop} {a b : X ⊕ Y} (h : Comp R a b) : Comp R b a :=
  EqvGen.symm _ _ h

theorem Comp.trans {R : X → Y → Prop} {a b c : X ⊕ Y} (h : Comp R a b) (h' : Comp R b c) :
    Comp R a c :=
  EqvGen.trans _ _ _ h h'

/-- Two inside values sharing a reading are in one component. -/
theorem comp_of_common_reading {R : X → Y → Prop} {x x' : X} {y : Y}
    (h : R x y) (h' : R x' y) : Comp R (Sum.inl x) (Sum.inl x') :=
  (comp_edge h).trans (comp_edge h').symm

/-- Components are monotone in the relation. -/
theorem Comp.mono {R R' : X → Y → Prop} (hRR : ∀ x y, R x y → R' x y) {a b : X ⊕ Y}
    (h : Comp R a b) : Comp R' a b := by
  refine EqvGen.mono ?_ a b h
  intro u v huv
  rcases u with u | u <;> rcases v with v | v <;> simp_all [Adj]

/-- A restricted component is contained in an original component. -/
theorem Comp.of_restrict {R : X → Y → Prop} {U : Set X} {W : Set Y} {a b : X ⊕ Y}
    (h : Comp (Restrict R U W) a b) : Comp R a b :=
  Comp.mono (fun _ _ h => h.1) h

/-- A predicate whose truth value is constant along every edge is constant on components. -/
theorem comp_invariant {R : X → Y → Prop} (P : X ⊕ Y → Prop)
    (hP : ∀ x y, R x y → (P (Sum.inl x) ↔ P (Sum.inr y))) {a b : X ⊕ Y}
    (h : Comp R a b) : (P a ↔ P b) := by
  induction h with
  | rel u v huv =>
    rcases u with u | u <;> rcases v with v | v <;> simp only [Adj] at huv
    · exact hP u v huv
    · exact (hP v u huv).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Under compatibility, a component lies in one interface fiber. -/
theorem iface_const_on_comp {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) {x x' : X} (h : Comp R (Sum.inl x) (Sum.inl x')) : I x = I x' := by
  have key : ∀ v : V, (Sum.elim I J (Sum.inl x) = v ↔ Sum.elim I J (Sum.inl x') = v) :=
    fun v => comp_invariant (fun a => Sum.elim I J a = v)
      (fun x y hxy => by simp [hc x y hxy]) h
  simpa using (key (I x')).mpr rfl

/-! ## Theorem 3(a): Ferrers relations do not split -/

theorem Ferrers.restrict {R : X → Y → Prop} (hF : Ferrers R) (U : Set X) (W : Set Y) :
    Ferrers (Restrict R U W) := by
  rintro x x' y y' ⟨hxy, hx, hy⟩ ⟨hx'y', hx', hy'⟩
  rcases hF x x' y y' hxy hx'y' with h | h
  · exact Or.inl ⟨h, hx, hy'⟩
  · exact Or.inr ⟨h, hx', hy⟩

/-- In a Ferrers relation any two realized inside values share a reading
(zigzag `x - y'' - x'` of length 2). -/
theorem Ferrers.common_reading {R : X → Y → Prop} (hF : Ferrers R) {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') : ∃ y'', R x y'' ∧ R x' y'' := by
  rcases hF x x' y y' hxy hx'y' with h | h
  · exact ⟨y', h, hx'y'⟩
  · exact ⟨y, hxy, h⟩

/-- In a Ferrers relation any two realized readings share an inside value. -/
theorem Ferrers.common_value {R : X → Y → Prop} (hF : Ferrers R) {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') : ∃ x'', R x'' y ∧ R x'' y' := by
  rcases hF x x' y y' hxy hx'y' with h | h
  · exact ⟨x, hxy, h⟩
  · exact ⟨x', h, hx'y'⟩

/-- **Theorem 3(a).** The realized part of a Ferrers relation is one component. -/
theorem Ferrers.comp {R : X → Y → Prop} (hF : Ferrers R) {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') : Comp R (Sum.inl x) (Sum.inl x') := by
  obtain ⟨z, h1, h2⟩ := hF.common_reading hxy hx'y'
  exact comp_of_common_reading h1 h2

/-! ## Theorem 3(b) -/

/-- `I` retains components: two realized inside values in one interface fiber are connected. -/
def RetainsComp (R : X → Y → Prop) (I : X → V) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → Comp R (Sum.inl x) (Sum.inl x')

/-- Each component is Ferrers. -/
def CompFerrers (R : X → Y → Prop) : Prop :=
  ∀ x x' y y', R x y → R x' y' → Comp R (Sum.inl x) (Sum.inl x') → (R x y' ∨ R x' y)

/-- No restriction splits a component: surviving edges in one component of `R` stay in one
component of the restricted relation. (The converse inclusion always holds:
`Comp.of_restrict`.) -/
def NoSplit (R : X → Y → Prop) : Prop :=
  ∀ (U : Set X) (W : Set Y) x x' y y', Restrict R U W x y → Restrict R U W x' y' →
    Comp R (Sum.inl x) (Sum.inl x') → Comp (Restrict R U W) (Sum.inl x) (Sum.inl x')

/-- A Ferrers relation has Ferrers components. -/
theorem Ferrers.compFerrers {R : X → Y → Prop} (hF : Ferrers R) : CompFerrers R :=
  fun x x' y y' h h' _ => hF x x' y y' h h'

/-- **Theorem 3(b), first form.** Under compatibility, fiberwise Ferrers is equivalent to
(i) `I` retains components and (ii) each component is Ferrers. -/
theorem fiberFerrers_iff_retains_and_compFerrers {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) : FiberFerrers R I ↔ RetainsComp R I ∧ CompFerrers R := by
  constructor
  · intro h
    refine ⟨fun x x' y y' hxy hx'y' hI => ?_, fun x x' y y' hxy hx'y' hcomp => ?_⟩
    · rcases h x x' y y' hxy hx'y' hI with h1 | h1
      · exact comp_of_common_reading h1 hx'y'
      · exact comp_of_common_reading hxy h1
    · exact h x x' y y' hxy hx'y' (iface_const_on_comp hc hcomp)
  · rintro ⟨hret, hcf⟩ x x' y y' hxy hx'y' hI
    exact hcf x x' y y' hxy hx'y' (hret x x' y y' hxy hx'y' hI)

/-- Each component Ferrers implies no restriction splits a component. -/
theorem CompFerrers.noSplit {R : X → Y → Prop} (h : CompFerrers R) : NoSplit R := by
  rintro U W x x' y y' ⟨hxy, hx, hy⟩ ⟨hx'y', hx', hy'⟩ hcomp
  rcases h x x' y y' hxy hx'y' hcomp with h1 | h1
  · exact comp_of_common_reading (R := Restrict R U W) ⟨h1, hx, hy'⟩ ⟨hx'y', hx', hy'⟩
  · exact comp_of_common_reading (R := Restrict R U W) ⟨hxy, hx, hy⟩ ⟨h1, hx', hy⟩

/-- **Box splitting.** If `x, x'` are in one component with edges `x y`, `x' y'` but neither
crossing edge, the restriction to the 2×2 box `{x,x'} × {y,y'}` keeps both edges and separates
`x` from `x'`. -/
theorem box_splits {R : X → Y → Prop} {x x' : X} {y y' : Y}
    (hxy : R x y) (hx'y' : R x' y') (h1 : ¬ R x y') (h2 : ¬ R x' y) :
    Restrict R {x, x'} {y, y'} x y ∧ Restrict R {x, x'} {y, y'} x' y' ∧
      ¬ Comp (Restrict R {x, x'} {y, y'}) (Sum.inl x) (Sum.inl x') := by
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

/-- A non-Ferrers component is split by some restriction to a 2×2 box. -/
theorem not_compFerrers_box_splits {R : X → Y → Prop} (h : ¬ CompFerrers R) :
    ∃ x x' y y', Comp R (Sum.inl x) (Sum.inl x') ∧
      Restrict R {x, x'} {y, y'} x y ∧ Restrict R {x, x'} {y, y'} x' y' ∧
      ¬ Comp (Restrict R {x, x'} {y, y'}) (Sum.inl x) (Sum.inl x') := by
  simp only [CompFerrers, not_forall, not_or] at h
  obtain ⟨x, x', y, y', hxy, hx'y', hcomp, h1, h2⟩ := h
  exact ⟨x, x', y, y', hcomp, box_splits hxy hx'y' h1 h2⟩

/-- **Theorem 3(b), second form.** Each component is Ferrers iff no restriction splits a
component. -/
theorem compFerrers_iff_noSplit (R : X → Y → Prop) : CompFerrers R ↔ NoSplit R := by
  refine ⟨CompFerrers.noSplit, fun h => ?_⟩
  by_contra hn
  obtain ⟨x, x', y, y', hcomp, hr1, hr2, hsplit⟩ := not_compFerrers_box_splits hn
  exact hsplit (h _ _ x x' y y' hr1 hr2 hcomp)

/-- Under compatibility: stable descent of every target under every restriction iff
`I` retains components and each component is Ferrers. -/
theorem descent_all_targets_iff_retains_and_compFerrers [Nontrivial B]
    {R : X → Y → Prop} {I : X → V} {J : Y → V} (hc : Compatible R I J) :
    (∀ q : X → B, DescentStable R I q) ↔ RetainsComp R I ∧ CompFerrers R := by
  rw [descent_all_targets_iff_fiberFerrers, fiberFerrers_iff_retains_and_compFerrers hc]

/-- Under compatibility: stable descent of every target under every restriction iff
`I` retains components and no restriction splits a component. -/
theorem descent_all_targets_iff_retains_and_noSplit [Nontrivial B]
    {R : X → Y → Prop} {I : X → V} {J : Y → V} (hc : Compatible R I J) :
    (∀ q : X → B, DescentStable R I q) ↔ RetainsComp R I ∧ NoSplit R := by
  rw [descent_all_targets_iff_retains_and_compFerrers hc, compFerrers_iff_noSplit]

/-! ## Examples -/

/-- E1: the diagonal `{00, 11}`. -/
def E1 : Fin 2 → Fin 2 → Prop := fun x y => x = y

/-- E1 with constant interface: the crossing condition fails for `q = id`, hence stable
descent fails. -/
theorem E1_not_crossing : ¬ Crossing E1 (fun _ => ()) (id : Fin 2 → Fin 2) := by
  intro h
  have := h 0 1 0 1 rfl rfl rfl (by decide)
  simp [E1] at this

theorem E1_not_stableDescent : ¬ DescentStable E1 (fun _ => ()) (id : Fin 2 → Fin 2) := by
  rw [descent_all_restrictions_iff]; exact E1_not_crossing

/-- E2: `{00, 10, 11}`. -/
def E2 : Fin 2 → Fin 2 → Prop := fun x y => y ≤ x

theorem E2_ferrers : Ferrers E2 := by
  unfold Ferrers E2; decide

/-- E2 with constant interface: every target descends under every restriction. -/
theorem E2_stableDescent (B : Type*) (q : Fin 2 → B) : DescentStable E2 (fun _ => ()) q := by
  rw [descent_all_restrictions_iff]
  intro x x' y y' h h' _ _
  exact E2_ferrers x x' y y' h h'

/-- E3: `A0, A1, B1, B2, C3` with `A, B, C = 0, 1, 2`. -/
def E3 : Fin 3 → Fin 4 → Prop := fun x y =>
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)

instance : ∀ x y, Decidable (E3 x y) := fun _ _ => by unfold E3; infer_instance

theorem E3_not_ferrers : ¬ FiberFerrers E3 (fun _ => ()) := by
  intro h
  have := h 0 1 0 2 (by decide) (by decide) rfl
  revert this; decide

/-- In E3, `A` and `B` are in one component (through reading 1). -/
theorem E3_comp_AB : Comp E3 (Sum.inl 0) (Sum.inl 1) :=
  comp_of_common_reading (y := 1) (by decide) (by decide)

/-- Removing reading 1 splits the component containing `A` and `B`: both keep edges
(`A0`, `B2`) but are no longer connected. -/
theorem E3_restriction_splits :
    Restrict E3 Set.univ {y | y ≠ 1} 0 0 ∧ Restrict E3 Set.univ {y | y ≠ 1} 1 2 ∧
      ¬ Comp (Restrict E3 Set.univ {y | y ≠ 1}) (Sum.inl 0) (Sum.inl 1) := by
  refine ⟨⟨by decide, trivial, by decide⟩, ⟨by decide, trivial, by decide⟩, fun hc => ?_⟩
  let P : Fin 3 ⊕ Fin 4 → Prop := Sum.elim (fun a => a = 0) (fun b => b = 0)
  have hP : ∀ a b, Restrict E3 Set.univ {y | y ≠ 1} a b → (P (Sum.inl a) ↔ P (Sum.inr b)) := by
    rintro a b ⟨hab, -, hb⟩
    simp only [Set.mem_ofPred_eq] at hb
    simp only [P, Sum.elim_inl, Sum.elim_inr]
    revert hab hb; revert a b; decide
  have := (comp_invariant P hP hc).mp (by simp [P])
  simp [P] at this

/-- E3 fails stable descent for some Boolean target (consistent with Theorem 2). -/
theorem E3_not_all_targets : ¬ ∀ q : Fin 3 → Bool, DescentStable E3 (fun _ => ()) q := by
  rw [descent_all_bool_targets_iff]; exact E3_not_ferrers

/-! ## Theorem 4: the answer field at a reading, stable under evidence -/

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

/-- The characterizing condition of Theorem 4: in one interface fiber, an inside value with a
different answer reads every reading the other one reads. -/
def Absorbing (R : X → Y → Prop) (I : X → V) (q : X → B) : Prop :=
  ∀ x x' y y', R x y → R x' y' → I x = I x' → q x ≠ q x' → R x' y

theorem Compatible.restrict {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) (U : Set X) (W : Set Y) : Compatible (Restrict R U W) I J :=
  fun x y h => hc x y h.1

/-- Under compatibility the inclusion `FieldAt ⊆ IfaceField` always holds. -/
theorem fieldAt_subset_ifaceField {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) (q : X → B) (y : Y) :
    FieldAt R q y ⊆ IfaceField R I q (J y) := by
  rintro b ⟨x, hxy, rfl⟩; exact ⟨x, y, hxy, hc x y hxy, rfl⟩

/-- **Theorem 4.** Field stability under every restriction is the absorbing condition. -/
theorem fieldStable_iff {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) (q : X → B) : FieldStable R I J q ↔ Absorbing R I q := by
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

/-- **Theorem 4, verdict-only form.** Same characterization. -/
theorem verdictStable_iff {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) (q : X → B) : VerdictStable R I J q ↔ Absorbing R I q := by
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
    (hc : Compatible R I J) (q : X → B) : FieldStable R I J q ↔ VerdictStable R I J q := by
  rw [fieldStable_iff hc, verdictStable_iff hc]

/-- **Theorem 4, neighbourhood form.** Realized inside values in one fiber with different
answers have equal reading sets. -/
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

theorem Absorbing.crossing {R : X → Y → Prop} {I : X → V} {q : X → B}
    (h : Absorbing R I q) : Crossing R I q :=
  fun x x' y y' hxy hx'y' hI hq => Or.inr (h x x' y y' hxy hx'y' hI hq)

/-- Field stability implies stable descent. -/
theorem FieldStable.descentStable {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) {q : X → B} (h : FieldStable R I J q) : DescentStable R I q :=
  (descent_all_restrictions_iff R I q).mpr ((fieldStable_iff hc q).mp h).crossing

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

/-- **Theorem 4, all targets.** Field stability for every target into a nontrivial type iff each
interface fiber's realized part is a full rectangle. -/
theorem fieldStable_all_targets_iff [Nontrivial B] {R : X → Y → Prop} {I : X → V} {J : Y → V}
    (hc : Compatible R I J) : (∀ q : X → B, FieldStable R I J q) ↔ FiberRect R I := by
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

/-- E2 separation witness: with no restriction (`U = W = univ`), the answer `0` is in the
interface field but not in the field at reading `1`. -/
theorem E2_field_gap :
    (0 : Fin 2) ∈ IfaceField (Restrict E2 Set.univ Set.univ) (fun _ => ()) id () ∧
      (0 : Fin 2) ∉ FieldAt (Restrict E2 Set.univ Set.univ) id 1 := by
  refine ⟨⟨0, 0, ⟨by unfold E2; decide, trivial, trivial⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨z, ⟨hz, -, -⟩, hz0⟩
  simp only [id] at hz0
  subst hz0
  exact absurd hz (by unfold E2; decide)

theorem E2_not_fieldStable :
    ¬ FieldStable E2 (fun _ => ()) (fun _ => ()) (id : Fin 2 → Fin 2) := by
  intro h
  have he := h Set.univ Set.univ 1 ⟨1, by unfold E2; decide, trivial, trivial⟩
  have := E2_field_gap
  rw [← he] at this
  exact this.2 this.1

/-- E2 separates Theorem 1 from Theorem 4: stable descent holds, field stability fails. -/
theorem E2_separates :
    DescentStable E2 (fun _ => ()) (id : Fin 2 → Fin 2) ∧
      ¬ FieldStable E2 (fun _ => ()) (fun _ => ()) (id : Fin 2 → Fin 2) :=
  ⟨E2_stableDescent _ _, E2_not_fieldStable⟩

/-! ## Bridge to the B3-A06 zigzag condition

`B3A06.Critic.Zigzag` (exp:669544bb, `COMMISSIONS/B3-A06/observability/CriticProbe.lean`) is
stated for a `Cascade.Assembly.PreSurgery` over a case family `Γ`. Its `Link` and `Zigzag` are
copied verbatim below (the experimental file is not importable here). The bridge shows that
`Zigzag S` is exactly `RetainsComp` for the incidence relation of `S`. -/

namespace Bridge

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

/-- Copied from `B3A06.Critic.Link`. -/
def Link (S : PreSurgery Γ X Y I) (m m' : M) : Prop :=
  m ∈ Γ ∧ m' ∈ Γ ∧ (S.ins m = S.ins m' ∨ S.out m = S.out m')

/-- Copied from `B3A06.Critic.Zigzag`. -/
def Zigzag (S : PreSurgery Γ X Y I) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.ι (S.ins m') → Relation.EqvGen (Link S) m m'

/-- The incidence relation realized by the case family. -/
def incidence (S : PreSurgery Γ X Y I) : X → Y → Prop :=
  fun x y => ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y

theorem incidence_compatible (S : PreSurgery Γ X Y I) : Compatible (incidence S) S.ι S.κ := by
  rintro x y ⟨m, hm, rfl, rfl⟩; exact S.compat m hm

/-- Case `m` sits at vertex `a`. -/
def At (S : PreSurgery Γ X Y I) (m : M) : X ⊕ Y → Prop
  | Sum.inl x => S.ins m = x
  | Sum.inr y => S.out m = y

theorem comp_of_eqvGen_link (S : PreSurgery Γ X Y I) {m m' : M}
    (h : Relation.EqvGen (Link S) m m') :
    Comp (incidence S) (Sum.inl (S.ins m)) (Sum.inl (S.ins m')) := by
  induction h with
  | rel a b hl =>
    obtain ⟨ha, hb, hi | ho⟩ := hl
    · rw [hi]; exact EqvGen.refl _
    · exact comp_of_common_reading ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, ho.symm⟩
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem link_of_at (S : PreSurgery Γ X Y I) {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ)
    {a : X ⊕ Y} (h : At S m a) (h' : At S m' a) : Link S m m' := by
  rcases a with x | y
  · exact ⟨hm, hm', Or.inl ((h : S.ins m = x).trans (h' : S.ins m' = x).symm)⟩
  · exact ⟨hm, hm', Or.inr ((h : S.out m = y).trans (h' : S.out m' = y).symm)⟩

theorem eqvGen_link_of_comp (S : PreSurgery Γ X Y I) {a b : X ⊕ Y}
    (h : Comp (incidence S) a b) :
    a = b ∨ ((∃ m ∈ Γ, At S m a) ∧ (∃ m ∈ Γ, At S m b) ∧
      ∀ m ∈ Γ, ∀ m' ∈ Γ, At S m a → At S m' b → Relation.EqvGen (Link S) m m') := by
  induction h with
  | rel u v huv =>
    right
    rcases u with x | y <;> rcases v with x' | y' <;> simp only [Adj] at huv
    · obtain ⟨m0, hm0, h1, h2⟩ := huv
      refine ⟨⟨m0, hm0, h1⟩, ⟨m0, hm0, h2⟩, fun m hm m' hm' ha hb => ?_⟩
      exact EqvGen.trans _ _ _
        (EqvGen.rel _ _ (link_of_at S hm hm0 (a := Sum.inl x) ha h1))
        (EqvGen.rel _ _ (link_of_at S hm0 hm' (a := Sum.inr y') h2 hb))
    · obtain ⟨m0, hm0, h1, h2⟩ := huv
      refine ⟨⟨m0, hm0, h2⟩, ⟨m0, hm0, h1⟩, fun m hm m' hm' ha hb => ?_⟩
      exact EqvGen.trans _ _ _
        (EqvGen.rel _ _ (link_of_at S hm hm0 (a := Sum.inr y) ha h2))
        (EqvGen.rel _ _ (link_of_at S hm0 hm' (a := Sum.inl x') h1 hb))
  | refl => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with he | ⟨h1, h2, f⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨h2, h1, fun m hm m' hm' ha hb => EqvGen.symm _ _ (f m' hm' m hm hb ha)⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, ⟨mb, hmb, hb⟩, f1⟩
    · exact ih2
    rcases ih2 with rfl | ⟨-, h3, f2⟩
    · exact Or.inr ⟨h1, ⟨mb, hmb, hb⟩, f1⟩
    exact Or.inr ⟨h1, h3, fun m hm m' hm' ha hc =>
      EqvGen.trans _ _ _ (f1 m hm mb hmb ha hb) (f2 mb hmb m' hm' hb hc)⟩

/-- **Bridge.** The B3-A06 zigzag condition is exactly "`ι` retains components" for the incidence
relation of the case family. -/
theorem zigzag_iff_retainsComp (S : PreSurgery Γ X Y I) :
    Zigzag S ↔ RetainsComp (incidence S) S.ι := by
  constructor
  · rintro hz x x' y y' ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ hI
    exact comp_of_eqvGen_link S (hz m hm m' hm' hI)
  · intro h m hm m' hm' hι
    have hc := h _ _ _ _ ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ hι
    rcases eqvGen_link_of_comp S hc with he | ⟨-, -, f⟩
    · exact EqvGen.rel _ _ ⟨hm, hm', Or.inl (Sum.inl.inj he)⟩
    · exact f m hm m' hm' (rfl : S.ins m = S.ins m) (rfl : S.ins m' = S.ins m')

/-- For a case family: stable descent of every target under every restriction of the incidence
relation iff the B3-A06 zigzag condition holds and no restriction splits a component. -/
theorem descent_all_targets_iff_zigzag_and_noSplit {B : Type*} [Nontrivial B]
    (S : PreSurgery Γ X Y I) :
    (∀ q : X → B, DescentStable (incidence S) S.ι q) ↔ Zigzag S ∧ NoSplit (incidence S) := by
  rw [descent_all_targets_iff_retains_and_noSplit (incidence_compatible S),
    zigzag_iff_retainsComp]

end Bridge

end CascadeResearch.B041.StableDescent
