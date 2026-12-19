import Research.A003.DirectionalRefinement

/-!
# critic-4 (A003): witnesses for the review of the directional-refinement claims F1–F6

`Research/A003/DirectionalRefinement.lean` in this workspace is a verbatim copy of the
definitions `OldBearer`, `gF`, `Refines`, `MemberCorrespondence`, `NoNewOrthogonality`,
`KeepsChildren`, `KeepsPartitioned`, `KeepsLabels` and a few lemmas from the investigator's
workspace `a003-directional-refinement` (same build).
-/

namespace Cascade.A003.Critic4
open FinHigraph Cascade.A003

/-! ## 1. (E2) already implies the forward half of `Refines.contain` -/

theorem keepsChildren_contain_forth {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) {X Y : Fin O.n} (h : O.H.SubStar X Y) :
    O'.H.SubStar (gF g hr X) (gF g hr Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    have hz : z ∈ O.H.sub y := hyz
    have hne : O.H.sub y ≠ [] := List.ne_nil_of_mem hz
    have : gF g hr z ∈ O'.H.sub (gF g hr y) := by rw [h2 y hne]; exact List.mem_map_of_mem hz
    exact Relation.ReflTransGen.tail ih this

/-! ## 2. (E2) as list equality is stronger than needed: child *sets* suffice for membership -/

def KeepsChildrenSet (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → ∀ y, y ∈ O'.H.sub (gF g hr X) ↔ ∃ Y ∈ O.H.sub X, y = gF g hr Y

theorem keepsChildrenSet_of {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) : KeepsChildrenSet O O' g hr := by
  intro X hX y
  rw [h2 X hX, List.mem_map]
  exact ⟨fun ⟨Y, hY, e⟩ => ⟨Y, hY, e.symm⟩, fun ⟨Y, hY, e⟩ => ⟨Y, hY, e.symm⟩⟩

section member
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n} {bs : Nat → Prop}

theorem member_forth' (hcc : ConstituencyCorrespondence O O' g bs) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildrenSet O O' g hr) (h3 : KeepsPartitioned O O' g hr) (X : Fin O.n) {b : Nat}
    (hb : bs b) (h : OrdMeans O.H O.μ X (.atom b)) : OrdMeans O'.H O'.μ (gF g hr X) (.atom b) := by
  suffices key : ∀ X (v : Value Nat), OrdMeans O.H O.μ X v → ∀ b, v = .atom b → bs b →
      OrdMeans O'.H O'.μ (gF g hr X) (.atom b) from key X _ h b rfl hb
  intro X v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | @atom x d hs hd =>
    intro b e hb
    cases e
    have hc : ConstituentOf O.H O.μ x d := ⟨x, Relation.ReflTransGen.refl, hs, hd⟩
    exact (means_atom_iff_constituent_of_unpartitioned O'.H O'.μ (h1 x hs)).mpr
      ((cc_fin hcc x hb).mpr hc)
  | @union x y v hne hpf hy _ ih =>
    intro b e hb
    have hy' : gF g hr y ∈ O'.H.sub (gF g hr x) := (h2 x hne _).mpr ⟨y, hy, rfl⟩
    exact OrdMeans.union (List.ne_nil_of_mem hy') (by rw [h3 x hne]; exact hpf) hy' (ih b e hb)
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

theorem member_back' (hcc : ConstituencyCorrespondence O O' g bs)
    (h2 : KeepsChildrenSet O O' g hr) (h3 : KeepsPartitioned O O' g hr) (X : Fin O.n) {b : Nat}
    (hb : bs b) (h : OrdMeans O'.H O'.μ (gF g hr X) (.atom b)) : OrdMeans O.H O.μ X (.atom b) := by
  suffices key : ∀ Y (v : Value Nat), OrdMeans O'.H O'.μ Y v → ∀ b, v = .atom b → bs b →
      ∀ X : Fin O.n, Y = gF g hr X → OrdMeans O.H O.μ X (.atom b) from key _ _ h b rfl hb X rfl
  intro Y v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | @atom y d hs hd =>
    intro b e hb X hY
    cases e
    subst hY
    by_cases hX : O.H.sub X = []
    · exact member_back_atomic hcc hX hb (OrdMeans.atom hs hd)
    · obtain ⟨Z, hZ⟩ := List.exists_mem_of_ne_nil _ hX
      have := (h2 X hX _).mpr ⟨Z, hZ, rfl⟩
      rw [hs] at this; cases this
  | @union y z v hne hpf hz hv' ih =>
    intro b e hb X hY
    subst hY e
    by_cases hX : O.H.sub X = []
    · exact member_back_atomic hcc hX hb (OrdMeans.union hne hpf hz hv')
    · obtain ⟨Z, hZ, rfl⟩ := (h2 X hX _).mp hz
      exact OrdMeans.union hX (by rw [← h3 X hX]; exact hpf) hZ (ih b rfl hb Z rfl)
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

/-- Membership preservation with (E2) weakened to equality of child sets. -/
theorem memberCorrespondence_of_set (hcc : ConstituencyCorrespondence O O' g bs)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildrenSet O O' g hr) (h3 : KeepsPartitioned O O' g hr) :
    MemberCorrespondence O O' g bs := by
  intro X b hb
  by_cases hX : X < O.n
  · exact ⟨fun ⟨_, h⟩ => ⟨hX, member_back' hcc h2 h3 ⟨X, hX⟩ hb h⟩,
      fun ⟨_, h⟩ => ⟨hr X hX, member_forth' hcc h1 h2 h3 ⟨X, hX⟩ hb h⟩⟩
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

end member

/-! ## 3. `Refines` is not directional for orthogonality or edges -/

/-- A partitioned place `0` with atomic components `1` and `2` (the investigator's `OC`). -/
def OC : Org := ⟨3, FinHigraph.mk' 3 [[1, 2], [], []] [[0, 0, 1]] [],
  fun x => match x.val with | 1 => [0] | 2 => [1] | _ => []⟩

/-- Its π-collapse (the investigator's `OD`). -/
def OD : Org := ⟨OC.n, OC.H.collapse, OC.μ⟩

/-- **Refines holds in both directions between `OC` and its π-collapse `OD`, along the identity**:
removing the orthogonal decomposition and adding it are both "refinements". -/
theorem refines_both_ways : Refines OC OD id ∧ Refines OD OC id ∧
    OC.H.partitioned ⟨0, by decide⟩ = true ∧ OD.H.partitioned ⟨0, by decide⟩ = false := by
  refine ⟨(sameParts_premises OC OC.H.collapse rfl).1, ?_, by decide, by decide⟩
  exact (sameParts_premises OD OC.H rfl).1

/-- Two atomic places with an edge (the investigator's `OG`), and without it (`OF`). -/
def OF : Org := ⟨2, FinHigraph.mk' 2 [[], []] [] [], fun x => match x.val with | 0 => [0] | 1 => [1] | _ => []⟩
def OG : Org := ⟨OF.n, { OF.H with edge := [(⟨0, by decide⟩, ⟨1, by decide⟩)] }, OF.μ⟩

/-- **Deleting an edge is a `Refines`** (along the identity). -/
theorem refines_edge_removed : Refines OG OF id :=
  (sameParts_premises OG OF.H rfl).1

/-! ## 4. The (E2) example changes membership with no orthogonality change: (E1), (E3), (E4), (E5) all hold -/

/-- The investigator's `OA`, `OB` (verbatim). -/
def OA : Org := ⟨4, FinHigraph.mk' 4 [[1], [2, 3], [], []] [[], [0, 0, 0, 1]] [],
  fun x => match x.val with | 2 => [0] | 3 => [1] | _ => []⟩
def OB : Org := ⟨5, FinHigraph.mk' 5 [[1, 4], [2, 3], [4], [], []] [[], [0, 0, 0, 1]] [],
  fun x => match x.val with | 3 => [1] | 4 => [0] | _ => []⟩

theorem rangeAB : ∀ X, X < OA.n → keepBlobs 4 5 X < OB.n := by
  intro X hX
  have : X < 4 := hX
  show keepBlobs 4 5 X < 5
  simp [keepBlobs, this]; omega

theorem E2_example_other_premises :
    KeepsLabels OA OB (keepBlobs 4 5) rangeAB ∧ KeepsPartitioned OA OB (keepBlobs 4 5) rangeAB ∧
    (∀ u v : Fin OB.n, (u, v) ∉ OB.H.edge) ∧ (∀ u v : Fin OA.n, (u, v) ∉ OA.H.edge) ∧
    (⟨4, by decide⟩ : Fin OB.n) ∈ OB.H.sub ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro X hX Y hY
    revert hX hY
    fin_cases X <;> fin_cases Y <;> decide
  · intro X hX; revert hX; fin_cases X <;> decide
  · intro u v h; cases h
  · intro u v h; cases h

end Cascade.A003.Critic4
