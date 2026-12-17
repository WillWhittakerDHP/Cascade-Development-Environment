import Cascade.Reorganization

/-!
# A003 — a directional refinement of organizations (research, not release)

Q1 of `2026-12-08-directional-refinement-of-organizations-and-component`.
-/

namespace Cascade.A003
open FinHigraph

/-! ## Generic lemmas on meanings -/

/-- Membership of a domain element in a blob's meaning implies constituency (any presentation). -/
theorem constituent_of_means_atom {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) {x : Fin n}
    {b : Nat} (h : OrdMeans H μ x (.atom b)) : ConstituentOf H μ x b := by
  suffices key : ∀ x' (v : Value Nat), OrdMeans H μ x' v → ∀ b', v = .atom b' →
      ∃ a, H.SubStar x' a ∧ H.sub a = [] ∧ b' ∈ μ a by
    exact key x _ h b rfl
  intro x' v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom h1 h2 => intro b' e; cases e; exact ⟨_, Relation.ReflTransGen.refl, h1, h2⟩
  | union _ _ hy _ ih =>
    intro b' e
    obtain ⟨a, ha, h1, h2⟩ := ih b' e
    exact ⟨a, Relation.ReflTransGen.head hy ha, h1, h2⟩
  | prod _ _ _ => intro b' e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

/-- A constituent of an atomic blob is placed at it. -/
theorem mem_of_constituent_atomic {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) {x : Fin n}
    {b : Nat} (hx : H.sub x = []) (h : ConstituentOf H μ x b) : b ∈ μ x := by
  obtain ⟨a, ha, _, hb⟩ := h
  rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, _⟩
  · exact hb
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

/-! ## The directional notion -/

/-- The bearers placed somewhere in `O` (the old bearers). -/
def OldBearer (O : Org) (b : Nat) : Prop := ∃ X : Fin O.n, ConstituentOf O.H O.μ X b

/-- `g` on old blobs, as a map of blob symbols. -/
def gF {O O' : Org} (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) (X : Fin O.n) : Fin O'.n :=
  ⟨g X, hr X X.2⟩

/-- **Directional refinement** `Refines O O' g`: new detail added beneath old places, never
removed.  `g` embeds the old blobs injectively, sends out-of-range indices out of range,
preserves and reflects (reflexive) containment among old blobs, keeps every old bearer a
constituent of exactly the images of the old blobs it was a constituent of, and every blob of
`O'` that is not an image lies strictly beneath the image of an old *atomic* blob. -/
structure Refines (O O' : Org) (g : Nat → Nat) : Prop where
  range : ∀ X, X < O.n → g X < O'.n
  out : ∀ X, O.n ≤ X → O'.n ≤ g X
  inj : ∀ X Y, X < O.n → Y < O.n → g X = g Y → X = Y
  contain : ∀ X Y : Fin O.n, O.H.SubStar X Y ↔ O'.H.SubStar (gF g range X) (gF g range Y)
  const : ConstituencyCorrespondence O O' g (OldBearer O)
  newBeneath : ∀ Y : Fin O'.n, (∀ X : Fin O.n, g X ≠ Y.val) →
    ∃ X : Fin O.n, O.H.sub X = [] ∧ O'.H.SubPlus (gF g range X) Y

/-- **Membership correspondence** on `bs`, the analogue of `ConstituencyCorrespondence` for
`member` atoms (`OrdMeans … (.atom b)`). -/
def MemberCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X b, bs b →
    ((∃ h : g X < O'.n, OrdMeans O'.H O'.μ ⟨g X, h⟩ (.atom b)) ↔
      (∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)))

/-! ## The furnace's orthogonal decomposition is a refinement -/

theorem oldBearer_O1 (b : Nat) : OldBearer O1 b ↔ b = 0 := by
  constructor
  · rintro ⟨X, hX⟩
    have h := (O1.mem_constSet (O1.acyclic_of_wellFormed furnace_checks.1) X b).mpr hX
    fin_cases X <;> simpa [O1, Org.constSet, FinHigraph.desc, FinHigraph.descF, FinHigraph.mk'] using h
  · rintro rfl
    exact ⟨⟨1, by decide⟩, (O1.mem_constSet (O1.acyclic_of_wellFormed furnace_checks.1) _ 0).mp (by decide)⟩

theorem furnace_constituency_pi :
    ConstituencyCorrespondence O1 O2π (keepBlobs 2 6) (OldBearer O1) := by
  intro X b hb
  rw [oldBearer_O1] at hb
  subst hb
  rw [constituent_iff_constSet O2π furnace_checks.2.2.1, constituent_iff_constSet O1 furnace_checks.1]
  rcases Nat.lt_or_ge X 2 with hX | hX
  · interval_cases X <;> decide
  · have hg : keepBlobs 2 6 X = X + 6 := by simp [keepBlobs]; omega
    rw [hg]
    exact ⟨fun ⟨h, _⟩ => absurd h (by simp [O2π]), fun ⟨h, _⟩ => absurd h (by simp [O1]; omega)⟩

theorem keepBlobs_range : ∀ X, X < O1.n → keepBlobs 2 6 X < O2π.n := by
  intro X hX
  have : X < 2 := hX
  simp [keepBlobs, this, O2π]; omega

/-- **The orthogonal decomposition of the furnace's place is a directional refinement.** -/
theorem furnace_refines : Refines O1 O2π (keepBlobs 2 6) := by
  have hc1 := O1.acyclic_of_wellFormed furnace_checks.1
  have hc2 := O2π.acyclic_of_wellFormed furnace_checks.2.2.1
  refine ⟨keepBlobs_range, ?_, ?_, ?_, furnace_constituency_pi, ?_⟩
  · intro X hX
    have : 2 ≤ X := hX
    show 6 ≤ keepBlobs 2 6 X
    simp only [keepBlobs, show ¬ X < 2 by omega, ite_false]; omega
  · intro X Y hX hY h
    have hX' : X < 2 := hX
    have hY' : Y < 2 := hY
    simpa [keepBlobs, hX', hY'] using h
  · intro X Y
    rw [O1.H.subStar_iff_mem_desc hc1, O2π.H.subStar_iff_mem_desc hc2]
    fin_cases X <;> fin_cases Y <;> decide
  · intro Y hY
    refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    fin_cases Y
    · exact absurd rfl (hY ⟨0, by decide⟩)
    · exact absurd rfl (hY ⟨1, by decide⟩)
    all_goals exact Relation.TransGen.single (by unfold FinHigraph.SubRel gF; decide)

/-- **Directional refinement alone does not preserve membership**: the furnace's orthogonal
decomposition refines `O1`, the furnace is an old bearer, and it is a member of its place before
and not after (`furnace_member_changes`).  So no theorem `Refines → MemberCorrespondence`. -/
theorem refines_not_member :
    Refines O1 O2π (keepBlobs 2 6) ∧ OldBearer O1 0 ∧
      OrdMeans O1.H O1.μ ⟨1, by decide⟩ (.atom 0) ∧
      ¬ OrdMeans O2π.H O2π.μ ⟨keepBlobs 2 6 1, by decide⟩ (.atom 0) ∧
      ¬ (∀ O O' g, Refines O O' g → MemberCorrespondence O O' g (OldBearer O)) := by
  have hc1 := O1.acyclic_of_wellFormed furnace_checks.1
  have hc2 := O2π.acyclic_of_wellFormed furnace_checks.2.2.1
  have m1 : OrdMeans O1.H O1.μ ⟨1, by decide⟩ (.atom 0) :=
    (O1.memAtom_iff hc1 _ 0).mp furnace_member_changes.1
  have m2 : ¬ OrdMeans O2π.H O2π.μ ⟨keepBlobs 2 6 1, by decide⟩ (.atom 0) := by
    intro h
    have := (O2π.memAtom_iff hc2 ⟨1, by decide⟩ 0).mpr h
    rw [furnace_member_changes.2.2.1] at this; cases this
  refine ⟨furnace_refines, (oldBearer_O1 0).mpr rfl, m1, m2, fun hall => ?_⟩
  have := (hall _ _ _ furnace_refines 1 0 ((oldBearer_O1 0).mpr rfl)).mpr ⟨by decide, m1⟩
  obtain ⟨_, h⟩ := this
  exact m2 h

/-! ## Extra premises, and membership preservation -/

section premises
variable (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n)

/-- (E1) **No new orthogonality beneath an old atomic place**: every blob of `O'` at or below the
image of an old atomic blob is unpartitioned. -/
def NoNewOrthogonality : Prop :=
  ∀ X : Fin O.n, O.H.sub X = [] → ∀ y, O'.H.SubStar (gF g hr X) y → O'.H.partitioned y = false

/-- (E2) **Old compound places keep their immediate parts**: no new child of an old compound blob. -/
def KeepsChildren : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.sub (gF g hr X) = (O.H.sub X).map (gF g hr)

/-- (E3) **Old compound places keep their orthogonality status** (partitioned or not). -/
def KeepsPartitioned : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.partitioned (gF g hr X) = O.H.partitioned X

/-- (E4) **Old compound places keep their component labels.** -/
def KeepsLabels : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → ∀ Y ∈ O.H.sub X, O'.H.comp (gF g hr X) (gF g hr Y) = O.H.comp X Y

end premises

theorem labels_eq_of_keeps {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) (h4 : KeepsLabels O O' g hr) (X : Fin O.n) (hX : O.H.sub X ≠ []) :
    O'.H.labels (gF g hr X) = O.H.labels X := by
  unfold FinHigraph.labels
  rw [h2 X hX, List.map_map]
  congr 1
  exact List.map_congr_left fun Y hY => h4 X hX Y hY

/-- (E2) and (E4) give (E3). -/
theorem keepsPartitioned_of_keeps {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) (h4 : KeepsLabels O O' g hr) : KeepsPartitioned O O' g hr := by
  intro X hX
  unfold FinHigraph.partitioned
  rw [labels_eq_of_keeps h2 h4 X hX]

section member
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n} {bs : Nat → Prop}

theorem cc_fin (hcc : ConstituencyCorrespondence O O' g bs) (X : Fin O.n) {b : Nat} (hb : bs b) :
    ConstituentOf O'.H O'.μ (gF g hr X) b ↔ ConstituentOf O.H O.μ X b := by
  have := hcc X.val b hb
  exact ⟨fun h => by obtain ⟨_, h'⟩ := this.mp ⟨hr X X.2, h⟩; exact h',
    fun h => by obtain ⟨_, h'⟩ := this.mpr ⟨X.2, h⟩; exact h'⟩

/-- At an old atomic blob, membership in `O'` gives membership in `O` (constituency suffices). -/
theorem member_back_atomic (hcc : ConstituencyCorrespondence O O' g bs) {X : Fin O.n}
    (hX : O.H.sub X = []) {b : Nat} (hb : bs b) (h : OrdMeans O'.H O'.μ (gF g hr X) (.atom b)) :
    OrdMeans O.H O.μ X (.atom b) :=
  OrdMeans.atom hX (mem_of_constituent_atomic O.H O.μ hX
    ((cc_fin hcc X hb).mp (constituent_of_means_atom O'.H O'.μ h)))

theorem member_forth (hcc : ConstituencyCorrespondence O O' g bs) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildren O O' g hr) (h3 : KeepsPartitioned O O' g hr) (X : Fin O.n) {b : Nat}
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
    have ih' := ih b e hb
    have hy' : gF g hr y ∈ O'.H.sub (gF g hr x) := by
      rw [h2 x hne]; exact List.mem_map_of_mem hy
    exact OrdMeans.union (List.ne_nil_of_mem hy') (by rw [h3 x hne]; exact hpf) hy' ih'
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

theorem member_back (hcc : ConstituencyCorrespondence O O' g bs)
    (h2 : KeepsChildren O O' g hr) (h3 : KeepsPartitioned O O' g hr) (X : Fin O.n) {b : Nat}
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
    · rw [h2 X hX] at hs
      exact absurd (List.map_eq_nil_iff.mp hs) hX
  | @union y z v hne hpf hz hv' ih =>
    intro b e hb X hY
    subst hY e
    by_cases hX : O.H.sub X = []
    · exact member_back_atomic hcc hX hb (OrdMeans.union hne hpf hz hv')
    · have hz' := hz
      rw [h2 X hX] at hz'
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hz'
      exact OrdMeans.union hX (by rw [← h3 X hX]; exact hpf) hZ (ih b rfl hb Z rfl)
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

/-- **Membership is preserved** along a constituency correspondence on `bs` whose map sends
out-of-range blobs out of range, when (E1) no orthogonality is introduced at or below the image of
an old atomic place, (E2) old compound places keep their immediate parts, and (E3) old compound
places keep their orthogonality status. -/
theorem memberCorrespondence_of (hcc : ConstituencyCorrespondence O O' g bs)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildren O O' g hr) (h3 : KeepsPartitioned O O' g hr) :
    MemberCorrespondence O O' g bs := by
  intro X b hb
  by_cases hX : X < O.n
  · exact ⟨fun ⟨_, h⟩ => ⟨hX, member_back hcc h2 h3 ⟨X, hX⟩ hb h⟩,
      fun ⟨_, h⟩ => ⟨hr X hX, member_forth hcc h1 h2 h3 ⟨X, hX⟩ hb h⟩⟩
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

end member

/-- **Refinement plus (E1)–(E3) preserves membership of old bearers.** -/
theorem Refines.memberCorrespondence {O O' : Org} {g : Nat → Nat} (hR : Refines O O' g)
    (h1 : NoNewOrthogonality O O' g hR.range) (h2 : KeepsChildren O O' g hR.range)
    (h3 : KeepsPartitioned O O' g hR.range) : MemberCorrespondence O O' g (OldBearer O) :=
  memberCorrespondence_of hR.const hR.out h1 h2 h3

/-! ## Components and reachability -/

/-- Correspondence for `inComponent` atoms on `bs` (the `fsem` clause, blob renamed, label kept). -/
def InComponentCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X c b, bs b →
    ((∃ h : g X < O'.n, O'.H.partitioned ⟨g X, h⟩ = true ∧
        ∃ y ∈ O'.H.component ⟨g X, h⟩ c, ConstituentOf O'.H O'.μ y b) ↔
      (∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
        ∃ y ∈ O.H.component ⟨X, h⟩ c, ConstituentOf O.H O.μ y b))

/-- Correspondence for `reaches` atoms on `bs` (the `fsem` clause, target blob renamed). -/
def ReachCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ Y ℓ b, bs b →
    ((∃ hY : g Y < O'.n, ∃ y a : Fin O'.n, O'.H.sub y = [] ∧ b ∈ O'.μ y ∧
        O'.H.SubStar a y ∧ ∃ k ≤ ℓ, O'.H.Walk k a ⟨g Y, hY⟩) ↔
      (∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
        O.H.SubStar a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩))

/-- (E5) **No new edges**: the edges of `O'` are exactly the images of the edges of `O`. -/
def NoNewEdges (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) : Prop :=
  ∀ u v : Fin O'.n, (u, v) ∈ O'.H.edge ↔
    ∃ x y : Fin O.n, (x, y) ∈ O.H.edge ∧ u = gF g hr x ∧ v = gF g hr y

section compreach
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n} {bs : Nat → Prop}

theorem component_map (h2 : KeepsChildren O O' g hr) (h4 : KeepsLabels O O' g hr) (X : Fin O.n)
    (hX : O.H.sub X ≠ []) (c : Nat) :
    O'.H.component (gF g hr X) c = (O.H.component X c).map (gF g hr) := by
  unfold FinHigraph.component
  rw [h2 X hX, List.filter_map]
  congr 1
  apply List.filter_congr
  intro Y hY
  simp [h4 X hX Y hY]

/-- **Components are preserved** under (E1), (E2) and (E4), with constituency on `bs`. -/
theorem inComponentCorrespondence_of (hcc : ConstituencyCorrespondence O O' g bs)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildren O O' g hr) (h4 : KeepsLabels O O' g hr) :
    InComponentCorrespondence O O' g bs := by
  intro X c b hb
  by_cases hX : X < O.n
  · let XF : Fin O.n := ⟨X, hX⟩
    by_cases hs : O.H.sub XF = []
    · have hp' : O'.H.partitioned (gF g hr XF) = false := h1 XF hs _ Relation.ReflTransGen.refl
      have hp : O.H.partitioned XF = false := O.H.partitioned_false_of_sub_nil hs
      constructor
      · rintro ⟨_, hpt, _⟩
        exact absurd (hp'.symm.trans hpt) (by decide)
      · rintro ⟨_, hpt, _⟩
        exact absurd (hp.symm.trans hpt) (by decide)
    · have hpe : O'.H.partitioned (gF g hr XF) = O.H.partitioned XF :=
        keepsPartitioned_of_keeps h2 h4 XF hs
      have hce := component_map h2 h4 XF hs c
      constructor
      · rintro ⟨_, hpt, y, hy, hcy⟩
        change y ∈ O'.H.component (gF g hr XF) c at hy
        rw [hce] at hy
        obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hy
        exact ⟨hX, hpe ▸ hpt, Z, hZ, (cc_fin hcc Z hb).mp hcy⟩
      · rintro ⟨_, hpt, Z, hZ, hcZ⟩
        refine ⟨hr X hX, hpe.symm ▸ hpt, gF g hr Z, ?_, (cc_fin hcc Z hb).mpr hcZ⟩
        change gF g hr Z ∈ O'.H.component (gF g hr XF) c
        rw [hce]; exact List.mem_map_of_mem hZ
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

theorem walk_forth (hE : NoNewEdges O O' g hr) {k : Nat} {x y : Fin O.n} (h : O.H.Walk k x y) :
    O'.H.Walk k (gF g hr x) (gF g hr y) := by
  induction h with
  | nil x => exact FinHigraph.Walk.nil _
  | snoc _ he ih => exact FinHigraph.Walk.snoc ih ((hE _ _).mpr ⟨_, _, he, rfl, rfl⟩)

theorem walk_back (hE : NoNewEdges O O' g hr) (hinj : ∀ X Y : Fin O.n, gF g hr X = gF g hr Y → X = Y)
    {k : Nat} {a z : Fin O'.n} (h : O'.H.Walk k a z) :
    ∀ Y : Fin O.n, z = gF g hr Y → ∃ A : Fin O.n, a = gF g hr A ∧ O.H.Walk k A Y := by
  induction h with
  | nil x => intro Y hY; exact ⟨Y, hY, FinHigraph.Walk.nil _⟩
  | snoc _ he ih =>
    intro Y hY
    obtain ⟨x0, y0, he0, hx0, hy0⟩ := (hE _ _).mp he
    have hyY : y0 = Y := hinj _ _ (hy0.symm.trans hY)
    subst hyY
    obtain ⟨A, hA, hwA⟩ := ih x0 hx0
    exact ⟨A, hA, FinHigraph.Walk.snoc hwA he0⟩

/-- **Reachability is preserved** when `g` is injective on old blobs, there are no new edges
(E5), and constituency corresponds on `bs`. -/
theorem reachCorrespondence_of (hcc : ConstituencyCorrespondence O O' g bs)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (hinj : ∀ X Y : Fin O.n, gF g hr X = gF g hr Y → X = Y) (hE : NoNewEdges O O' g hr) :
    ReachCorrespondence O O' g bs := by
  intro Y ℓ b hb
  by_cases hY : Y < O.n
  · let YF : Fin O.n := ⟨Y, hY⟩
    constructor
    · rintro ⟨_, y, a, hs, hb', hss, k, hk, hw⟩
      obtain ⟨A, rfl, hwA⟩ := walk_back hE hinj hw YF rfl
      obtain ⟨y0, hss0, hs0, hb0⟩ := (cc_fin hcc A hb).mp ⟨y, hss, hs, hb'⟩
      exact ⟨hY, y0, A, hs0, hb0, hss0, k, hk, hwA⟩
    · rintro ⟨_, y, A, hs, hb', hss, k, hk, hw⟩
      obtain ⟨y0, hss0, hs0, hb0⟩ := (cc_fin (hr := hr) hcc A hb).mpr ⟨y, hss, hs, hb'⟩
      exact ⟨hr Y hY, y0, gF g hr A, hs0, hb0, hss0, k, hk, walk_forth hE (y := YF) hw⟩
  · have := hout Y (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hY⟩

end compreach

/-! ## Formulas: one preservation theorem, parametrized by the atoms allowed -/

/-- The formulas whose organizational atoms are `constituent` atoms, plus `member` atoms if `m`,
`inComponent` atoms if `ic`, `reaches` atoms if `r`. -/
def _root_.Cascade.Fml.orgOK (m ic r : Bool) : Fml → Bool
  | .member _ _ => m
  | .inComponent _ _ _ => ic
  | .reaches _ _ _ => r
  | .not p => p.orgOK m ic r
  | .and p q => p.orgOK m ic r && q.orgOK m ic r
  | .or p q => p.orgOK m ic r && q.orgOK m ic r
  | .allQ κ p => κ.orgOK m ic r && p.orgOK m ic r
  | .someQ κ p => κ.orgOK m ic r && p.orgOK m ic r
  | _ => true

/-- Rename the blobs of every organizational atom (component labels and lengths kept). -/
def _root_.Cascade.Fml.mapOrg (g : Nat → Nat) : Fml → Fml
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (p.mapOrg g)
  | .and p q => .and (p.mapOrg g) (q.mapOrg g)
  | .or p q => .or (p.mapOrg g) (q.mapOrg g)
  | .denotes t => .denotes t
  | .exists_ b => .exists_ b
  | .refIs t b => .refIs t b
  | .coref t u => .coref t u
  | .attrIs a t v => .attrIs a t v
  | .constituent X t => .constituent (g X) t
  | .member X t => .member (g X) t
  | .inComponent X c t => .inComponent (g X) c t
  | .reaches t Y ℓ => .reaches t (g Y) ℓ
  | .law i args => .law i args
  | .allQ κ p => .allQ (κ.mapOrg g) (p.mapOrg g)
  | .someQ κ p => .someQ (κ.mapOrg g) (p.mapOrg g)

/-- **Correspondences keep meaning**: if constituency corresponds on `bs`, and each further kind
of atom the formula may use corresponds on `bs`, the formula keeps its meaning with its blobs
renamed by `g`, in every situation whose descriptions refer into `bs` (laws organization-free). -/
theorem fsem_org (I I' : Input) (hn : I'.nDesc = I.nDesc) (g : Nat → Nat) (bs : Nat → Prop)
    (m ic r : Bool) (hcc : ConstituencyCorrespondence I.org I'.org g bs)
    (hm : m = true → MemberCorrespondence I.org I'.org g bs)
    (hic : ic = true → InComponentCorrespondence I.org I'.org g bs)
    (hrc : r = true → ReachCorrespondence I.org I'.org g bs)
    (W : World) (hW : ∀ d b, W.ref d = some b → bs b) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), LawsOrgFree L → φ.orgOK m ic r = true →
      (fsem I' W L env (φ.mapOrg g) ↔ fsem I W L env φ)
  | L, env, .tt, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .ff, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .not p, hL, h => by
    rw [Fml.mapOrg, fsem, fsem, fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L env p hL h]
  | L, env, .and p q, hL, h => by
    simp only [Fml.orgOK, Bool.and_eq_true] at h
    rw [Fml.mapOrg, fsem, fsem, fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L env p hL h.1,
      fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L env q hL h.2]
  | L, env, .or p q, hL, h => by
    simp only [Fml.orgOK, Bool.and_eq_true] at h
    rw [Fml.mapOrg, fsem, fsem, fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L env p hL h.1,
      fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L env q hL h.2]
  | L, env, .denotes t, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .exists_ b, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .refIs t b, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .coref t u, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .attrIs a t v, _, _ => by rw [Fml.mapOrg, fsem, fsem]
  | L, env, .constituent X t, _, _ => by
    rw [Fml.mapOrg, fsem, fsem]
    exact exists_congr fun b => and_congr_right fun hb => hcc X b (hW _ b hb)
  | L, env, .member X t, _, h => by
    simp only [Fml.orgOK] at h
    rw [Fml.mapOrg, fsem, fsem]
    exact exists_congr fun b => and_congr_right fun hb => hm h X b (hW _ b hb)
  | L, env, .inComponent X c t, _, h => by
    simp only [Fml.orgOK] at h
    rw [Fml.mapOrg, fsem, fsem]
    exact exists_congr fun b => and_congr_right fun hb => hic h X c b (hW _ b hb)
  | L, env, .reaches t Y l, _, h => by
    simp only [Fml.orgOK] at h
    rw [Fml.mapOrg, fsem, fsem]
    exact exists_congr fun b => and_congr_right fun hb => hrc h Y l b (hW _ b hb)
  | L, env, .law i args, hL, _ => by
    rw [Fml.mapOrg, fsem, fsem]
    split
    · rename_i lw hl
      have hmem := List.mem_of_getElem? hl
      exact fsem_orgFree I I' hn W (L.take i) _ lw.body (lawsOrgFree_take hL i) (hL lw hmem)
    · exact Iff.rfl
  | L, env, .allQ κ p, hL, h => by
    simp only [Fml.orgOK, Bool.and_eq_true] at h
    rw [Fml.mapOrg, fsem, fsem, hn]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L _ κ hL h.1)
      (fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L _ p hL h.2)
  | L, env, .someQ κ p, hL, h => by
    simp only [Fml.orgOK, Bool.and_eq_true] at h
    rw [Fml.mapOrg, fsem, fsem, hn]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L _ κ hL h.1)
      (fsem_org I I' hn g bs m ic r hcc hm hic hrc W hW L _ p hL h.2)
termination_by _ _ φ => sizeOf φ
decreasing_by
  all_goals simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec, Fml.not.sizeOf_spec,
    Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega

/-- **Membership specialization** (analogue of `fsem_constituency`): under a refinement with
(E1)–(E3), every formula whose organizational atoms are `constituent` and `member` atoms keeps its
meaning, blobs renamed, in every situation whose descriptions refer to old bearers. -/
theorem Refines.fsem_member (I I' : Input) (hn : I'.nDesc = I.nDesc) (g : Nat → Nat)
    (hR : Refines I.org I'.org g) (h1 : NoNewOrthogonality I.org I'.org g hR.range)
    (h2 : KeepsChildren I.org I'.org g hR.range) (h3 : KeepsPartitioned I.org I'.org g hR.range)
    (W : World) (hW : ∀ d b, W.ref d = some b → OldBearer I.org b) (L : List Law) (env : List Nat)
    (φ : Fml) (hL : LawsOrgFree L) (hφ : φ.orgOK true false false = true) :
    fsem I' W L env (φ.mapOrg g) ↔ fsem I W L env φ :=
  fsem_org I I' hn g _ true false false hR.const (fun _ => hR.memberCorrespondence h1 h2 h3)
    (fun h => by cases h) (fun h => by cases h) W hW L env φ hL hφ

/-- **Full specialization**: a refinement with (E1), (E2), (E4) and no new edges (E5) keeps the
meaning of every formula (all four organizational atoms, blobs renamed) about old bearers. -/
theorem Refines.fsem_all (I I' : Input) (hn : I'.nDesc = I.nDesc) (g : Nat → Nat)
    (hR : Refines I.org I'.org g) (h1 : NoNewOrthogonality I.org I'.org g hR.range)
    (h2 : KeepsChildren I.org I'.org g hR.range) (h4 : KeepsLabels I.org I'.org g hR.range)
    (h5 : NoNewEdges I.org I'.org g hR.range)
    (W : World) (hW : ∀ d b, W.ref d = some b → OldBearer I.org b) (L : List Law) (env : List Nat)
    (φ : Fml) (hL : LawsOrgFree L) (hφ : φ.orgOK true true true = true) :
    fsem I' W L env (φ.mapOrg g) ↔ fsem I W L env φ :=
  fsem_org I I' hn g _ true true true hR.const
    (fun _ => hR.memberCorrespondence h1 h2 (keepsPartitioned_of_keeps h2 h4))
    (fun _ => inComponentCorrespondence_of hR.const hR.out h1 h2 h4)
    (fun _ => reachCorrespondence_of hR.const hR.out
      (fun X Y h => Fin.ext (hR.inj X Y X.2 Y.2 (congrArg Fin.val h))) h5) W hW L env φ hL hφ

/-! ## Checking the premises on finite examples -/

section checks
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}

theorem oldBearer_mem (hc : O.H.acyclicCheck = true) (l : List Nat)
    (h : ∀ X : Fin O.n, ∀ b ∈ O.constSet X, b ∈ l) {b : Nat} (hb : OldBearer O b) : b ∈ l := by
  obtain ⟨X, hX⟩ := hb
  exact h X b ((O.mem_constSet hc X b).mpr hX)

theorem cc_of_check (hc : O.H.acyclicCheck = true) (hc' : O'.H.acyclicCheck = true)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (l : List Nat) {bs : Nat → Prop} (hbs : ∀ b, bs b → b ∈ l)
    (h : ∀ X : Fin O.n, ∀ b ∈ l, (b ∈ O'.constSet (gF g hr X) ↔ b ∈ O.constSet X)) :
    ConstituencyCorrespondence O O' g bs := by
  intro X b hb
  by_cases hX : X < O.n
  · have := h ⟨X, hX⟩ b (hbs b hb)
    rw [O'.mem_constSet hc', O.mem_constSet hc] at this
    exact ⟨fun ⟨_, h'⟩ => ⟨hX, this.mp h'⟩, fun ⟨_, h'⟩ => ⟨hr X hX, this.mpr h'⟩⟩
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

theorem contain_of_check (hc : O.H.acyclicCheck = true) (hc' : O'.H.acyclicCheck = true)
    (h : ∀ X Y : Fin O.n, (Y ∈ X :: O.H.desc X ↔ gF g hr Y ∈ gF g hr X :: O'.H.desc (gF g hr X))) :
    ∀ X Y : Fin O.n, O.H.SubStar X Y ↔ O'.H.SubStar (gF g hr X) (gF g hr Y) := by
  intro X Y
  rw [O.H.subStar_iff_mem_desc hc, O'.H.subStar_iff_mem_desc hc']
  exact h X Y

theorem noNewOrth_of_check (hc' : O'.H.acyclicCheck = true)
    (h : ∀ X : Fin O.n, O.H.sub X = [] → ∀ y ∈ gF g hr X :: O'.H.desc (gF g hr X),
      O'.H.partitioned y = false) : NoNewOrthogonality O O' g hr := by
  intro X hX y hy
  exact h X hX y ((O'.H.subStar_iff_mem_desc hc' _ _).mp hy)

end checks

/-- An atomic blob has only itself at or below it. -/
theorem subStar_atomic {n : Nat} {H : FinHigraph n} {x y : Fin n} (hx : H.sub x = [])
    (h : H.SubStar x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, _⟩
  · rfl
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

/-- **Changing only labels or edges** (same blobs, same parts, same placements) is a refinement
along the identity satisfying (E1) and (E2): those premises cannot see labels or edges. -/
theorem sameParts_premises (O : Org) (H' : FinHigraph O.n) (hs : H'.sub = O.H.sub) :
    Refines O ⟨O.n, H', O.μ⟩ id ∧
      NoNewOrthogonality O ⟨O.n, H', O.μ⟩ id (fun _ h => h) ∧
      KeepsChildren O ⟨O.n, H', O.μ⟩ id (fun _ h => h) := by
  have hrel : H'.SubRel = O.H.SubRel := by funext a c; simp [FinHigraph.SubRel, hs]
  have hR : Refines O ⟨O.n, H', O.μ⟩ id := by
    refine ⟨fun X h => h, fun X h => h, fun X Y _ _ h => h, ?_, ?_, ?_⟩
    · intro X Y
      show O.H.SubStar X Y ↔ H'.SubStar X Y
      simp only [FinHigraph.SubStar, hrel]
    · intro X b _
      exact exists_congr fun h => constituent_pi_blind O.H O.μ H' hs ⟨X, h⟩ b
    · intro Y hY
      exact absurd rfl (hY Y)
  refine ⟨hR, ?_, ?_⟩
  · intro X hX y hy
    have hX' : H'.sub X = [] := by rw [hs]; exact hX
    have := subStar_atomic hX' hy
    subst this
    exact H'.partitioned_false_of_sub_nil hX'
  · intro X _
    show H'.sub X = (O.H.sub X).map (fun Y => (⟨Y.val, _⟩ : Fin O.n))
    simp [hs]

/-! ## Each extra premise does work -/

/-- (E1) does work: the furnace's orthogonal decomposition refines `O1`, keeps the old compound
place's children, orthogonality status and labels, adds no edges, but violates (E1); membership
of the furnace in its place is lost (`refines_not_member`). -/
theorem furnace_only_E1_fails :
    KeepsChildren O1 O2π (keepBlobs 2 6) keepBlobs_range ∧
    KeepsPartitioned O1 O2π (keepBlobs 2 6) keepBlobs_range ∧
    KeepsLabels O1 O2π (keepBlobs 2 6) keepBlobs_range ∧
    NoNewEdges O1 O2π (keepBlobs 2 6) keepBlobs_range ∧
    ¬ NoNewOrthogonality O1 O2π (keepBlobs 2 6) keepBlobs_range ∧
    ¬ MemberCorrespondence O1 O2π (keepBlobs 2 6) (OldBearer O1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
  · intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
  · intro X hX Y hY; fin_cases X
    · fin_cases Y <;> decide
    · exact absurd (by decide) hX
  · intro u v
    constructor
    · intro h; cases h
    · rintro ⟨x, y, h, _⟩; cases h
  · intro h
    have := h ⟨1, by decide⟩ (by decide) ⟨keepBlobs 2 6 1, by decide⟩ Relation.ReflTransGen.refl
    revert this; decide
  · obtain ⟨_, hb, m1, m2, _⟩ := refines_not_member
    obtain ⟨_, h'⟩ := (h 1 0 hb).mpr ⟨by decide, m1⟩
    exact m2 h'

end Cascade.A003
