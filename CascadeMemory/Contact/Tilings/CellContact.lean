import CascadeMemory.Contact.Tilings.NontrivialWarrants

/-!
# Contact of cells and of convex tiles

Tiles are closed sets; they are in contact when they have a common point.

* If nonempty sets `cell g` cover the space and every `K e` contains each `cell g` that it meets, then `K e` and `K f`
  meet exactly when some `cell g` lies in both (`closedCells_meet_iff`).  The open cells `cell` and the closed cells `K`
  of a regular cell complex are of this kind, and `cell g ⊆ K e` is then the face order.
* Parthood and the shared-edge graph do not determine contact, even for convex tiles filling a square: exchanging the
  inner and the outer tiles of `tile` keeps both, while opposite inner tiles meet and opposite outer tiles do not
  (`edges_do_not_determine_contact`).
* Two closed convex sets with interior points and disjoint interiors share a facet at any common point which they
  surround alone or with one more convex set, the interiors being disjoint (`facet_of_three`).  So in a locally finite
  convex tiling with at most three tiles to a point, tiles that meet share a facet, in every dimension
  (`IsConvexTiling.sharesFacet`).  Local finiteness is needed (`exists_not_contactIsFacet`).
* In a locally finite convex tiling of the plane, tiles that meet share an edge exactly when at most three meet at a
  point (`IsConvexTiling.atMostThree_iff`).  From dimension three on the bound is strictly stronger
  (`atMostThree_warrantsNontrivially`): `n + 1` cones round a point of `ℝⁿ` share facets in pairs (`fan`).
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings.CellContact

open Set Filter Topology

theorem closedCells_meet_iff {X ι : Type*} {cell K : ι → Set X} (hne : ∀ g, (cell g).Nonempty)
    (hcov : ⋃ g, cell g = univ) (hface : ∀ g e, (cell g ∩ K e).Nonempty → cell g ⊆ K e) (e f : ι) :
    (K e ∩ K f).Nonempty ↔ ∃ g, cell g ⊆ K e ∧ cell g ⊆ K f := by
  refine ⟨fun ⟨x, he, hf⟩ => ?_, fun ⟨g, he, hf⟩ => (hne g).mono (subset_inter he hf)⟩
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
  exact ⟨g, hface g e ⟨x, hg, he⟩, hface g f ⟨x, hg, hf⟩⟩

/-! ### Eight convex tiles in a square -/

/-- The sign of a side. -/
def sgn (s : Bool) : ℝ := cond s 1 (-1)

/-- The square `[-2, 2]²` cut by the axes and by `|x| + |y| = 1`.  The first index says inside (`false`) or outside
(`true`), the others the quadrant. -/
def tile (i : Bool × Bool × Bool) : Set (ℝ × ℝ) :=
  {p | (|p.1| ≤ 2 ∧ |p.2| ≤ 2) ∧ 0 ≤ sgn i.2.1 * p.1 ∧ 0 ≤ sgn i.2.2 * p.2 ∧
    0 ≤ sgn i.1 * (sgn i.2.1 * p.1 + sgn i.2.2 * p.2 - 1)}

theorem tile_convex (i : Bool × Bool × Bool) : Convex ℝ (tile i) := by
  rintro p ⟨⟨h1, h2⟩, h3, h4, h5⟩ q ⟨⟨k1, k2⟩, k3, k4, k5⟩ s t hs ht hst
  rw [abs_le] at h1 h2 k1 k2
  obtain rfl : t = 1 - s := by linarith
  refine ⟨⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> nlinarith

theorem tile_cover : ⋃ i, tile i = {p | |p.1| ≤ 2 ∧ |p.2| ≤ 2} := by
  refine Subset.antisymm (iUnion_subset fun i p h => h.1) fun p hp => mem_iUnion.mpr ?_
  have key (x : ℝ) : ∃ s, 0 ≤ sgn s * x := by
    rcases le_total 0 x with h | h
    · exact ⟨true, by simpa [sgn] using h⟩
    · exact ⟨false, by simpa [sgn] using h⟩
  obtain ⟨s, hs⟩ := key p.1
  obtain ⟨t, ht⟩ := key p.2
  obtain ⟨r, hr⟩ := key (sgn s * p.1 + sgn t * p.2 - 1)
  exact ⟨(r, s, t), hp, hs, ht, hr⟩

theorem eq_zero {s s' : Bool} {x : ℝ} (h : s ≠ s') (h1 : 0 ≤ sgn s * x) (h2 : 0 ≤ sgn s' * x) :
    x = 0 := by
  cases s <;> cases s' <;> simp [sgn] at h h1 h2 <;> linarith

theorem tile_interior_disjoint {i j : Bool × Bool × Bool} (hij : i ≠ j) :
    Disjoint (interior (tile i)) (interior (tile j)) := by
  refine disjoint_left.mpr fun p hi hj => hij ?_
  have lim : Tendsto (fun ε : ℝ => p + ε • ((2, 1) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 p) :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ((2, 1) : ℝ × ℝ) ∈ tile i ∩ tile j :=
    lim (inter_mem (mem_interior_iff_mem_nhds.mp hi) (mem_interior_iff_mem_nhds.mp hj))
  obtain ⟨ε, ⟨⟨-, q1, q2, q3⟩, -, r1, r2, r3⟩, hε⟩ := (hp.and self_mem_nhdsWithin).exists
  obtain ⟨⟨-, h1, h2, h3⟩, -, k1, k2, k3⟩ := And.intro (interior_subset hi) (interior_subset hj)
  obtain ⟨r, s, t⟩ := i
  obtain ⟨r', s', t'⟩ := j
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at *
  obtain rfl : s = s' := by
    by_contra h
    linarith [eq_zero h h1 k1, eq_zero h q1 r1]
  obtain rfl : t = t' := by
    by_contra h
    linarith [eq_zero h h2 k2, eq_zero h q2 r2]
  obtain rfl : r = r' := by
    by_contra h
    have := eq_zero h h3 k3
    have := eq_zero h q3 r3
    cases s <;> cases t <;> simp only [sgn, cond] at * <;> linarith
  rfl

theorem tile_edge_iff (i j : Bool × Bool × Bool) : (tile i ∩ tile j).Nontrivial ↔
    i.2 = j.2 ∨ i.1 = j.1 ∧ (i.2.1 = j.2.1 ∨ i.2.2 = j.2.2) := by
  constructor
  · have inj {s : Bool} {x y : ℝ} (h1 : sgn s * x - 1 = 0) (h2 : sgn s * y - 1 = 0) : x = y := by
      cases s <;> simp only [sgn, cond] at h1 h2 <;> linarith
    obtain ⟨r, s, t⟩ := i
    obtain ⟨r', s', t'⟩ := j
    rintro ⟨⟨x, y⟩, ⟨⟨-, p1, p2, p3⟩, -, q1, q2, q3⟩, ⟨x', y'⟩, ⟨⟨-, r1, r2, r3⟩, -, s1, s2, s3⟩, hpq⟩
    dsimp only at *
    by_cases hs : s = s' <;> by_cases ht : t = t'
    · exact .inl (by rw [hs, ht])
    · refine or_iff_not_imp_right.mpr fun hr => absurd ?_ hpq
      obtain rfl := eq_zero ht p2 q2
      obtain rfl := eq_zero ht r2 s2
      subst hs
      simp only [mul_zero, add_zero] at p3 q3 r3 s3
      have hr : r ≠ r' := fun h => hr ⟨h, .inl rfl⟩
      rw [inj (eq_zero hr p3 q3) (eq_zero hr r3 s3)]
    · refine or_iff_not_imp_right.mpr fun hr => absurd ?_ hpq
      obtain rfl := eq_zero hs p1 q1
      obtain rfl := eq_zero hs r1 s1
      subst ht
      simp only [mul_zero, zero_add] at p3 q3 r3 s3
      have hr : r ≠ r' := fun h => hr ⟨h, .inr rfl⟩
      rw [inj (eq_zero hr p3 q3) (eq_zero hr r3 s3)]
    · exact absurd (by
        rw [eq_zero hs p1 q1, eq_zero hs r1 s1, eq_zero ht p2 q2, eq_zero ht r2 s2]) hpq
  · obtain ⟨r, s, t⟩ := i
    obtain ⟨r', s', t'⟩ := j
    have ne : sgn s ≠ 0 ∧ sgn t ≠ 0 := by cases s <;> cases t <;> norm_num [sgn]
    have hx (r t) (k : ℝ) (h0 : 0 ≤ k) (h2 : k ≤ 2) (h : 0 ≤ sgn r * (k - 1)) :
        (k * sgn s, (0 : ℝ)) ∈ tile (r, s, t) := by
      cases s <;> simpa [tile, sgn, abs_of_nonneg h0, h0, h2] using h
    have hy (r s) (k : ℝ) (h0 : 0 ≤ k) (h2 : k ≤ 2) (h : 0 ≤ sgn r * (k - 1)) :
        ((0 : ℝ), k * sgn t) ∈ tile (r, s, t) := by
      cases t <;> simpa [tile, sgn, abs_of_nonneg h0, h0, h2] using h
    have hr : 0 ≤ sgn r * (cond r 2 0 - 1) := by cases r <;> norm_num [sgn]
    have h0 : (0 : ℝ) ≤ cond r 2 0 ∧ cond r (2 : ℝ) 0 ≤ 2 ∧ (1 : ℝ) ≠ cond r 2 0 := by cases r <;> norm_num
    rintro (h | ⟨rfl, rfl | rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨_, ⟨hx r t 1 (by simp) (by simp) (by simp), hx r' t 1 (by simp) (by simp) (by simp)⟩, _,
        ⟨hy r s 1 (by simp) (by simp) (by simp), hy r' s 1 (by simp) (by simp) (by simp)⟩, by simp [ne]⟩
    · exact ⟨_, ⟨hx r t 1 (by simp) (by simp) (by simp), hx r t' 1 (by simp) (by simp) (by simp)⟩, _,
        ⟨hx r t _ h0.1 h0.2.1 hr, hx r t' _ h0.1 h0.2.1 hr⟩,
          fun h => h0.2.2 (mul_right_cancel₀ ne.1 (congrArg Prod.fst h))⟩
    · exact ⟨_, ⟨hy r s 1 (by simp) (by simp) (by simp), hy r s' 1 (by simp) (by simp) (by simp)⟩, _,
        ⟨hy r s _ h0.1 h0.2.1 hr, hy r s' _ h0.1 h0.2.1 hr⟩,
          fun h => h0.2.2 (mul_right_cancel₀ ne.2 (congrArg Prod.snd h))⟩

theorem edges_do_not_determine_contact :
    (∀ S T : Set (Bool × Bool × Bool), (⋃ i ∈ S, tile i) ⊆ (⋃ i ∈ T, tile i) ↔ S ⊆ T) ∧
    (∀ r r' x y, (tile (r, x) ∩ tile (r', y)).Nontrivial ↔
      (tile (!r, x) ∩ tile (!r', y)).Nontrivial) ∧
    ∀ s t, (tile (false, s, t) ∩ tile (false, !s, !t)).Nonempty ∧
      ¬ (tile (true, s, t) ∩ tile (true, !s, !t)).Nonempty := by
  refine ⟨fun S T => ⟨fun h i hi => ?_, fun h => biUnion_subset_biUnion_left h⟩,
    fun r r' x y => ?_, fun s t => ⟨?_, ?_⟩⟩
  · let p : ℝ × ℝ := (cond i.1 1 (1 / 4) * sgn i.2.1, cond i.1 1 (1 / 4) * sgn i.2.2)
    have hp : ∀ j, p ∈ tile j ↔ j = i := by
      obtain ⟨r, s, t⟩ := i
      rintro ⟨r', s', t'⟩
      cases r <;> cases r' <;> cases s <;> cases s' <;> cases t <;> cases t' <;> norm_num [p, tile, sgn, abs_le]
    simpa [hp] using h (mem_biUnion hi ((hp i).mpr rfl))
  · simp [tile_edge_iff]
  · exact ⟨0, by simp [tile, sgn], by simp [tile, sgn]⟩
  · rintro ⟨p, ⟨-, h1, h2, h3⟩, -, k1, k2, k3⟩
    cases s <;> cases t <;> simp [sgn] at * <;> linarith

/-! ### At most three tiles to a point -/

theorem exists_separating {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C : Set E} (hA : Convex ℝ A)
    (hC : Convex ℝ C) (nA : (interior A).Nonempty) (nC : (interior C).Nonempty)
    (dAC : Disjoint (interior A) (interior C)) : ∃ (f : E →L[ℝ] ℝ) (s : ℝ), (∀ x ∈ interior A, f x < s) ∧
      (∀ x ∈ interior C, s < f x) ∧ (∀ x ∈ A, f x ≤ s) ∧ ∀ x ∈ C, s ≤ f x := by
  obtain ⟨f, s, fA, fC⟩ := geometric_hahn_banach_open_open hA.interior isOpen_interior
    hC.interior isOpen_interior dAC
  have cl {S : Set E} (hS : Convex ℝ S) (h : (interior S).Nonempty) {x} (hx : x ∈ S) : x ∈ closure (interior S) :=
    (hS.closure_interior_eq_closure_of_nonempty_interior h).ge (subset_closure hx)
  exact ⟨f, s, fA, fC, fun x hx => closure_minimal (fun y hy => (fA y hy).le)
    (isClosed_le f.continuous continuous_const) (cl hA nA hx), fun x hx => closure_minimal (fun y hy => (fC y hy).le)
    (isClosed_le continuous_const f.continuous) (cl hC nC hx)⟩

theorem facet_of_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B C : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C) (cA : IsClosed A) (cC : IsClosed C)
    (nA : (interior A).Nonempty) (nC : (interior C).Nonempty) (dAB : Disjoint (interior A) (interior B))
    (dBC : Disjoint (interior B) (interior C)) (dAC : Disjoint (interior A) (interior C)) {v : E}
    (vA : v ∈ A) (vC : v ∈ C) (hN : A ∪ B ∪ C ∈ 𝓝 v) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ᶠ u in 𝓝 0, f u = 0 → v + u ∈ A ∩ C ∨ v - u ∈ A ∩ C := by
  obtain ⟨f, s, fA, fC, lA, lC⟩ := exists_separating hA hC nA nC dAC
  obtain ⟨a, ha⟩ := nA
  obtain ⟨c, hc⟩ := nC
  have fv : f v = s := le_antisymm (lA v vA) (lC v vC)
  have vB : v ∉ interior B := disjoint_left.mp (dAB.closure_left isOpen_interior)
    ((hA.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩).ge (subset_closure vA))
  have inB {x} (hx : A ∪ B ∪ C ∈ 𝓝 x) (h1 : x ∉ A) (h2 : x ∉ C) : x ∈ interior B := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hx, cA.isOpen_compl.mem_nhds h1, cC.isOpen_compl.mem_nhds h2] with y hy h1 h2
    exact (hy.resolve_right h2).resolve_left h1
  have side {x} (hx : A ∪ B ∪ C ∈ 𝓝 x) (fx : f x = s) (hn : x ∉ A ∩ C) :
      (∀ w, 0 < f w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • w ∈ interior B) ∨
      ∀ w, 0 < f w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ε • w ∈ interior B := by
    have lim (w : E) : Tendsto (fun ε : ℝ => x + ε • w) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    by_cases h : x ∈ A
    · refine .inl fun w hw => ?_
      filter_upwards [self_mem_nhdsWithin, lim w (eventually_mem_nhds_iff.mpr hx),
        lim w (cC.isOpen_compl.mem_nhds fun h' => hn ⟨h, h'⟩)] with ε hε h1 h2
      refine inB h1 (fun h => ?_) h2
      have := lA _ h
      simp only [map_add, map_smul, smul_eq_mul, fx] at this
      linarith [mul_pos (show 0 < ε from hε) hw]
    · refine .inr fun w hw => ?_
      filter_upwards [self_mem_nhdsWithin, lim (-w) (eventually_mem_nhds_iff.mpr hx),
        lim (-w) (cA.isOpen_compl.mem_nhds h)] with ε hε h1 h2
      simp only [smul_neg, ← sub_eq_add_neg] at h1 h2
      refine inB h1 h2 fun h => ?_
      have := lC _ h
      simp only [map_sub, map_smul, smul_eq_mul, fx] at this
      linarith [mul_pos (show 0 < ε from hε) hw]
  have mid {x y z : E} (hx : x ∈ interior B) (hy : y ∈ interior B) (h : (2 : ℝ) • z = x + y) :
      z ∈ interior B := by
    have := hB.interior.midpoint_mem hx hy
    rwa [midpoint_eq_smul_add, ← h, smul_smul, invOf_mul_self, one_smul] at this
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have wa : 0 < f (v - a) := by rw [map_sub, fv]; linarith [fA a ha]
  have wc : 0 < f (c - v) := by rw [map_sub, fv]; linarith [fC c hc]
  refine ⟨f, fun h => by simp [h] at wa, ?_⟩
  have near (g : E → E) (hg : Continuous g) (h0 : g 0 = v) : ∀ᶠ u in 𝓝 0, A ∪ B ∪ C ∈ 𝓝 (g u) :=
    hg.tendsto' 0 v h0 (eventually_mem_nhds_iff.mpr hN)
  filter_upwards [near (v + ·) (by fun_prop) (by simp), near (v - ·) (by fun_prop) (by simp)] with u h1 h2 fu
  by_contra! hu
  rcases side h1 (by simp [fv, fu]) hu.1 with p | p <;> rcases side h2 (by simp [fv, fu]) hu.2 with q | q
  · obtain ⟨ε, hp, hq, hε⟩ := ((p _ wc).and ((q _ wc).and small)).exists
    exact disjoint_left.mp dBC (mid (z := v + ε • (c - v)) hp hq (by module))
      (hC.add_smul_sub_mem_interior vC hc hε)
  · obtain ⟨ε, hp, hq⟩ := ((p _ wc).and (q _ wc)).exists
    exact vB (mid hp hq (by module))
  · obtain ⟨ε, hp, hq⟩ := ((p _ wc).and (q _ wc)).exists
    exact vB (mid hp hq (by module))
  · obtain ⟨ε, hp, hq, hε⟩ := ((p _ wa).and ((q _ wa).and small)).exists
    exact disjoint_left.mp dAB (hA.add_smul_sub_mem_interior vA ha hε)
      (mid (z := v + ε • (a - v)) hp hq (by module))

/-- The common points contain a piece of a hyperplane; in the plane, a segment. -/
def SharesFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A C : Set E) : Prop :=
  ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∃ x, ∀ᶠ y in 𝓝 x, f y = f x → y ∈ A ∩ C

/-- A set of closed convex tiles with interior points, not overlapping, locally finite and filling the space. -/
structure IsConvexTiling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set (Set E)) : Prop where
  convex : ∀ A ∈ S, Convex ℝ A
  closed : ∀ A ∈ S, IsClosed A
  nonempty : ∀ A ∈ S, (interior A).Nonempty
  disjoint : S.Pairwise fun A C => Disjoint (interior A) (interior C)
  locallyFinite : LocallyFinite ((↑) : S → Set E)
  cover : ⋃₀ S = univ

/-- At most three tiles have a common point. -/
def AtMostThree {E : Type*} (S : Set (Set E)) : Prop := ∀ v, {A ∈ S | v ∈ A}.encard ≤ 3

/-- Tiles that meet share a facet. -/
def ContactIsFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set (Set E)) : Prop :=
  S.Pairwise fun A C => (A ∩ C).Nonempty → SharesFacet A C

theorem IsConvexTiling.sharesFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (Set E)}
    (hS : IsConvexTiling S) (h3 : AtMostThree S) : ContactIsFacet S := by
  rintro A hA C hC hAC ⟨v, vA, vC⟩
  obtain ⟨B, hB, dAB, dBC, hBv⟩ : ∃ B, Convex ℝ B ∧ Disjoint (interior A) (interior B) ∧
      Disjoint (interior B) (interior C) ∧ ∀ D ∈ S, v ∈ D → D ⊆ A ∪ B ∪ C := by
    by_cases h : ∃ B ∈ S, v ∈ B ∧ B ≠ A ∧ B ≠ C
    · obtain ⟨B, hB, vB, hBA, hBC⟩ := h
      refine ⟨B, hS.convex B hB, hS.disjoint hA hB hBA.symm, hS.disjoint hB hC hBC, fun D hD vD => ?_⟩
      by_contra hn
      have hDA : D ≠ A := fun h => hn (h ▸ fun x hx => .inl (.inl hx))
      have hDB : D ≠ B := fun h => hn (h ▸ fun x hx => .inl (.inr hx))
      have hDC : D ≠ C := fun h => hn (h ▸ fun x hx => .inr hx)
      have h4 : ({D, A, B, C} : Set (Set E)).encard = 4 :=
        encard_eq_four.mpr ⟨D, A, B, C, hDA, hDB, hDC, hBA.symm, hAC, hBC, rfl⟩
      have := (encard_le_encard (show ({D, A, B, C} : Set (Set E)) ⊆ {A ∈ S | v ∈ A} by
        rintro X (rfl | rfl | rfl | rfl) <;> constructor <;> assumption)).trans (h3 v)
      rw [h4] at this
      exact absurd this (by decide)
    · push Not at h
      refine ⟨∅, convex_empty, by simp, by simp, fun D hD vD => ?_⟩
      by_cases hDA : D = A
      · exact hDA ▸ fun x hx => .inl (.inl hx)
      · exact h D hD vD hDA ▸ fun x hx => .inr hx
  have hN : A ∪ B ∪ C ∈ 𝓝 v := by
    filter_upwards [hS.locallyFinite.eventually_subset (fun D => hS.closed D D.2) v] with y hy
    obtain ⟨D, hD, yD⟩ := mem_sUnion.mp (hS.cover.ge (mem_univ y))
    exact hBv D hD (hy (show (⟨D, hD⟩ : S) ∈ {i : S | y ∈ (i : Set E)} from yD)) yD
  obtain ⟨f, hf, hu⟩ := facet_of_three (hS.convex A hA) hB (hS.convex C hC) (hS.closed A hA) (hS.closed C hC)
    (hS.nonempty A hA) (hS.nonempty C hC) dAB dBC (hS.disjoint hA hC hAC) vA vC hN
  refine ⟨f, hf, ?_⟩
  by_cases h : ∀ᶠ u in 𝓝 0, f u = 0 → v - u ∈ A ∩ C
  · refine ⟨v, ?_⟩
    filter_upwards [(Continuous.tendsto' (f := fun y => v - y) (by fun_prop) v 0 (by simp)).eventually h] with y hy h
    simpa using hy (by simp [h])
  · obtain ⟨u, ⟨fu, hn⟩, hu⟩ := ((not_eventually.mp h).mono fun u h => Classical.not_imp.mp h).and_eventually
      hu.eventually_nhds |>.exists
    have cl : IsClosed (A ∩ C) := (hS.closed A hA).inter (hS.closed C hC)
    refine ⟨v + u, ?_⟩
    have lim : Tendsto (fun y => y - v) (𝓝 (v + u)) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hn' : ∀ᶠ w in 𝓝 u, v - w ∉ A ∩ C :=
      (show Continuous fun w => v - w by fun_prop).continuousAt.eventually (cl.isOpen_compl.mem_nhds hn)
    filter_upwards [lim.eventually hu, lim.eventually hn'] with y h1 h2 h
    simpa using (h1 (by simp [h, fu])).resolve_right h2

/-! ### In the plane the two conditions are equivalent -/

/-- The determinant of two vectors. -/
def det (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

theorem apply_eq (f : (Fin 2 → ℝ) →L[ℝ] ℝ) (y : Fin 2 → ℝ) :
    f y = y 0 * f (Pi.single 0 1) + y 1 * f (Pi.single 1 1) := by
  conv_lhs => rw [show y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

theorem exists_mul_det {A C : Set (Fin 2 → ℝ)} (hA : Convex ℝ A) (hC : Convex ℝ C) (nA : (interior A).Nonempty)
    (nC : (interior C).Nonempty) (dAC : Disjoint (interior A) (interior C)) {v x : Fin 2 → ℝ}
    (hv : v ∈ A ∩ C) (hx : x ∈ A ∩ C) (hxv : x ≠ v) : ∃ k : ℝ, (∀ y ∈ interior A, k * det (x - v) (y - v) < 0) ∧
      (∀ y ∈ interior C, 0 < k * det (x - v) (y - v)) ∧ ∀ y ∈ A, k * det (x - v) (y - v) ≤ 0 := by
  obtain ⟨f, s, fA, fC, lA, lC⟩ := exists_separating hA hC nA nC dAC
  have fv := le_antisymm (lA v hv.1) (lC v hv.2)
  have fx := le_antisymm (lA x hx.1) (lC x hx.2)
  have hf := apply_eq f
  have h0 : (x - v) 0 * f (Pi.single 0 1) + (x - v) 1 * f (Pi.single 1 1) = 0 := by
    rw [← hf, map_sub, fv, fx, sub_self]
  obtain ⟨k, hk⟩ : ∃ k, ∀ y, k * det (x - v) (y - v) = f y - s := by
    simp only [← fv, ← map_sub, hf (_ - v), det]
    generalize f (Pi.single 0 1) = p at *
    generalize f (Pi.single 1 1) = q at *
    by_cases h : (x - v) 0 = 0
    · have h1 : (x - v) 1 ≠ 0 := fun h1 => hxv (sub_eq_zero.mp (by ext i; fin_cases i; exacts [h, h1]))
      have hq : q = 0 := by
        rw [h, zero_mul, zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_left h1
      refine ⟨-p / (x - v) 1, fun y => ?_⟩
      rw [h, hq]
      field_simp
      ring
    · refine ⟨q / (x - v) 0, fun y => ?_⟩
      field_simp
      linear_combination -(y - v) 0 * h0
  exact ⟨k, fun y hy => (hk y).trans_lt (sub_neg.mpr (fA y hy)),
    fun y hy => (sub_pos.mpr (fC y hy)).trans_eq (hk y).symm, fun y hy => (hk y).trans_le (sub_nonpos.mpr (lA y hy))⟩

theorem exists_smul_of_det {x y : Fin 2 → ℝ} (hx : x ≠ 0) (h : det x y = 0) : ∃ c : ℝ, y = c • x := by
  simp only [det] at h
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 => hx (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
    exact ⟨y 1 / x 1, funext (Fin.forall_fin_two.mpr ⟨by simp [h0, (mul_eq_zero.mp h).resolve_left h1], by simp [h1]⟩)⟩
  · refine ⟨y 0 / x 0, funext (Fin.forall_fin_two.mpr ⟨by simp [h0], ?_⟩)⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

theorem not_three_edges {A : Set (Fin 2 → ℝ)} {B : Fin 3 → Set (Fin 2 → ℝ)} (hA : Convex ℝ A)
    (hB : ∀ i, Convex ℝ (B i)) (nA : (interior A).Nonempty) (nB : ∀ i, (interior (B i)).Nonempty)
    (dA : ∀ i, Disjoint (interior A) (interior (B i)))
    (dB : Pairwise fun i j => Disjoint (interior (B i)) (interior (B j))) {v : Fin 2 → ℝ} (vA : v ∈ A)
    (vB : ∀ i, v ∈ B i) : ∃ i, ¬ (A ∩ B i).Nontrivial := by
  by_contra! h
  choose x hx hxv using fun i => (h i).exists_ne v
  obtain ⟨a, ha⟩ := nA
  choose b hb using nB
  choose k k1 k2 k3 using fun i => exists_mul_det hA (hB i) ⟨a, ha⟩ ⟨b i, hb i⟩ (dA i) ⟨vA, vB i⟩ (hx i) (hxv i)
  -- two of the common points on the same ray, the nearer one in three of the sets
  have near {i j : Fin 3} (hij : i ≠ j) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (h : x j - v = c • (x i - v)) : False := by
    have hj : x j ∈ B i := by
      rw [show x j = (1 - c) • v + c • x i by rw [← sub_add_cancel (x j) v, h]; module]
      exact hB i (vB i) (hx i).2 (by linarith) hc.le (by ring)
    obtain ⟨l, l1, l2, -⟩ := exists_mul_det (hB i) (hB j) ⟨b i, hb i⟩ ⟨b j, hb j⟩ (dB hij) ⟨vB i, vB j⟩
      ⟨hj, (hx j).2⟩ (hxv j)
    obtain ⟨m, m1, m2, -⟩ := exists_mul_det hA (hB i) ⟨a, ha⟩ ⟨b i, hb i⟩ (dA i) ⟨vA, vB i⟩
      ⟨(hx j).1, hj⟩ (hxv j)
    have q1 := mul_neg_of_neg_of_pos (k1 j a ha) (k2 j _ (hb j))
    have q2 := mul_neg_of_neg_of_pos (l1 _ (hb i)) (l2 _ (hb j))
    have q3 := mul_neg_of_neg_of_pos (m1 a ha) (m2 _ (hb i))
    generalize det (x j - v) (a - v) = p at *
    generalize det (x j - v) (b i - v) = q at *
    generalize det (x j - v) (b j - v) = r at *
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg q1 q2) q3
    nlinarith [sq_nonneg (k j * l * m * p * q * r)]
  have same {i j : Fin 3} (hij : i ≠ j) (h : 0 < det (x i - v) (a - v) * det (x j - v) (a - v)) : False := by
    have i1 := k1 i a ha
    have j1 := k1 j a ha
    have i2 := k3 i _ (hx j).1
    have j2 := k3 j _ (hx i).1
    have hk : 0 < k i * k j := by
      have := mul_pos_of_neg_of_neg i1 j1
      exact pos_of_mul_pos_left (b := det (x i - v) (a - v) * det (x j - v) (a - v)) (by linarith) h.le
    have anti : det (x j - v) (x i - v) = - det (x i - v) (x j - v) := by simp only [det]; ring
    have h0 : det (x i - v) (x j - v) = 0 := by
      rw [anti] at j2
      have : k i ≠ 0 := left_ne_zero_of_mul hk.ne'
      rcases this.lt_or_gt with hi | hi
      · have hj : k j < 0 := by nlinarith
        nlinarith
      · have hj : 0 < k j := by nlinarith
        nlinarith
    obtain ⟨c, hc⟩ := exists_smul_of_det (sub_ne_zero.mpr (hxv i)) h0
    have hc0 : 0 < c := by
      have : det (x j - v) (a - v) = c * det (x i - v) (a - v) := by
        rw [hc]; simp only [det, Pi.smul_apply, smul_eq_mul]; ring
      rw [this] at h
      by_contra! hn
      nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (det (x i - v) (a - v)))]
    rcases le_total c 1 with h1 | h1
    · exact near hij hc0 h1 hc
    · exact near hij.symm (inv_pos.mpr hc0) (inv_le_one_of_one_le₀ h1) (by rw [hc, inv_smul_smul₀ hc0.ne'])
  have ne (i) : det (x i - v) (a - v) ≠ 0 := fun h => by simpa [h] using k1 i a ha
  have h01 := same (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := same (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := same (show (1 : Fin 3) ≠ 2 by decide)
  rcases (ne 0).lt_or_gt with p | p <;> rcases (ne 1).lt_or_gt with q | q <;> rcases (ne 2).lt_or_gt with r | r <;>
    first
    | exact h01 (mul_pos p q) | exact h01 (mul_pos_of_neg_of_neg p q)
    | exact h02 (mul_pos p r) | exact h02 (mul_pos_of_neg_of_neg p r)
    | exact h12 (mul_pos q r) | exact h12 (mul_pos_of_neg_of_neg q r)

theorem SharesFacet.nontrivial {A C : Set (Fin 2 → ℝ)} (h : SharesFacet A C) : (A ∩ C).Nontrivial := by
  obtain ⟨f, hf, x, hx⟩ := h
  let w : Fin 2 → ℝ := f (Pi.single 1 1) • Pi.single 0 1 - f (Pi.single 0 1) • Pi.single 1 1
  have hw : w ≠ 0 := fun h => hf (by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [w] at h0 h1
    exact ContinuousLinearMap.ext fun y => by simp [apply_eq f y, h0, h1])
  have fw : f w = 0 := by simp only [w, map_sub, map_smul, smul_eq_mul]; ring
  have lim : Tendsto (fun ε : ℝ => x + ε • w) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h, hε⟩ := ((lim.eventually hx).and self_mem_nhdsWithin).exists
  exact ⟨x, hx.self_of_nhds rfl, _, h (by simp [fw]), by simpa [hw] using (show 0 < ε from hε).ne'⟩

theorem IsConvexTiling.atMostThree_iff {S : Set (Set (Fin 2 → ℝ))} (hS : IsConvexTiling S) :
    AtMostThree S ↔ ContactIsFacet S := by
  refine ⟨hS.sharesFacet, fun h v => ?_⟩
  by_contra! h3
  obtain ⟨t, ht, h4⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h3)
  obtain ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, rfl⟩ :=
    encard_eq_four.mp (h4.trans (by norm_num : (3 : ℕ∞) + 1 = 4))
  have hA := ht (show A ∈ ({A, B, C, D} : Set _) by simp)
  have hT : ∀ i, ![B, C, D] i ∈ S ∧ v ∈ ![B, C, D] i := by
    intro i; fin_cases i <;> [exact ht (a := B) (by simp); exact ht (a := C) (by simp); exact ht (a := D) (by simp)]
  have hne : ∀ i, A ≠ ![B, C, D] i := by intro i; fin_cases i <;> assumption
  have hinj : Pairwise fun i j => ![B, C, D] i ≠ ![B, C, D] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply Ne.symm; assumption)
  obtain ⟨i, hi⟩ := not_three_edges (B := ![B, C, D]) (hS.convex A hA.1) (fun i => hS.convex _ (hT i).1)
    (hS.nonempty A hA.1) (fun i => hS.nonempty _ (hT i).1) (fun i => hS.disjoint hA.1 (hT i).1 (hne i))
    (fun i j hij => hS.disjoint (hT i).1 (hT j).1 (hinj hij)) hA.2 fun i => (hT i).2
  exact hi (h hA.1 (hT i).1 (hne i) ⟨v, hA.2, (hT i).2⟩).nontrivial

/-! ### Without local finiteness -/

/-- The cone above the diagonals, the lower half-plane, and the wedges between them cut at the powers of two. -/
def cutWedges : Set (Set (Fin 2 → ℝ)) :=
  {{x | x 1 ≤ 0}, {x | |x 0| ≤ x 1}} ∪ range fun p : Bool × ℤ =>
    {x | 2 ^ p.2 ≤ sgn p.1 * x 0 ∧ sgn p.1 * x 0 ≤ 2 ^ (p.2 + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn p.1 * x 0}

theorem disjoint_interior_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C : Set E} (f : E →L[ℝ] ℝ)
    (s : ℝ) (w : E) (hw : 0 < f w) (hA : ∀ x ∈ A, f x ≤ s) (hC : ∀ x ∈ C, s ≤ f x) :
    Disjoint (interior A) (interior C) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have lim : Tendsto (fun ε : ℝ => x + ε • w) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • w ∈ A := lim (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨ε, h, hε⟩ := (hmem.and self_mem_nhdsWithin).exists
  have h1 := hA _ h
  have h2 := hC x (interior_subset hx')
  simp only [map_add, map_smul, smul_eq_mul] at h1
  have := mul_pos (show (0 : ℝ) < ε from hε) hw
  linarith

theorem exists_not_contactIsFacet : ∃ S : Set (Set (Fin 2 → ℝ)),
    (∀ A ∈ S, Convex ℝ A ∧ IsClosed A ∧ (interior A).Nonempty) ∧
      S.Pairwise (fun A C => Disjoint (interior A) (interior C)) ∧ ⋃₀ S = univ ∧ AtMostThree S ∧
      ¬ ContactIsFacet S := by
  have pow (k : ℤ) : (0 : ℝ) < 2 ^ k := by positivity
  have dbl (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]
  have le_abs (s : Bool) (x : ℝ) : sgn s * x ≤ |x| := by
    cases s <;> simp only [sgn, cond]
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  let π (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨cutWedges, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ((rfl | rfl) | ⟨⟨s, k⟩, rfl⟩)
    · refine ⟨fun x hx y hy a b ha hb _ => ?_, isClosed_le (by fun_prop) (by fun_prop), ![0, -1],
        interior_maximal (s := {x | x 1 ≤ 0}) (t := {x : Fin 2 → ℝ | x 1 < 0}) (fun x (hx : x 1 < 0) => hx.le)
          (isOpen_lt (by fun_prop) (by fun_prop)) (by simp)⟩
      simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      nlinarith
    · refine ⟨fun x hx y hy a b ha hb _ => ?_, isClosed_le (by fun_prop) (by fun_prop), ![0, 1],
        interior_maximal (s := {x | |x 0| ≤ x 1}) (t := {x : Fin 2 → ℝ | |x 0| < x 1})
          (fun x (hx : |x 0| < x 1) => hx.le) (isOpen_lt (by fun_prop) (by fun_prop)) (by simp)⟩
      simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_le] at *
      constructor <;> nlinarith
    · refine ⟨fun x hx y hy a b ha hb hab => ?_, ?_, ![sgn s * (3 / 2 * 2 ^ k), 2 ^ k],
        interior_maximal
          (s := {x | 2 ^ k ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0})
          (t := {x : Fin 2 → ℝ | 2 ^ k < sgn s * x 0 ∧ sgn s * x 0 < 2 ^ (k + 1) ∧ 0 < x 1 ∧ x 1 < sgn s * x 0})
          (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩) ?_ ?_⟩
      · obtain rfl : b = 1 - a := by linarith
        simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        obtain ⟨h1, h2, h3, h4⟩ := hx
        obtain ⟨k1, k2, k3, k4⟩ := hy
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
      · simp only [setOf_and]
        exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
      · simp only [setOf_and]
        exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
          ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))
      · have := pow k
        simp only [mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, sq, dbl]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have hsym : ∀ A C : Set (Fin 2 → ℝ), Disjoint (interior A) (interior C) → Disjoint (interior C) (interior A) :=
      fun _ _ h => h.symm
    have hLU : Disjoint (interior {x : Fin 2 → ℝ | x 1 ≤ 0}) (interior {x | |x 0| ≤ x 1}) :=
      disjoint_interior_of_le (π 1) 0 ![0, 1] (by simp [π]) (fun x hx => hx) fun x hx => (abs_nonneg _).trans hx
    have hL (s : Bool) (k : ℤ) := disjoint_interior_of_le (A := {x : Fin 2 → ℝ | x 1 ≤ 0})
      (C := {x | 2 ^ k ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0})
      (π 1) 0 ![0, 1] (by simp [π]) (fun x hx => hx) fun x hx => hx.2.2.1
    have hU (s : Bool) (k : ℤ) := disjoint_interior_of_le (C := {x : Fin 2 → ℝ | |x 0| ≤ x 1})
      (A := {x | 2 ^ k ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0})
      (π 1 - sgn s • π 0) 0 ![0, 1] (by simp [π]) (fun x hx => by simpa [π] using hx.2.2.2)
      fun x hx => by simpa [π] using (le_abs s (x 0)).trans hx
    have hT (s : Bool) (k l : ℤ) (h : k < l) := disjoint_interior_of_le
      (A := {x : Fin 2 → ℝ | 2 ^ k ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0})
      (C := {x | 2 ^ l ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (l + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0})
      (sgn s • π 0) (2 ^ l) ![sgn s, 0] (by simp [π, sq])
      (fun x hx => hx.2.1.trans (zpow_le_zpow_right₀ one_le_two h)) fun x hx => hx.1
    have hS (k l : ℤ) := disjoint_interior_of_le
      (A := {x : Fin 2 → ℝ | 2 ^ k ≤ sgn false * x 0 ∧ sgn false * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧
        x 1 ≤ sgn false * x 0})
      (C := {x | 2 ^ l ≤ sgn true * x 0 ∧ sgn true * x 0 ≤ 2 ^ (l + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn true * x 0})
      (π 0) 0 ![1, 0] (by simp [π])
      (fun x hx => by
        have := (pow k).trans_le hx.1
        simp only [sgn, cond] at this
        change x 0 ≤ 0
        linarith)
      fun x hx => by
        have := (pow l).trans_le hx.1
        simp only [sgn, cond] at this
        change 0 ≤ x 0
        linarith
    rintro _ ((rfl | rfl) | ⟨⟨s, k⟩, rfl⟩) _ ((rfl | rfl) | ⟨⟨t, l⟩, rfl⟩) h
    · exact absurd rfl h
    · exact hLU
    · exact hL t l
    · exact hLU.symm
    · exact absurd rfl h
    · exact (hU t l).symm
    · exact (hL s k).symm
    · exact hU s k
    · obtain rfl | hst := eq_or_ne s t
      · rcases lt_trichotomy k l with hkl | rfl | hkl
        · exact hT s k l hkl
        · exact absurd rfl h
        · exact (hT s l k hkl).symm
      · cases s <;> cases t
        · exact absurd rfl hst
        · exact hS k l
        · exact (hS l k).symm
        · exact absurd rfl hst
  · refine eq_univ_of_forall fun v => ?_
    by_cases h1 : v 1 ≤ 0
    · exact ⟨_, .inl (.inl rfl), h1⟩
    by_cases h2 : |v 0| ≤ v 1
    · exact ⟨_, .inl (.inr rfl), h2⟩
    push Not at h1 h2
    obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (h1.trans h2) one_lt_two
    have : ∃ s, sgn s * v 0 = |v 0| := by
      rcases abs_choice (v 0) with h | h
      · exact ⟨true, by simp [sgn, h]⟩
      · exact ⟨false, by simp [sgn, h]⟩
    obtain ⟨s, hs⟩ := this
    exact ⟨_, .inr ⟨(s, n), rfl⟩, by simpa only [mem_setOf_eq, hs] using ⟨hn, hn'.le, h1.le, h2.le⟩⟩
  · intro v
    have three (A B C : Set (Fin 2 → ℝ)) : ({A, B, C} : Set (Set (Fin 2 → ℝ))).encard ≤ 3 := by
      have h1 := encard_insert_le ({B, C} : Set (Set (Fin 2 → ℝ))) A
      have h2 := encard_insert_le ({C} : Set (Set (Fin 2 → ℝ))) B
      rw [encard_singleton] at h2
      exact h1.trans ((add_le_add h2 le_rfl).trans (by norm_num))
    by_cases h0 : v 0 = 0
    · refine (encard_le_encard ?_).trans (three {x | x 1 ≤ 0} {x | |x 0| ≤ x 1} ∅)
      rintro _ ⟨(rfl | rfl) | ⟨⟨s, k⟩, rfl⟩, hv⟩
      · simp
      · simp
      · have := (pow k).trans_le hv.1
        simp [h0] at this
    obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (abs_pos.mpr h0) (one_lt_two (α := ℝ))
    have : ∃ s, sgn s * v 0 = |v 0| := by
      rcases abs_choice (v 0) with h | h
      · exact ⟨true, by simp [sgn, h]⟩
      · exact ⟨false, by simp [sgn, h]⟩
    obtain ⟨s, hs⟩ := this
    have key (t : Bool) (k : ℤ) (h1 : 2 ^ k ≤ sgn t * v 0) (h2 : sgn t * v 0 ≤ 2 ^ (k + 1)) :
        t = s ∧ (k = n ∨ k = n - 1) := by
      obtain rfl : t = s := by
        by_contra hts
        exact h0 (eq_zero hts ((pow k).le.trans h1) (hs ▸ abs_nonneg _))
      rw [hs] at h1 h2
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp (h1.trans_lt hn')
      have := (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp (hn.trans h2)
      exact ⟨rfl, by omega⟩
    let T (k : ℤ) : Set (Fin 2 → ℝ) :=
      {x | 2 ^ k ≤ sgn s * x 0 ∧ sgn s * x 0 ≤ 2 ^ (k + 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ sgn s * x 0}
    by_cases h1 : v 1 ≤ 0
    · refine (encard_le_encard ?_).trans (three {x | x 1 ≤ 0} (T n) (T (n - 1)))
      rintro _ ⟨(rfl | rfl) | ⟨⟨t, k⟩, rfl⟩, hv⟩
      · exact .inl rfl
      · exact absurd ((abs_pos.mpr h0).trans_le hv) h1.not_gt
      · obtain ⟨rfl, rfl | rfl⟩ := key t k hv.1 hv.2.1
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · refine (encard_le_encard ?_).trans (three {x | |x 0| ≤ x 1} (T n) (T (n - 1)))
      rintro _ ⟨(rfl | rfl) | ⟨⟨t, k⟩, rfl⟩, hv⟩
      · exact absurd hv h1
      · exact .inl rfl
      · obtain ⟨rfl, rfl | rfl⟩ := key t k hv.1 hv.2.1
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
  · intro h
    have hne : ({x | x 1 ≤ 0} : Set (Fin 2 → ℝ)) ≠ {x | |x 0| ≤ x 1} := fun e => by
      have : (![0, -1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | |x 0| ≤ x 1} := e ▸ (by simp)
      norm_num at this
    obtain ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, hxy⟩ :=
      (h (.inl (.inl rfl)) (.inl (.inr rfl)) hne ⟨0, by simp, by simp⟩).nontrivial
    have zero (z : Fin 2 → ℝ) (h1 : z 1 ≤ 0) (h2 : |z 0| ≤ z 1) : z = 0 := by
      have h3 := abs_nonneg (z 0)
      have h4 : z 0 = 0 := abs_eq_zero.mp (by linarith)
      ext i
      fin_cases i
      · exact h4
      · exact le_antisymm h1 (h3.trans h2)
    exact hxy ((zero x hx hx').trans (zero y hy hy').symm)

/-! ### From dimension three on the bound is strictly stronger -/

/-- The coordinates of `ℝⁿ`, preceded by zero. -/
def coord {n : ℕ} (k : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  Fin.cases 0 (fun m => ContinuousLinearMap.proj m) k

/-- The cone on which the `k`-th of the `n + 1` coordinates is least.  These are the cones, from an inner point,
over the facets of a simplex. -/
def fan {n : ℕ} (k : Fin (n + 1)) : Set (Fin n → ℝ) := {x | ∀ j, coord k x ≤ coord j x}

theorem exists_coord {n : ℕ} (z : Fin (n + 1) → ℝ) : ∃ x : Fin n → ℝ, ∀ j, coord j x = z j - z 0 :=
  ⟨fun m => z m.succ - z 0, fun j => by cases j using Fin.cases <;> simp [coord]⟩

theorem fan_interior {n : ℕ} (k : Fin (n + 1)) : (interior (fan k)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_coord (Pi.single k (-1))
  refine ⟨x, mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun j => ?_)⟩
  by_cases h : j = k
  · simp [h]
  · exact (((coord k).continuous.tendsto x).eventually_lt ((coord j).continuous.tendsto x)
      (by rw [hx, hx]; simp [h]; linarith)).mono fun _ => le_of_lt

theorem fan_disjoint {n : ℕ} {k l : Fin (n + 1)} (h : k ≠ l) :
    Disjoint (interior (fan k)) (interior (fan l)) := by
  refine disjoint_left.mpr fun x hk hl => ?_
  obtain ⟨w, hw⟩ := exists_coord (Pi.single k 1)
  have lim : Tendsto (fun ε : ℝ => x + ε • w) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h1, -⟩, hε⟩ := ((lim.eventually (inter_mem (mem_interior_iff_mem_nhds.mp hk)
    (mem_interior_iff_mem_nhds.mp hl))).and self_mem_nhdsWithin).exists
  have h1 := h1 l
  have h2 := interior_subset hl k
  simp only [map_add, map_smul, smul_eq_mul, hw, Pi.single_eq_same, Pi.single_eq_of_ne h.symm] at h1
  have : 0 < ε := hε
  linarith

theorem fan_injective {n : ℕ} : Function.Injective (fan (n := n)) := fun k l h => by
  by_contra hkl
  obtain ⟨x, hx⟩ := fan_interior k
  exact disjoint_left.mp (fan_disjoint hkl) hx (h ▸ hx)

theorem fan_isConvexTiling (n : ℕ) : IsConvexTiling (range (fan (n := n))) where
  convex := by
    rintro _ ⟨k, rfl⟩ x hx y hy s t hs ht -
    intro j
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx j) hs) (mul_le_mul_of_nonneg_left (hy j) ht)
  closed := by
    rintro _ ⟨k, rfl⟩
    simp only [fan, setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (coord k).continuous (coord j).continuous
  nonempty := by rintro _ ⟨k, rfl⟩; exact fan_interior k
  disjoint := by rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h; exact fan_disjoint fun e => h (e ▸ rfl)
  locallyFinite := locallyFinite_of_finite _
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := Finite.exists_min fun j : Fin (n + 1) => coord j x
    exact ⟨_, ⟨k, rfl⟩, hk⟩

theorem fan_contactIsFacet (n : ℕ) : ContactIsFacet (range (fan (n := n))) := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h -
  have hkl : k ≠ l := fun e => h (e ▸ rfl)
  obtain ⟨w, hw⟩ := exists_coord (Pi.single k 1)
  obtain ⟨x, hx⟩ := exists_coord (fun j => if j = k ∨ j = l then -1 else 0)
  refine ⟨coord k - coord l, fun h => ?_, x, ?_⟩
  · have := DFunLike.congr_fun h w
    simp [hw, hkl.symm] at this
  · have : ∀ᶠ y in 𝓝 x, ∀ j, j = k ∨ j = l ∨ coord k y < coord j y := eventually_all.mpr fun j => by
      by_cases h : j = k ∨ j = l
      · exact .of_forall fun y => by tauto
      · exact (((coord k).continuous.tendsto x).eventually_lt ((coord j).continuous.tendsto x)
          (by rw [hx, hx]; simp [h]; linarith)).mono fun _ h => .inr (.inr h)
    filter_upwards [this] with y hy h
    have h : coord k y = coord l y := by simpa [hx, sub_eq_zero] using h
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases hy j with rfl | rfl | hj <;> linarith

theorem atMostThree_warrantsNontrivially {n : ℕ} (hn : 3 ≤ n) :
    WarrantsNontrivially {S : Set (Set (Fin n → ℝ)) | IsConvexTiling S} AtMostThree ContactIsFacet := by
  refine ⟨⟨{univ}, ⟨by simp [convex_univ], by simp, by simp, by simp, locallyFinite_of_finite _, by simp⟩, fun v => ?_⟩,
    fun S hS => hS.sharesFacet, _, fan_isConvexTiling n, fan_contactIsFacet n, fun h => ?_⟩
  · exact (encard_le_encard (sep_subset _ _)).trans (by simp)
  · have := h 0
    rw [show {A ∈ range (fan (n := n)) | 0 ∈ A} = range fan from
      sep_eq_self_iff_mem_true.mpr (by rintro _ ⟨k, rfl⟩; simp [fan]), ← image_univ,
      fan_injective.encard_image, encard_univ] at this
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
    have : n + 1 ≤ 3 := by exact_mod_cast this
    omega

end Cascade.Contact.Tilings.CellContact
