import Research.A003.RelaxedSection

/-!
# A003 — joint conservativity without a relaxed section: the bipartite split

Coarse: one open, settled holder `2`, the release's one-holder presentation
`Form.Pres.OneHolder.P`.  Fine `Pf`: `2` becomes a closed whole of two open parts `5`, `6`
(existence unsettled), with the exclusions `(5,5)` and `(6,6)`: no connection runs inside a part.
Only cross-part connections are licensed at `2`'s leaves.

* `K` is a certified coarsening.
* **No relaxed section** (`no_relSection`), hence no section (`no_section`): a section must choose one
  fine holder for `2` and license `2 — 2` between it and itself, but `Pf.lic (some 5) (some 5)` and
  `Pf.lic (some 6) (some 6)` are false.
* **Jointly conservative** (`jointConservative`): every coarse completion `G` lifts to its *bipartite
  double cover* (`cover`, `up`): leaf `a` becomes `2a` (in `5`) and `2a+1` (in `6`), each connection
  `(a,c)` becomes `(2a, 2c+1)` and `(2a+1, 2c)`.  The cover answers every route question as `G` does
  (`ans_cover`, for any presentation): walks project along `b ↦ b / 2` and lift from either copy.
* **The lift cannot be a re-owning** (`no_reowning`, `not_isoLeaf_image`): the coarse triangle `Gtri`
  is not the coarsening of any fine completion with the same connections and owners at their ends, not
  even up to isolated leaves.  So every lift for this coarsening must change the connection structure;
  no notion whose lift only re-owns old leaves and adds isolated ones (`Section`, `RelSection`) can be
  necessary for joint conservativity.
-/

namespace Research.A003.Bipartite
open Form Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint
open Research.A003.RelaxedSection Cascade.Agreement
open Organization.Redescription (cmap)

/-! The coarse presentation, one open, settled holder `2`, is the release's `OneHolder.P`
(`Form.Pres.OneHolder.P`), and the redescription on referents, `5, 6 ↦ 2`, is the release's
`Organization.Redescription.cmap`: neither is declared again here. -/

/-- Fine: `2` is a closed whole of the open parts `5`, `6`; no connection inside a part. -/
def Pf : Pres := ⟨[2, 5, 6], [(5, 2), (6, 2)], [5, 6], [], [5, 6], [], [], [(5, 5), (6, 6)]⟩

theorem wd : OneHolder.P.wellDeclared = true ∧ Pf.wellDeclared = true := by decide

/-- A certified coarsening. -/
def K : Coarsening Pf OneHolder.P := Coarsening.ofCheck cmap (by decide)

/-- The one holder of the coarse presentation (the release proves the same of its own copy of
the one-holder presentation, in `Organization.Redescription.WithoutSection`). -/
theorem coarse_holder {o : Nat} (h : OneHolder.P.isHolder o = true) : o = 2 := by
  have hm := OneHolder.P.mem_refs_of_isHolder h
  simpa [OneHolder.P] using hm

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 5 ∨ o = 6 := by
  have hm := Pf.mem_refs_of_isHolder h
  simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The licensing that blocks every section: inside a part nothing is licensed, across parts
everything is. -/
theorem lic_table : Pf.lic (some 5) (some 5) = false ∧ Pf.lic (some 6) (some 6) = false ∧
    Pf.lic (some 5) (some 6) = true ∧ Pf.lic (some 6) (some 5) = true ∧
    OneHolder.P.lic (some 2) (some 2) = true := by decide

/-! ## No (relaxed) section -/

/-- **No relaxed section exists.** -/
theorem no_relSection : RelSection K → False := by
  intro R
  obtain ⟨hh, -, -⟩ := R.sec_holder 2 (by decide)
  have h2 : HolderOpt OneHolder.P (some 2) := fun o ho => by cases ho; decide
  have := R.lic (some 2) (some 2) h2 h2 (by decide)
  simp only [Option.map_some] at this
  rcases Pf_holder hh with h | h <;> rw [h] at this <;> exact absurd this (by decide)

/-- **No section exists.** -/
theorem no_section : Section K → False := fun Sc => no_relSection (ofSection Sc)

/-! ## The bipartite double cover -/

/-- The bipartite double cover of a structure (owners read at `b / 2`). -/
def cover (G : Comp) : Comp :=
  ⟨G.leaves.flatMap (fun a => [2 * a, 2 * a + 1]), fun b => G.owner (b / 2),
    G.E.flatMap (fun e => [(2 * e.1, 2 * e.2 + 1), (2 * e.1 + 1, 2 * e.2)])⟩

theorem mem_cover_leaves {G : Comp} {b : Nat} : b ∈ (cover G).leaves ↔ b / 2 ∈ G.leaves := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h | h⟩ <;> (subst h; rwa [show _ / 2 = a by omega])
  · intro h
    refine ⟨b / 2, h, ?_⟩
    omega

theorem cover_edges {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) :
    ∀ f ∈ (cover G).E, f.1 ∈ (cover G).leaves ∧ f.2 ∈ (cover G).leaves := by
  intro f hf
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h <;>
    exact ⟨mem_cover_leaves.2 (by rw [show _ / 2 = e.1 by omega]; exact (hE e he).1),
      mem_cover_leaves.2 (by rw [show _ / 2 = e.2 by omega]; exact (hE e he).2)⟩

theorem cover_proj {G : Comp} {f : Edge} (hf : f ∈ (cover G).E) : (f.1 / 2, f.2 / 2) ∈ G.E := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h
  · show (2 * e.1 / 2, (2 * e.2 + 1) / 2) ∈ G.E
    rw [show 2 * e.1 / 2 = e.1 by omega, show (2 * e.2 + 1) / 2 = e.2 by omega]; exact he
  · show ((2 * e.1 + 1) / 2, 2 * e.2 / 2) ∈ G.E
    rw [show 2 * e.2 / 2 = e.2 by omega, show (2 * e.1 + 1) / 2 = e.1 by omega]; exact he

/-- **Walks lift to the cover from either copy of their start.** -/
theorem walk_lift {G : Comp} : ∀ {k a c : Nat}, Walk G.E k a c →
    ∀ i, i < 2 → ∃ j, j < 2 ∧ Walk (cover G).E k (2 * a + i) (2 * c + j) := by
  intro k a c w
  induction w with
  | nil a => intro i hi; exact ⟨i, hi, .nil _⟩
  | @cons k a m c he _ ih =>
    intro i hi
    obtain ⟨j, hj, w'⟩ := ih (1 - i) (by omega)
    refine ⟨j, hj, .cons ?_ w'⟩
    simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨(a, m), he, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · left; simp
    · right; simp

/-- **The double cover answers every route question as the structure does** (any presentation). -/
theorem ans_cover (P : Pres) (G : Comp) (S T : List Nat) (ℓ : Nat) :
    P.Ans (cover G) S T ℓ ↔ P.Ans G S T ℓ := by
  unfold Pres.Ans
  constructor
  · exact RouteP.map (fun b => b / 2) (fun f hf => cover_proj hf) (fun _ h => h) (fun _ h => h)
  · rintro ⟨a, c, k, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, h1, h2, w⟩
    obtain ⟨j, hj, w'⟩ := walk_lift w 0 (by omega)
    refine ⟨2 * a + 0, 2 * c + j, k, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩, h1, h2, w'⟩
    · show P.den G x ((2 * a + 0) / 2)
      rw [show (2 * a + 0) / 2 = a by omega]; exact hdx
    · show P.den G y ((2 * c + j) / 2)
      rw [show (2 * c + j) / 2 = c by omega]; exact hdy

/-! ## The fine lift -/

/-- The fine lift: the double cover, with the even copy of a leaf of `2` in `5` and the odd copy
in `6`. -/
def up (G : Comp) : Comp :=
  ⟨(cover G).leaves, fun b => (G.owner (b / 2)).map (fun _ => if b % 2 = 0 then 5 else 6),
    (cover G).E⟩

theorem up_owner_even (G : Comp) (a : Nat) : (up G).owner (2 * a) = (G.owner a).map (fun _ => 5) := by
  have h1 : 2 * a / 2 = a := by omega
  have h2 : 2 * a % 2 = 0 := by omega
  simp [up, h1, h2]

theorem up_owner_odd (G : Comp) (a : Nat) :
    (up G).owner (2 * a + 1) = (G.owner a).map (fun _ => 6) := by
  have h1 : (2 * a + 1) / 2 = a := by omega
  have h2 : (2 * a + 1) % 2 = 1 := by omega
  simp [up, h1, h2]

theorem lic_cross (oa oc : Option Nat) :
    Pf.lic (oa.map fun _ => 5) (oc.map fun _ => 6) = true ∧
      Pf.lic (oa.map fun _ => 6) (oc.map fun _ => 5) = true := by
  cases oa <;> cases oc <;> simp only [Option.map_some, Option.map_none] <;> decide

/-- **Every coarse completion lifts to a fine completion.** -/
theorem up_completes {G : Comp} (hG : OneHolder.P.Completes G) : Pf.Completes (up G) := by
  refine ⟨cover_edges hG.edges, fun b _ o ho => ?_, fun x hx hu => ?_, fun f hf => ?_, fun e he => ?_⟩
  · simp only [up, Option.map_eq_some_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho
    split_ifs <;> exact ⟨by decide, fun h => absurd h (by decide)⟩
  · have hx2 : x = 2 := by
      simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hx hu
      omega
    subst hx2
    obtain ⟨a, ha, o, ho, -⟩ := hG.pres 2 (by decide) (by decide)
    refine ⟨2 * a, mem_cover_leaves.2 (by rw [show 2 * a / 2 = a by omega]; exact ha), 5, ?_, by decide⟩
    rw [up_owner_even, ho]; rfl
  · simp only [up, cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨e, -, h | h⟩ := hf <;> subst h
    · show Pf.lic ((up G).owner (2 * e.1)) ((up G).owner (2 * e.2 + 1)) = true
      rw [up_owner_even, up_owner_odd]; exact (lic_cross _ _).1
    · show Pf.lic ((up G).owner (2 * e.1 + 1)) ((up G).owner (2 * e.2)) = true
      rw [up_owner_odd, up_owner_even]; exact (lic_cross _ _).2
  · simp [Pf] at he

/-- Coarsening the lift gives back the owners of the cover. -/
theorem coarsen_up_owner {G : Comp} (hG : OneHolder.P.Completes G) {b : Nat}
    (hb : b ∈ (cover G).leaves) :
    (K.coarsen (up G)).owner b = (cover G).owner b := by
  show ((G.owner (b / 2)).map (fun _ => if b % 2 = 0 then 5 else 6)).map cmap = G.owner (b / 2)
  cases ho : G.owner (b / 2) with
  | none => rfl
  | some o =>
    have := coarse_holder (hG.own _ (mem_cover_leaves.1 hb) o ho).1
    subst this
    simp only [Option.map_some, Option.some.injEq]
    split_ifs <;> rfl

/-- **The bipartite split is jointly conservative.** -/
theorem jointConservative : JointConservative K :=
  (jointConservative_iff_lift K).2 fun G hG => ⟨up G, up_completes hG, agree_route_iff.2 fun S T ℓ => by
    rw [ans_congr OneHolder.P (G := K.coarsen (up G)) (H := cover G) rfl
      (fun e he => ⟨coarsen_up_owner hG (cover_edges hG.edges e he).1,
        coarsen_up_owner hG (cover_edges hG.edges e he).2⟩) S T ℓ]
    exact ans_cover OneHolder.P G S T ℓ⟩

/-- **Joint conservativity does not need a relaxed section.** -/
theorem joint_without_relSection : JointConservative K ∧ (RelSection K → False) :=
  ⟨jointConservative, no_relSection⟩

/-! ## The lift must change connections -/

/-- A coarse triangle inside `2`. -/
def Gtri : Comp :=
  ⟨[1, 2, 3], fun a => if a = 1 ∨ a = 2 ∨ a = 3 then some 2 else none, [(1, 2), (2, 3), (3, 1)]⟩

theorem Gtri_completes : OneHolder.P.Completes Gtri :=
  (OneHolder.P.completesB_iff Gtri).1 (by decide)

/-- **No fine completion re-owns the triangle**: no fine completion containing its connections has
coarse owners `2` at their ends (an odd cycle has no 2-colouring into `5`, `6`). -/
theorem no_reowning {H : Comp} (hH : Pf.Completes H) (hE : ∀ e ∈ Gtri.E, e ∈ H.E)
    (hown : ∀ e ∈ Gtri.E, (K.coarsen H).owner e.1 = Gtri.owner e.1 ∧
      (K.coarsen H).owner e.2 = Gtri.owner e.2) : False := by
  have col : ∀ a, (∃ e ∈ Gtri.E, e.1 = a) → H.owner a = some 5 ∨ H.owner a = some 6 := by
    rintro a ⟨e, he, rfl⟩
    have hl := (hH.edges e (hE e he)).1
    have h := (hown e he).1
    have hg : Gtri.owner e.1 = some 2 := by
      simp only [Gtri, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    rw [hg] at h
    cases ho : H.owner e.1 with
    | none =>
      have : (K.coarsen H).owner e.1 = none := by
        show (H.owner e.1).map cmap = none; rw [ho]; rfl
      rw [this] at h; cases h
    | some o =>
      rcases Pf_holder (hH.own _ hl o ho).1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have c1 := col 1 ⟨(1, 2), by decide, rfl⟩
  have c2 := col 2 ⟨(2, 3), by decide, rfl⟩
  have c3 := col 3 ⟨(3, 1), by decide, rfl⟩
  have l12 := hH.lic (1, 2) (hE _ (by decide))
  have l23 := hH.lic (2, 3) (hE _ (by decide))
  have l31 := hH.lic (3, 1) (hE _ (by decide))
  simp only at l12 l23 l31
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;>
    simp only [h1, h2, h3] at l12 l23 l31 <;>
    first
    | exact absurd l12 (by decide)
    | exact absurd l23 (by decide)
    | exact absurd l31 (by decide)

/-- **The triangle is not a coarsened fine completion, even up to isolated leaves.** -/
theorem not_isoLeaf_image :
    ¬ ∃ H, Pf.Completes H ∧ IsoLeafEquiv OneHolder.P (K.coarsen H) Gtri := by
  rintro ⟨H, hH, hE, hown, -⟩
  exact no_reowning hH (fun e he => (hE e).2 he) (fun e he => by
    have := hown e ((hE e).2 he); exact ⟨this.1, this.2⟩)

/-- Yet the triangle has a fine counterpart on every route question (its double cover, a hexagon). -/
theorem triangle_lifts : Agree (routeObs OneHolder.P) (K.coarsen (up Gtri)) Gtri :=
  agree_route_iff.2 fun S T ℓ => by
    rw [ans_congr OneHolder.P (G := K.coarsen (up Gtri)) (H := cover Gtri) rfl
      (fun e he => ⟨coarsen_up_owner Gtri_completes (cover_edges Gtri_completes.edges e he).1,
        coarsen_up_owner Gtri_completes (cover_edges Gtri_completes.edges e he).2⟩) S T ℓ]
    exact ans_cover OneHolder.P Gtri S T ℓ

end Research.A003.Bipartite
