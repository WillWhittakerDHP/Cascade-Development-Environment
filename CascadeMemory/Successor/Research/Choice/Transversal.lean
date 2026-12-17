import Research.B004.OverlapResolution
import Research.A009.Obstruct

/-!
# Choice.Transversal — a choice of tests is sufficient exactly when it breaks every obstruction

Research Lean (not adopted), commission B011, participant formalizer-1, against Cascade 1.0.1.
Built on `Research/B004/OverlapResolution.lean` (verbatim, from commit
6058772269cd821f88d021e4d4301c5e238dc9ac), whose `IsObstruction`, `not_mem_iff_exists_obstruction`,
`PairwiseWitnessed`, `pairwiseWitnessed_iff`, `Tri` are reused here, not re-proved.

Setting: situations `X`, a state `Γ : Set X`, a downward-closed issue `I : Issue X`
(`= Set (Set X)`, the adopted `Inquiry.Resolution.Issue`), tests `t : ι → X → O`, and a choice
`J : Set ι` of tests.  A choice is *sufficient* if each joint cell (the situations of `Γ` that
agree with `x` on every chosen test) resolves `I`.

`Inseparable` (no chosen test separates two points of `Δ`) is A009's
(`Research/A009/Obstruct.lean`).  New notions (the release lacks them): `jointCell`, `Sufficient`, `Breaks`,
`Obstruction` (relative: a nonempty non-resolving subset of `Γ` that `J` cannot split), and the
abbreviation `DownClosed`.  `Obstruction` is *not* B004's `IsObstruction` (which is minimality,
independent of tests); the minimal form below uses B004's.
-/

namespace Choice.Transversal

open Inquiry.Resolution B004.OverlapResolution
open A009.Settle (Inseparable)

section General

variable {X ι O : Type}

/-- Downward closure of an issue (the hypothesis form used in B004). -/
abbrev DownClosed (I : Issue X) : Prop := ∀ s u : Set X, u ⊆ s → s ∈ I → u ∈ I

/-- The joint cell of `x` in `Γ`: the situations of `Γ` agreeing with `x` on every chosen test. -/
def jointCell (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) : Set X :=
  {x' | x' ∈ Γ ∧ ∀ i ∈ J, t i x' = t i x}

/-- The choice `J` is sufficient for `I` on `Γ`: every joint cell of a point of `Γ` resolves `I`. -/
def Sufficient (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, jointCell t J Γ x ∈ I

/-- Test `i` breaks `S`: it takes two different values on `S`. -/
def Breaks (t : ι → X → O) (i : ι) (S : Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, t i x ≠ t i y

/-- An obstruction for `J`: a nonempty, non-resolving subset of `Γ` that `J` cannot split. -/
def Obstruction (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ S : Set X) : Prop :=
  S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I ∧ Inseparable t J S

variable {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem Breaks.mono {i : ι} {S T : Set X} (h : S ⊆ T) (hb : Breaks t i S) : Breaks t i T := by
  obtain ⟨x, hx, y, hy, hne⟩ := hb
  exact ⟨x, h hx, y, h hy, hne⟩

theorem inseparable_iff_not_breaks {S : Set X} :
    Inseparable t J S ↔ ∀ i ∈ J, ¬ Breaks t i S := by
  constructor
  · rintro h i hi ⟨x, hx, y, hy, hne⟩
    exact hne (h i hi x hx y hy)
  · intro h i hi x hx y hy
    by_contra hne
    exact h i hi ⟨x, hx, y, hy, hne⟩

theorem mem_jointCell_self {x : X} (hx : x ∈ Γ) : x ∈ jointCell t J Γ x :=
  ⟨hx, fun _ _ => rfl⟩

theorem jointCell_subset (x : X) : jointCell t J Γ x ⊆ Γ := fun _ h => h.1

theorem jointCell_inseparable (x : X) : Inseparable t J (jointCell t J Γ x) :=
  fun i hi _ hy _ hz => (hy.2 i hi).trans (hz.2 i hi).symm

theorem subset_jointCell_of_inseparable {S : Set X} {x : X} (hS : S ⊆ Γ) (hx : x ∈ S)
    (h : Inseparable t J S) : S ⊆ jointCell t J Γ x :=
  fun y hy => ⟨hS hy, fun i hi => h i hi y hy x hx⟩

/-- The joint cell is the fibre of the joint outcome map `y ↦ (i ↦ t i y)` (on `J`) through `x`,
cut down to `Γ`: the bridge to B004's outcome-cell form. -/
theorem jointCell_eq_preimage (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) :
    jointCell t J Γ x = Γ ∩ (fun y (i : J) => t i y) ⁻¹' {fun i : J => t i x} := by
  ext y
  simp only [jointCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff, Subtype.forall]

/-- **1a.** Sufficient iff there is no obstruction (no finiteness). -/
theorem sufficient_iff_no_obstruction (hI : DownClosed I) :
    Sufficient I t J Γ ↔ ∀ S, ¬ Obstruction I t J Γ S := by
  constructor
  · rintro h S ⟨hSΓ, ⟨x, hx⟩, hSI, hins⟩
    exact hSI (hI _ S (subset_jointCell_of_inseparable hSΓ hx hins) (h x (hSΓ hx)))
  · intro h x hx
    by_contra hc
    exact h _ ⟨jointCell_subset x, ⟨x, mem_jointCell_self hx⟩, hc, jointCell_inseparable x⟩

/-- **1.** A choice of tests is sufficient iff it breaks every nonempty non-resolving subset of `Γ`
(no finiteness; only the `→` direction uses downward closure). -/
theorem sufficient_iff_hits (hI : DownClosed I) :
    Sufficient I t J Γ ↔ ∀ S ⊆ Γ, S.Nonempty → S ∉ I → ∃ i ∈ J, Breaks t i S := by
  rw [sufficient_iff_no_obstruction hI]
  constructor
  · intro h S hSΓ hne hSI
    by_contra hc
    push_neg at hc
    exact h S ⟨hSΓ, hne, hSI, inseparable_iff_not_breaks.2 hc⟩
  · rintro h S ⟨hSΓ, hne, hSI, hins⟩
    obtain ⟨i, hi, hb⟩ := h S hSΓ hne hSI
    exact inseparable_iff_not_breaks.1 hins i hi hb

/-- **1, corollary.** Sufficiency is upward closed in the choice of tests. -/
theorem sufficient_mono (hI : DownClosed I) {J' : Set ι} (hJ : J ⊆ J')
    (h : Sufficient I t J Γ) : Sufficient I t J' Γ := by
  rw [sufficient_iff_hits hI] at h ⊢
  intro S hSΓ hne hSI
  obtain ⟨i, hi, hb⟩ := h S hSΓ hne hSI
  exact ⟨i, hJ hi, hb⟩

/-- **1, relative form.** Adding tests `B` to `A` is sufficient iff `B` breaks every obstruction
left by `A`. -/
theorem sufficient_union_iff (hI : DownClosed I) {A B : Set ι} :
    Sufficient I t (A ∪ B) Γ ↔ ∀ S, Obstruction I t A Γ S → ∃ i ∈ B, Breaks t i S := by
  rw [sufficient_iff_hits hI]
  constructor
  · rintro h S ⟨hSΓ, hne, hSI, hins⟩
    obtain ⟨i, hi, hb⟩ := h S hSΓ hne hSI
    rcases hi with hiA | hiB
    · exact absurd hb (inseparable_iff_not_breaks.1 hins i hiA)
    · exact ⟨i, hiB, hb⟩
  · intro h S hSΓ hne hSI
    by_cases hA : ∃ i ∈ A, Breaks t i S
    · obtain ⟨i, hi, hb⟩ := hA
      exact ⟨i, Or.inl hi, hb⟩
    · push_neg at hA
      obtain ⟨i, hi, hb⟩ := h S ⟨hSΓ, hne, hSI, inseparable_iff_not_breaks.2 hA⟩
      exact ⟨i, Or.inr hi, hb⟩

/-- `sufficient_iff_hits` is the relative form at `A = ∅`. -/
theorem sufficient_iff_hits' (hI : DownClosed I) :
    Sufficient I t J Γ ↔ ∀ S, Obstruction I t ∅ Γ S → ∃ i ∈ J, Breaks t i S := by
  rw [← sufficient_union_iff hI, Set.empty_union]

/-- Bridge to the outcome-cell form (no downward closure needed): given `∅ ∈ I`, sufficiency is "every fibre of the joint
outcome map, cut to `Γ`, resolves". -/
theorem sufficient_iff_cells (h0 : (∅ : Set X) ∈ I) :
    Sufficient I t J Γ ↔ ∀ c : J → O, Γ ∩ (fun y (i : J) => t i y) ⁻¹' {c} ∈ I := by
  constructor
  · intro h c
    rcases (Γ ∩ (fun y (i : J) => t i y) ⁻¹' {c}).eq_empty_or_nonempty with he | ⟨y, hyΓ, hyc⟩
    · rw [he]; exact h0
    · have hc : c = fun i : J => t i y := (Set.mem_singleton_iff.1 hyc).symm
      rw [hc, ← jointCell_eq_preimage]
      exact h y hyΓ
  · intro h x _
    rw [jointCell_eq_preimage]
    exact h _

/-- **2, via B004's outcome-cell theorem** (`outcome_cells_resolve_iff`): over finitely many
situations, with `∅ ∈ I`, sufficient iff no minimal obstruction inside `Γ` lies in one joint
outcome fibre. -/
theorem sufficient_iff_no_minimal_obstruction_in_cell [Finite X] (hI : DownClosed I)
    (h0 : (∅ : Set X) ∈ I) :
    Sufficient I t J Γ ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ c : J → O, ∀ w ∈ S, (fun (i : J) => t i w) = c := by
  rw [sufficient_iff_cells h0]
  exact outcome_cells_resolve_iff hI (fun y (i : J) => t i y) Γ

/-- **2.** Minimal obstructions (B004's `IsObstruction`: non-resolving, every proper subset
resolves) suffice, over finitely many situations and with `∅ ∈ I`. Derived from B004's
`not_mem_iff_exists_obstruction`. -/
theorem sufficient_iff_hits_minimal [Finite X] (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I) :
    Sufficient I t J Γ ↔ ∀ S ⊆ Γ, IsObstruction I S → ∃ i ∈ J, Breaks t i S := by
  rw [sufficient_iff_hits hI]
  constructor
  · intro h S hSΓ hS
    refine h S hSΓ ?_ hS.1
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact absurd h0 hS.1
    · exact hne
  · intro h S hSΓ _ hSI
    obtain ⟨S₀, hS₀S, hob⟩ := (not_mem_iff_exists_obstruction hI (Set.toFinite S)).1 hSI
    obtain ⟨i, hi, hb⟩ := h S₀ (hS₀S.trans hSΓ) hob
    exact ⟨i, hi, hb.mono hS₀S⟩

/-- **2, the pair form in general.** If `I` is pairwise witnessed (B004: a state all of whose
pairs resolve, resolves), a choice is sufficient iff it separates every pair of `Γ` that does not
resolve.  No finiteness. -/
theorem sufficient_iff_separates_pairs (hI : DownClosed I) (hP : PairwiseWitnessed I) :
    Sufficient I t J Γ ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set X) ∉ I → ∃ i ∈ J, t i x ≠ t i y := by
  rw [sufficient_iff_hits hI]
  constructor
  · intro h x hx y hy hxy
    obtain ⟨i, hi, a, ha, b, hb, hab⟩ :=
      h {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) ⟨x, Or.inl rfl⟩ hxy
    refine ⟨i, hi, fun he => hab ?_⟩
    have key : ∀ z ∈ ({x, y} : Set X), t i z = t i x := by
      rintro z (rfl | rfl)
      · rfl
      · exact he.symm
    exact (key a ha).trans (key b hb).symm
  · intro h S hSΓ _ hSI
    have : ∃ x ∈ S, ∃ y ∈ S, ({x, y} : Set X) ∉ I := by
      by_contra hc
      push_neg at hc
      exact hSI (hP S hc)
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    obtain ⟨i, hi, hne'⟩ := h x (hSΓ hx) y (hSΓ hy) hxy
    exact ⟨i, hi, x, hx, y, hy, hne'⟩

/-- **3, finite form via B004's `pairwiseWitnessed_iff`.** If `∅ ∈ I` and every minimal
obstruction has at most two elements, the pair form holds. -/
theorem sufficient_iff_separates_pairs_of_small_obstructions [Finite X] (hI : DownClosed I)
    (h0 : (∅ : Set X) ∈ I) (hS : ∀ S, IsObstruction I S → S.ncard ≤ 2) :
    Sufficient I t J Γ ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set X) ∉ I → ∃ i ∈ J, t i x ≠ t i y :=
  sufficient_iff_separates_pairs hI (pairwiseWitnessed_iff.2 ⟨h0, hS⟩)

/-- **3, function-valued relations.** For the partition issue of `q` (= `mentionSome` of the graph
`q m = a`), a choice is sufficient iff it separates every pair of `Γ` with different answers. -/
theorem sufficient_partIssue_iff {A : Type} [Nonempty A] (q : X → A) :
    Sufficient (partIssue q) t J Γ ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, q x ≠ q y → ∃ i ∈ J, t i x ≠ t i y := by
  rw [sufficient_iff_separates_pairs (I := partIssue q) (mentionSome_down (fun m a => q m = a))
    (partIssue_pairwiseWitnessed q)]
  have hp : ∀ x y, ({x, y} : Set X) ∈ partIssue q ↔ q x = q y := fun x y => by
    rw [← mentionSome_graph, pair_mem_mentionSome_iff]
    constructor
    · rintro ⟨b, h1, h2⟩; exact h1.trans h2.symm
    · intro h; exact ⟨q y, h, rfl⟩
  simp only [hp]

end General

/-! ## Boundary cases -/

section Boundary

/-- Finiteness is needed in **2**: on `ℕ` with `I` = finite sets, there are no minimal obstructions
at all (B004's `finiteSets_no_obstruction`), so the empty choice hits them all vacuously, yet it is
not sufficient on `univ`. -/
theorem hits_minimal_needs_finite :
    DownClosed ({s : Set ℕ | s.Finite} : Issue ℕ) ∧ (∅ : Set ℕ) ∈ ({s : Set ℕ | s.Finite} : Issue ℕ) ∧
    (∀ S ⊆ (Set.univ : Set ℕ), IsObstruction {s : Set ℕ | s.Finite} S →
        ∃ i ∈ (∅ : Set Unit), Breaks (fun (_ : Unit) (_ : ℕ) => ()) i S) ∧
    ¬ Sufficient {s : Set ℕ | s.Finite} (fun (_ : Unit) (_ : ℕ) => ()) ∅ Set.univ := by
  obtain ⟨hd, hu, hno⟩ := finiteSets_no_obstruction
  refine ⟨hd, Set.finite_empty, fun S _ hS => absurd ⟨S, hS⟩ hno, fun h => hu ?_⟩
  have h1 : (jointCell (fun (_ : Unit) (_ : ℕ) => ()) ∅ Set.univ 0).Finite := h 0 trivial
  exact h1.subset fun y _ => ⟨trivial, fun i hi => hi.elim⟩

/-- `∅ ∈ I` is needed in **2**: for the empty issue and empty `Γ`, the (vacuously) sufficient
empty choice fails to break the minimal obstruction `∅`. -/
theorem hits_minimal_needs_empty_mem :
    DownClosed (∅ : Issue Unit) ∧ Sufficient (∅ : Issue Unit) (fun (_ : Unit) (_ : Unit) => ()) ∅ ∅ ∧
    ¬ (∀ S ⊆ (∅ : Set Unit), IsObstruction (∅ : Issue Unit) S →
        ∃ i ∈ (∅ : Set Unit), Breaks (fun (_ : Unit) (_ : Unit) => ()) i S) := by
  refine ⟨fun _ _ _ h => h.elim, fun _ hx => hx.elim, fun h => ?_⟩
  obtain ⟨i, hi, -⟩ := h ∅ subset_rfl
    ⟨Set.notMem_empty _, fun T hT => absurd (Set.empty_subset T) hT.2⟩
  exact hi

end Boundary

/-! ## 4. The triangle: pairwise separation is not the criterion for relations -/

section Triangle

/-- One test splitting off the point `0`. -/
def split0 : Unit → Fin 3 → Bool := fun _ x => decide (x = 0)

/-- With no tests at all, every pair of situations that fails to resolve `mentionSome Tri` is
separated (vacuously: every pair resolves, B004's `Tri_pairs`). -/
theorem Tri_empty_separates_unresolved_pairs :
    ∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
      ({x, y} : Set (Fin 3)) ∉ mentionSome Tri → ∃ i ∈ (∅ : Set Unit), split0 i x ≠ split0 i y :=
  fun x _ y _ h => absurd (Tri_pairs x y) h

/-- ... yet the empty choice is not sufficient (its only cell is `univ`, B004's `Tri_univ_not_mem`). -/
theorem Tri_empty_not_sufficient : ¬ Sufficient (mentionSome Tri) split0 ∅ Set.univ := by
  intro h
  apply Tri_univ_not_mem
  refine mentionSome_down Tri _ _ ?_ (h 0 trivial)
  intro y _
  exact ⟨trivial, fun i hi => hi.elim⟩

/-- The single splitting test is sufficient (cells `{0}` and `{1,2}`). -/
theorem Tri_split_sufficient : Sufficient (mentionSome Tri) split0 Set.univ Set.univ := by
  intro x _
  have key : ∀ x : Fin 3, ∃ b, ∀ w : Fin 3, decide (w = 0) = decide (x = 0) → Tri w b := by
    decide
  obtain ⟨b, hb⟩ := key x
  exact ⟨b, fun w hw => hb w (hw.2 () trivial)⟩

/-- **4.** For relations, "separates every unresolved pair" does not imply sufficiency. -/
theorem pair_separation_not_sufficient :
    ∃ (I : Issue (Fin 3)) (t : Unit → Fin 3 → Bool) (J : Set Unit),
      DownClosed I ∧
      (∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
        ({x, y} : Set (Fin 3)) ∉ I → ∃ i ∈ J, t i x ≠ t i y) ∧
      ¬ Sufficient I t J Set.univ :=
  ⟨_, split0, ∅, mentionSome_down Tri, Tri_empty_separates_unresolved_pairs,
    Tri_empty_not_sufficient⟩

/-- The same through the general theorem: the triangle's obstruction `univ` is unbroken by `∅`.
(An alternative proof of `Tri_empty_not_sufficient`, kept as an example.) -/
example : ¬ Sufficient (mentionSome Tri) split0 ∅ Set.univ := by
  rw [sufficient_iff_hits (mentionSome_down Tri)]
  intro h
  obtain ⟨i, hi, -⟩ := h Set.univ subset_rfl Set.univ_nonempty Tri_univ_not_mem
  exact hi

end Triangle

end Choice.Transversal
