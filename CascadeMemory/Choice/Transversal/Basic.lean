import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# A choice of tests is sufficient exactly when it breaks every obstruction

Setting: situations `X`, a state `Γ : Set X`, a downward-closed issue `I : Issue X`
(`= Set (Set X)`), tests `t : ι → X → O`, and a choice
`J : Set ι` of tests.  A choice is *sufficient* if each joint cell (the situations of `Γ` that
agree with `x` on every chosen test) resolves `I`.

`Inseparable t J Δ` says that no chosen test separates two points of `Δ`.  An `Obstruction` is relative to a choice: a
nonempty non-resolving subset of `Γ` that `J` cannot split.  For `I = mentionSome R` it is a part of `Γ` with
`Settling.Obstructions.AccessWitness.IsAObstruction` (`obstruction_mentionSome_iff`).  It is *not* `IsObstruction`,
which is minimality of non-resolution, independent of tests; the forms with minimal obstructions below use the latter.

For a downward-closed `I` a choice is sufficient iff it breaks every nonempty non-resolving part of `Γ`
(`sufficient_iff_hits`), with no finiteness.  To extend a choice `A` it is enough to break the members of any class of
non-resolving parts that contains a part of every obstruction left by `A` (`sufficient_union_iff_of_cofinal`).  If every
non-resolving part of `Γ` contains a minimal obstruction (`ObsComplete`; always so for finite `Γ`), and `∅ ∈ I`,
breaking the minimal obstructions is enough (`sufficient_union_iff_isObstruction`, `sufficient_iff_hits_minimal`);
neither condition can be dropped (`hits_minimal_needs_finite`, `hits_minimal_needs_empty_mem`).  If `I` is pairwise
witnessed, separating the unresolved pairs is enough (`sufficient_iff_separates_pairs`); in general it is not
(`pair_separation_not_sufficient`).

One choice suffices whenever another does, possibly of other tests, for every downward-closed issue, exactly when
agreement on it implies agreement on the other (`forall_sufficient_imp_iff`).  Two choices suffice for the same
downward-closed issues exactly when they agree on the same pairs (`forall_sufficient_iff_iff`), and then for the same
issues of any kind (`sufficient_congr`).
-/

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Settling (Inseparable)

section General

variable {X ι O : Type}

/-- The joint cell of `x` in `Γ`: the situations of `Γ` agreeing with `x` on every chosen test. -/
def jointCell (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) : Set X :=
  {x' | x' ∈ Γ ∧ ∀ i ∈ J, t i x' = t i x}

/-- The choice `J` is sufficient for `I` on `Γ`: every joint cell of a point of `Γ` resolves `I`. -/
def Sufficient (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, jointCell t J Γ x ∈ I

/-- Test `i` breaks `S`: it takes two different values on `S`. -/
def Breaks (t : ι → X → O) (i : ι) (S : Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, t i x ≠ t i y

/-- An obstruction for `J`: a nonempty, non-resolving subset of `Γ` that `J` cannot split.  At `I = mentionSome R` this
is `S ⊆ Γ` with `Settling.Obstructions.AccessWitness.IsAObstruction R t J S` (`obstruction_mentionSome_iff`). -/
def Obstruction (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ S : Set X) : Prop :=
  S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I ∧ Inseparable t J S

theorem obstruction_mentionSome_iff {Y : Type} {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {Γ S : Set X} :
    Obstruction (mentionSome R) t J Γ S ↔
      S ⊆ Γ ∧ Settling.Obstructions.AccessWitness.IsAObstruction R t J S :=
  and_congr_right fun _ => and_congr_right fun _ => and_comm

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

theorem jointCell_eq_preimage (t : ι → X → O) (J : Set ι) (Γ : Set X) (x : X) :
    jointCell t J Γ x = Γ ∩ (fun y (i : J) => t i y) ⁻¹' {fun i : J => t i x} := by
  ext y
  simp only [jointCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff, Subtype.forall]

theorem sufficient_iff_no_obstruction (hI : IsLowerSet I) :
    Sufficient I t J Γ ↔ ∀ S, ¬ Obstruction I t J Γ S := by
  constructor
  · rintro h S ⟨hSΓ, ⟨x, hx⟩, hSI, hins⟩
    exact hSI (hI (subset_jointCell_of_inseparable hSΓ hx hins) (h x (hSΓ hx)))
  · intro h x hx
    by_contra hc
    exact h _ ⟨jointCell_subset x, ⟨x, mem_jointCell_self hx⟩, hc, jointCell_inseparable x⟩

theorem sufficient_iff_hits (hI : IsLowerSet I) :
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

theorem sufficient_mono (hI : IsLowerSet I) {J' : Set ι} (hJ : J ⊆ J')
    (h : Sufficient I t J Γ) : Sufficient I t J' Γ := by
  rw [sufficient_iff_hits hI] at h ⊢
  intro S hSΓ hne hSI
  obtain ⟨i, hi, hb⟩ := h S hSΓ hne hSI
  exact ⟨i, hJ hi, hb⟩

theorem sufficient_union_iff (hI : IsLowerSet I) {A B : Set ι} :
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

theorem sufficient_iff_hits' (hI : IsLowerSet I) :
    Sufficient I t J Γ ↔ ∀ S, Obstruction I t ∅ Γ S → ∃ i ∈ J, Breaks t i S := by
  rw [← sufficient_union_iff hI, Set.empty_union]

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

theorem sufficient_iff_no_minimal_obstruction_in_cell [Finite X] (hI : IsLowerSet I)
    (h0 : (∅ : Set X) ∈ I) :
    Sufficient I t J Γ ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ c : J → O, ∀ w ∈ S, (fun (i : J) => t i w) = c := by
  rw [sufficient_iff_cells h0]
  exact outcome_cells_resolve_iff (fun _ _ h => hI h) (fun y (i : J) => t i y) Γ

theorem sufficient_union_iff_of_cofinal {A B : Set ι} {C : Set (Set X)} (hI : IsLowerSet I)
    (hC : ∀ T ∈ C, T ⊆ Γ → T.Nonempty ∧ T ∉ I) (h : ∀ S, Obstruction I t A Γ S → ∃ T ∈ C, T ⊆ S) :
    Sufficient I t (A ∪ B) Γ ↔ ∀ T ∈ C, T ⊆ Γ → Inseparable t A T → ∃ i ∈ B, Breaks t i T := by
  rw [sufficient_union_iff hI]
  refine ⟨fun hs T hT hΓ hA => hs T ⟨hΓ, (hC T hT hΓ).1, (hC T hT hΓ).2, hA⟩, ?_⟩
  rintro hs S ⟨hS, hne, hSI, hA⟩
  obtain ⟨T, hT, hTS⟩ := h S ⟨hS, hne, hSI, hA⟩
  exact (hs T hT (hTS.trans hS) fun i hi x hx y hy => hA i hi x (hTS hx) y (hTS hy)).imp
    fun i hi => ⟨hi.1, hi.2.mono hTS⟩

theorem sufficient_union_iff_isObstruction {A B : Set ι} (hI : IsLowerSet I) (h0 : (∅ : Set X) ∈ I)
    (hc : ObsComplete I Γ) : Sufficient I t (A ∪ B) Γ ↔
      ∀ S ⊆ Γ, IsObstruction I S → Inseparable t A S → ∃ i ∈ B, Breaks t i S :=
  (sufficient_union_iff_of_cofinal (C := {S | IsObstruction I S}) hI
    (fun _ hT _ => ⟨Set.nonempty_iff_ne_empty.2 fun e => hT.1 (e ▸ h0), hT.1⟩)
    fun S ⟨hS, _, hSI, _⟩ => let ⟨T, h, hT⟩ := hc S hS hSI; ⟨T, hT, h⟩).trans
    ⟨fun h S hS ho => h S ho hS, fun h S ho hS => h S hS ho⟩

theorem sufficient_iff_hits_minimal (hI : IsLowerSet I) (h0 : (∅ : Set X) ∈ I) (hc : ObsComplete I Γ) :
    Sufficient I t J Γ ↔ ∀ S ⊆ Γ, IsObstruction I S → ∃ i ∈ J, Breaks t i S := by
  simpa [Settling.Inseparable] using sufficient_union_iff_isObstruction (t := t) (A := ∅) (B := J) hI h0 hc

theorem sufficient_iff_separates_pairs (hI : IsLowerSet I) (hP : PairwiseWitnessed I) :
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

/-! ### Comparing two choices -/

section Compare

variable {κ P : Type} {u : κ → X → P} {K : Set κ}

theorem forall_sufficient_imp_iff :
    (∀ I : Issue X, IsLowerSet I → Sufficient I t J Γ → Sufficient I u K Γ) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ k ∈ K, u k x = u k y) → ∀ i ∈ J, t i x = t i y := by
  refine ⟨fun h x hx y hy hxy => ?_, fun h I hI hs x hx =>
    hI (a := jointCell t J Γ x) (fun y hy => ⟨hy.1, h y hy.1 x hx hy.2⟩) (hs x hx)⟩
  exact h {S | ∀ a ∈ S, ∀ b ∈ S, ∀ i ∈ J, t i a = t i b}
    (fun _ _ hu hs a ha b hb => hs a (hu ha) b (hu hb))
    (fun z _ a ha b hb i hi => (ha.2 i hi).trans (hb.2 i hi).symm)
    x hx x (mem_jointCell_self hx) y ⟨hy, fun k hk => (hxy k hk).symm⟩

theorem sufficient_congr (h : ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ i ∈ J, t i x = t i y) ↔ ∀ k ∈ K, u k x = u k y) :
    Sufficient I t J Γ ↔ Sufficient I u K Γ :=
  forall₂_congr fun x hx => by
    rw [show jointCell t J Γ x = jointCell u K Γ x from Set.ext fun y => and_congr_right fun hy => h y hy x hx]

theorem forall_sufficient_iff_iff :
    (∀ I : Issue X, IsLowerSet I → (Sufficient I t J Γ ↔ Sufficient I u K Γ)) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ i ∈ J, t i x = t i y) ↔ ∀ k ∈ K, u k x = u k y :=
  ⟨fun h x hx y hy => ⟨forall_sufficient_imp_iff.1 (fun I hI => (h I hI).2) x hx y hy,
    forall_sufficient_imp_iff.1 (fun I hI => (h I hI).1) x hx y hy⟩, fun h _ _ => sufficient_congr h⟩

end Compare

end General

/-! ## Boundary cases -/

section Boundary

theorem hits_minimal_needs_finite :
    IsLowerSet ({s : Set ℕ | s.Finite} : Issue ℕ) ∧ (∅ : Set ℕ) ∈ ({s : Set ℕ | s.Finite} : Issue ℕ) ∧
    (∀ S ⊆ (Set.univ : Set ℕ), IsObstruction {s : Set ℕ | s.Finite} S →
        ∃ i ∈ (∅ : Set Unit), Breaks (fun (_ : Unit) (_ : ℕ) => ()) i S) ∧
    ¬ Sufficient {s : Set ℕ | s.Finite} (fun (_ : Unit) (_ : ℕ) => ()) ∅ Set.univ := by
  obtain ⟨hd, hu, hno⟩ := finiteSets_no_obstruction
  refine ⟨hd, Set.finite_empty, fun S _ hS => absurd ⟨S, hS⟩ hno, fun h => hu ?_⟩
  have h1 : (jointCell (fun (_ : Unit) (_ : ℕ) => ()) ∅ Set.univ 0).Finite := h 0 trivial
  exact h1.subset fun y _ => ⟨trivial, fun i hi => hi.elim⟩

theorem hits_minimal_needs_empty_mem :
    IsLowerSet (∅ : Issue Unit) ∧ Sufficient (∅ : Issue Unit) (fun (_ : Unit) (_ : Unit) => ()) ∅ ∅ ∧
    ¬ (∀ S ⊆ (∅ : Set Unit), IsObstruction (∅ : Issue Unit) S →
        ∃ i ∈ (∅ : Set Unit), Breaks (fun (_ : Unit) (_ : Unit) => ()) i S) := by
  refine ⟨fun _ _ _ h => h.elim, fun _ hx => hx.elim, fun h => ?_⟩
  obtain ⟨i, hi, -⟩ := h ∅ subset_rfl
    ⟨Set.notMem_empty _, fun T hT => absurd (Set.empty_subset T) hT.2⟩
  exact hi

end Boundary

/-! ## The triangle: pairwise separation is not the criterion for relations -/

section Triangle

/-- One test splitting off the point `0`. -/
def split0 : Unit → Fin 3 → Bool := fun _ x => decide (x = 0)

theorem Tri_empty_separates_unresolved_pairs :
    ∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
      ({x, y} : Set (Fin 3)) ∉ mentionSome Tri → ∃ i ∈ (∅ : Set Unit), split0 i x ≠ split0 i y :=
  fun x _ y _ h => absurd (Tri_pairs x y) h

theorem Tri_empty_not_sufficient : ¬ Sufficient (mentionSome Tri) split0 ∅ Set.univ := by
  intro h
  apply Tri_univ_not_mem
  refine mentionSome_down Tri _ _ ?_ (h 0 trivial)
  intro y _
  exact ⟨trivial, fun i hi => hi.elim⟩

theorem Tri_split_sufficient : Sufficient (mentionSome Tri) split0 Set.univ Set.univ := by
  intro x _
  have key : ∀ x : Fin 3, ∃ b, ∀ w : Fin 3, decide (w = 0) = decide (x = 0) → Tri w b := by
    decide
  obtain ⟨b, hb⟩ := key x
  exact ⟨b, fun w hw => hb w (hw.2 () trivial)⟩

theorem pair_separation_not_sufficient :
    ∃ (I : Issue (Fin 3)) (t : Unit → Fin 3 → Bool) (J : Set Unit),
      IsLowerSet I ∧
      (∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
        ({x, y} : Set (Fin 3)) ∉ I → ∃ i ∈ J, t i x ≠ t i y) ∧
      ¬ Sufficient I t J Set.univ :=
  ⟨_, split0, ∅, mentionSome_down Tri, Tri_empty_separates_unresolved_pairs,
    Tri_empty_not_sufficient⟩

/-- `Tri_empty_not_sufficient` from `sufficient_iff_hits`: the empty choice does not break the obstruction `univ`. -/
example : ¬ Sufficient (mentionSome Tri) split0 ∅ Set.univ := by
  rw [sufficient_iff_hits (mentionSome_down Tri)]
  intro h
  obtain ⟨i, hi, -⟩ := h Set.univ subset_rfl Set.univ_nonempty Tri_univ_not_mem
  exact hi

end Triangle

end Cascade.Choice.Transversal
