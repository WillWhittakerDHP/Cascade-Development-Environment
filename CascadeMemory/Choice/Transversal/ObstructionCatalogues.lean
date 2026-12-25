import CascadeMemory.Choice.Transversal.MinimalObstructions
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# Sufficient choices read off the minimal non-resolving states

One cell of a downward-closed issue resolves exactly when every non-resolving part of it has a point off the cell
(`cell_mem_iff`); no finiteness is needed.

If `∅ ∈ I`, the obstructions relative to a choice `A` that are minimal are the minimal non-resolving parts that `A` does
not separate (`minimal_obstruction_iff`), so `sufficient_union_iff_minimal` and `sufficient_union_iff_isObstruction` ask
for the same sets to be broken.
With finite access and a response available, `BoundaryWitnesses.exists_settleable_iff_sufficient` turns these into
criteria for some allowance to settle with the added tests.

Over finitely many situations, "every cell of the joint outcome resolves" is equivalent to "every obstruction is
broken" exactly when the empty state resolves or some joint outcome exists (`cells_iff_hits_minimal_iff`); each test
has its own type of outcomes, so one test without outcomes already rules out a joint outcome.  The equivalence fails
for one test with no outcomes at all on an empty set of situations and the empty issue: there are no cells, while
the empty state is an unbroken obstruction (`cells_iff_hits_minimal_needs_outcome`).

For a mention-some demand with a response available, a sufficient choice is excluded by the catalogue of obstructions
with the premise that a test is constant on the obstruction (`constantExcludes_of_sufficient`), with no further
hypothesis.  For an obstruction-complete state, finite or not, the excluded choices are exactly the sufficient ones
(`constantExcludes_iff_sufficient`), and the supports within `C` are the inclusion-minimal sufficient subsets of `C`
(`constantSupport_iff`).  A single-valued demand makes every state obstruction-complete
(`Support.Resolution.ObstructionCatalogue.graph_obsComplete`); with coordinates as tests this is
`Support.Resolution.Limits.ObstructionCatalogue.agreeExcludes_iff_determines`.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Settling (Inseparable)

variable {X ι O : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem cell_mem_iff {I : Issue X} (hI : IsLowerSet I) (G : Set X) (c : ι → O) :
    G ∩ {x | ∀ i ∈ J, t i x = c i} ∈ I ↔ ∀ S ⊆ G, S ∉ I → ∃ x ∈ S, ∃ i ∈ J, t i x ≠ c i := by
  refine ⟨fun h S hS hn => ?_, fun h => by_contra fun hn => ?_⟩
  · by_contra hc
    push Not at hc
    exact hn (hI (a := G ∩ {x | ∀ i ∈ J, t i x = c i}) (fun x hx => ⟨hS hx, hc x hx⟩) h)
  · obtain ⟨x, hx, i, hi, hne⟩ := h _ Set.inter_subset_left hn
    exact hne (hx.2 i hi)

theorem minimal_obstruction_iff {I : Issue X} {A : Set ι} {S : Set X} (h0 : (∅ : Set X) ∈ I) :
    Minimal (Obstruction I t A Γ) S ↔ S ⊆ Γ ∧ IsObstruction I S ∧ Inseparable t A S := by
  constructor
  · rintro ⟨⟨hS, -, hSI, hA⟩, hmin⟩
    refine ⟨hS, ⟨hSI, fun T hT => by_contra fun hTI => hT.2 (hmin ⟨hT.1.trans hS, ?_, hTI,
      fun i hi x hx y hy => hA i hi x (hT.1 hx) y (hT.1 hy)⟩ hT.1)⟩, hA⟩
    exact Set.nonempty_iff_ne_empty.2 fun e => hTI (e ▸ h0)
  · rintro ⟨hS, hob, hA⟩
    refine ⟨⟨hS, Set.nonempty_iff_ne_empty.2 fun e => hob.1 (e ▸ h0), hob.1, hA⟩, fun T hT hTS => ?_⟩
    by_contra hST
    exact hT.2.2.1 (hob.2 T (HasSubset.Subset.ssubset_of_not_subset hTS hST))

theorem cells_iff_hits_minimal_iff {O : ι → Type} [Finite X] {I : Issue X} (hI : IsLowerSet I)
    (o : (i : ι) → X → O i) (Γ : Set X) :
    ((∀ c, Γ ∩ (fun w i => o i w) ⁻¹' {c} ∈ I) ↔
        ∀ S ⊆ Γ, IsObstruction I S → ∃ i, ∃ x ∈ S, ∃ y ∈ S, o i x ≠ o i y) ↔
      (∅ : Set X) ∈ I ∨ Nonempty ((i : ι) → O i) := by
  by_cases h0 : (∅ : Set X) ∈ I
  · simp only [h0, true_or, iff_true]
    refine ⟨fun h S hS hob => ?_, fun h c => by_contra fun hn => ?_⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun e : S = ∅ => hob.1 (e ▸ h0)
      by_contra hc
      push Not at hc
      refine hob.1 (hI ?_ (h fun i => o i x))
      exact fun y hy => ⟨hS hy, funext fun i => hc i y hy x hx⟩
    · obtain ⟨T, hT, hob⟩ := exists_obstruction_of_not_mem (Set.toFinite _) hn
      obtain ⟨i, x, hx, y, hy, hne⟩ := h T (hT.trans Set.inter_subset_left) hob
      exact hne ((congrFun (hT hx).2 i).trans (congrFun (hT hy).2 i).symm)
  · have hno : ∀ s, s ∉ I := fun s hs => h0 (hI (Set.empty_subset s) hs)
    have hob : IsObstruction I ∅ := ⟨h0, fun T hT => absurd (Set.empty_subset T) hT.2⟩
    have hR : ¬ ∀ S ⊆ Γ, IsObstruction I S → ∃ i, ∃ x ∈ S, ∃ y ∈ S, o i x ≠ o i y := fun h => by
      obtain ⟨i, x, hx, -⟩ := h ∅ (Set.empty_subset _) hob
      exact hx
    have hL : (∀ c, Γ ∩ (fun w i => o i w) ⁻¹' {c} ∈ I) ↔ IsEmpty ((i : ι) → O i) :=
      ⟨fun h => ⟨fun c => hno _ (h c)⟩, fun h c => h.elim c⟩
    rw [hL, or_iff_right h0, ← not_isEmpty_iff]
    exact ⟨fun h hE => hR (h.1 hE), fun h => ⟨fun hE => (h hE).elim, fun hr => (hR hr).elim⟩⟩

theorem cells_iff_hits_minimal_needs_outcome :
    ¬ ((∀ c, (Set.univ : Set Empty) ∩ (fun w (i : Unit) => (fun (_ : Unit) (e : Empty) => e) i w) ⁻¹' {c} ∈
          (∅ : Issue Empty)) ↔
        ∀ S ⊆ (Set.univ : Set Empty), IsObstruction (∅ : Issue Empty) S →
          ∃ i, ∃ x ∈ S, ∃ y ∈ S, (fun (_ : Unit) (e : Empty) => e) i x ≠ (fun (_ : Unit) (e : Empty) => e) i y) := by
  rw [cells_iff_hits_minimal_iff (fun _ _ _ h => h)]
  rintro (h | h)
  exacts [h, h.elim fun c => (c ()).elim]

theorem constantExcludes_of_sufficient {Y : Type} [Nonempty Y] {R : X → Y → Prop}
    (h : Sufficient (mentionSome R) t J Γ) :
    Support.Excludes (Obs (mentionSome R) Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ J := by
  rw [Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  rw [sufficient_iff_no_obstruction (mentionSome_down R)] at h
  rintro S ⟨⟨hS, hob⟩, hJ⟩
  refine h S ⟨hS, Set.nonempty_iff_ne_empty.2 ?_, hob.1, hJ⟩
  rintro rfl
  exact hob.1 (Settling.Obstructions.AccessWitness.empty_mem_mentionSome R)

theorem constantExcludes_iff_sufficient {Y : Type} [Nonempty Y] {R : X → Y → Prop}
    (hc : ObsComplete (mentionSome R) Γ) :
    Support.Excludes (Obs (mentionSome R) Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ J ↔
      Sufficient (mentionSome R) t J Γ := by
  refine ⟨fun h => ?_, constantExcludes_of_sufficient⟩
  rw [Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem] at h
  rw [sufficient_iff_no_obstruction (mentionSome_down R)]
  rintro S ⟨hS, -, hSI, hJ⟩
  obtain ⟨T, hT, hob⟩ := hc S hS hSI
  exact h T ⟨⟨hT.trans hS, hob⟩, fun i hi x hx y hy => hJ i hi x (hT hx) y (hT hy)⟩

theorem constantSupport_iff {Y : Type} [Nonempty Y] {R : X → Y → Prop} (hc : ObsComplete (mentionSome R) Γ)
    (C S : Set ι) :
    Support.IsSupport (Obs (mentionSome R) Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ Sufficient (mentionSome R) t S Γ ∧ ∀ T, T ⊂ S → ¬ Sufficient (mentionSome R) t T Γ := by
  unfold Support.IsSupport
  simp only [constantExcludes_iff_sufficient hc]

end Cascade.Choice.Transversal
