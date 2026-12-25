import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Warrants that rely on one another

Part `i` is warranted only on condition that the parts it relies on deliver. Whatever the parts are to deliver,
these conditional warrants jointly deliver it exactly when the reliance is well founded, given that there is
some history (`conditional_iff`). Under circular reliance the guarantee depends on the admitted
histories: two parts relying on each other both deliver, on every admitted history that meets the two warrants,
exactly when every admitted history has at least one of them delivering (`mutual_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

variable {ι H : Type*}

theorem conditional_iff [Nonempty H] {relies : ι → ι → Prop} :
    (∀ G : ι → Set H, ⋂ i, {h | (∀ j, relies i j → h ∈ G j) → h ∈ G i} ⊆ ⋂ i, G i) ↔
      WellFounded fun j i => relies i j := by
  constructor
  · refine fun h => ⟨fun i => ?_⟩
    have := @h (fun i => {_h | Acc (fun j i => relies i j) i}) (Classical.arbitrary H)
      (Set.mem_iInter.2 fun i (hi : ∀ j, relies i j → Acc _ j) => ⟨i, hi⟩)
    exact Set.mem_iInter.1 this i
  · exact fun wf G h hh => Set.mem_iInter.2 fun i => wf.induction i fun i ih => Set.mem_iInter.1 hh i ih

theorem deliver_of_reliance_on_earlier {T : Type*} [LT T] [WellFoundedLT T] (date : ι → T) {relies : ι → ι → Prop}
    (h : ∀ i j, relies i j → date j < date i) (G : ι → Set H) :
    ⋂ i, {h | (∀ j, relies i j → h ∈ G j) → h ∈ G i} ⊆ ⋂ i, G i := fun x hx =>
  have : Nonempty H := ⟨x⟩
  conditional_iff.2 (Subrelation.wf (fun {j i} => h i j) (InvImage.wf date wellFounded_lt)) G hx

theorem mutual_iff {Γ G₁ G₂ : Set H} :
    Γ ∩ ({h | h ∈ G₂ → h ∈ G₁} ∩ {h | h ∈ G₁ → h ∈ G₂}) ⊆ G₁ ∩ G₂ ↔ Γ ⊆ G₁ ∪ G₂ := by
  simp only [Set.subset_def, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  exact forall_congr' fun h => by tauto

end Cascade.Organization.Guarantees
