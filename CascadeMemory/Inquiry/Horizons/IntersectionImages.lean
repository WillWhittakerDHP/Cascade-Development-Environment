import Mathlib

/-!
# Images of a decreasing intersection

A value that a map takes on every set of a directed family is taken on the intersection if its fibre in each set is
compact and closed (`mem_image_iInter_of_isCompact_fibre`).  For all decreasing sequences of sets this holds at a given
value exactly when its fibre is finite (`finite_fibre_iff`).  So the image of the intersection is the intersection of
the images if all fibres are compact and closed (`image_iInter_eq_of_isCompact_fibres`), and a map commutes with every
decreasing sequence exactly when its fibres are finite (`finite_fibres_iff_image_iInter_eq`).
Over compact closed horizons an open claim about the image under a
continuous map that holds in the limit already holds at some horizon (`image_iInter_subset_iff_of_isCompact`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.IntersectionImages

open Set

theorem mem_image_iInter_of_isCompact_fibre {X Y ι : Type*} [TopologicalSpace X] [Nonempty ι]
    {K : ι → Set X} (hK : Directed (· ⊇ ·) K) (q : X → Y) {y : Y}
    (hc : ∀ i, IsCompact (K i ∩ q ⁻¹' {y})) (hcl : ∀ i, IsClosed (K i ∩ q ⁻¹' {y}))
    (hy : ∀ i, y ∈ q '' K i) : y ∈ q '' ⋂ i, K i := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => K i ∩ q ⁻¹' {y})
    (fun i j => (hK i j).imp fun _ h => ⟨inter_subset_inter_left _ h.1, inter_subset_inter_left _ h.2⟩)
    (fun i => by obtain ⟨x, hx, h⟩ := hy i; exact ⟨x, hx, h⟩) hc hcl
  rw [mem_iInter] at hx
  exact ⟨x, mem_iInter.2 fun i => (hx i).1, (hx (Classical.arbitrary ι)).2⟩

theorem image_iInter_eq_of_isCompact_fibres {X Y ι : Type*} [TopologicalSpace X] [Nonempty ι]
    {K : ι → Set X} (hK : Directed (· ⊇ ·) K) (q : X → Y)
    (hc : ∀ i y, IsCompact (K i ∩ q ⁻¹' {y})) (hcl : ∀ i y, IsClosed (K i ∩ q ⁻¹' {y})) :
    q '' ⋂ i, K i = ⋂ i, q '' K i :=
  (image_iInter_subset _ _).antisymm fun y hy =>
    mem_image_iInter_of_isCompact_fibre hK q (hc · y) (hcl · y) (mem_iInter.1 hy)

theorem mem_image_iInter_of_finite_fibre {X Y ι : Type*} [Nonempty ι]
    {K : ι → Set X} (hK : Directed (· ⊇ ·) K) (q : X → Y) {y : Y}
    (hf : ∀ i, (K i ∩ q ⁻¹' {y}).Finite) (hy : ∀ i, y ∈ q '' K i) : y ∈ q '' ⋂ i, K i := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact mem_image_iInter_of_isCompact_fibre hK q (fun i => (hf i).isCompact) (fun _ => isClosed_discrete _) hy

theorem image_iInter_eq_of_finite_fibres {X Y ι : Type*} [Nonempty ι]
    {K : ι → Set X} (hK : Directed (· ⊇ ·) K) (q : X → Y)
    (hf : ∀ i y, (K i ∩ q ⁻¹' {y}).Finite) : q '' ⋂ i, K i = ⋂ i, q '' K i :=
  (image_iInter_subset _ _).antisymm fun y hy => mem_image_iInter_of_finite_fibre hK q (hf · y) (mem_iInter.1 hy)

theorem finite_fibre_iff {X Y : Type*} (q : X → Y) (y : Y) : (q ⁻¹' {y}).Finite ↔
    ∀ K : ℕ → Set X, Antitone K → (∀ n, y ∈ q '' K n) → y ∈ q '' ⋂ n, K n := by
  refine ⟨fun h K hK => mem_image_iInter_of_finite_fibre hK.directed_ge q
    fun n => h.subset inter_subset_right, fun h => ?_⟩
  by_contra hy
  let x := Set.Infinite.natEmbedding _ hy
  obtain ⟨z, hz, -⟩ := h (fun n => {z | ∃ m, n ≤ m ∧ z = x m})
    (fun _ _ hij _ ⟨m, hm, hz⟩ => ⟨m, hij.trans hm, hz⟩) fun n => ⟨x n, ⟨n, le_rfl, rfl⟩, (x n).2⟩
  rw [mem_iInter] at hz
  obtain ⟨m, -, hm⟩ := hz 0
  obtain ⟨k, hk, hk'⟩ := hz (m + 1)
  have := x.injective (Subtype.ext (hm.symm.trans hk'))
  omega

theorem finite_fibres_iff_image_iInter_eq {X Y : Type*} (q : X → Y) :
    (∀ y, (q ⁻¹' {y}).Finite) ↔
      ∀ K : ℕ → Set X, Antitone K → q '' ⋂ n, K n = ⋂ n, q '' K n := by
  simp only [finite_fibre_iff]
  exact ⟨fun h K hK => (image_iInter_subset _ _).antisymm fun y hy => h y K hK (mem_iInter.1 hy),
    fun h y K hK hy => h K hK ▸ mem_iInter.2 hy⟩

theorem image_iInter_subset_iff_of_isCompact {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty ι] {K : ι → Set X} (hK : Directed (· ⊇ ·) K)
    (hc : ∀ i, IsCompact (K i)) (hcl : ∀ i, IsClosed (K i)) {q : X → Y} (hq : Continuous q)
    {C : Set Y} (hC : IsOpen C) : q '' ⋂ i, K i ⊆ C ↔ ∃ i, q '' K i ⊆ C := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' hK hc hcl
      (U := q ⁻¹' C) ((hC.preimage hq).mem_nhdsSet.2 (image_subset_iff.1 h))
    exact ⟨i, image_subset_iff.2 hi⟩
  · rintro ⟨i, hi⟩
    exact (image_mono (iInter_subset _ i)).trans hi

end Cascade.Inquiry.Horizons.IntersectionImages
