import CascadeMemory.Language.Identifications.DistributiveEncoding

/-!
# Faithful encodings of identifications

On a well-ordered carrier, labelling every handle by the least member of its class is injective on identifications
(`leastLabel_injective`).  Every join-semilattice has an injective map into a power set carrying joins to unions
(`exists_merge_encoding`).  For identifications the cuts of the carrier are enough: each identification is the meet of
the two-block ones above it (`eq_iInf_cuts`), and sending it to the cuts that it crosses is injective and carries merge
to union (`crosses_injective`, `crosses_sup`).  On three handles, three Booleans with pointwise "or" carry merge
(`exists_merge_encoding_fin_three`).
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications.FaithfulEncodings

variable {α : Type*}

/-- The canonical label of a handle: the least member of its class. -/
noncomputable def leastLabel [LinearOrder α] [WellFoundedLT α] (r : Setoid α) (x : α) : α :=
  wellFounded_lt.min {y | r x y} ⟨x, r.refl' x⟩

theorem leastLabel_eq_iff [LinearOrder α] [WellFoundedLT α] (r : Setoid α) {x y : α} :
    leastLabel r x = leastLabel r y ↔ r x y := by
  have mem : ∀ z, r z (leastLabel r z) := fun z => wellFounded_lt.min_mem {y | r z y} _
  refine ⟨fun h => r.trans' (mem x) (h ▸ r.symm' (mem y)), fun h => ?_⟩
  have : {z | r x z} = {z | r y z} := Set.ext fun z => ⟨r.trans' (r.symm' h), r.trans' h⟩
  simp only [leastLabel, this]

theorem leastLabel_injective [LinearOrder α] [WellFoundedLT α] :
    Function.Injective (leastLabel (α := α)) := fun r s h =>
  Setoid.ext fun x y => by rw [← leastLabel_eq_iff r, h, leastLabel_eq_iff s]

theorem exists_merge_encoding {L : Type*} [SemilatticeSup L] : ∃ φ : L → Set L,
    Function.Injective φ ∧ ∀ r s, φ (r ⊔ s) = φ r ∪ φ s :=
  ⟨fun r => (Set.Ici r)ᶜ, compl_injective.comp Set.Ici_injective, fun r s => by
    simp only [← Set.Ici_inter_Ici, Set.compl_inter]⟩

/-- The cuts `C`, `Cᶜ` of the handles that some class of `r` crosses. -/
def crosses (r : Setoid α) : Set (Set α) := {C | ∃ x ∈ C, ∃ y ∉ C, r x y}

theorem mem_crosses_iff {r : Setoid α} {C : Set α} : C ∈ crosses r ↔ ¬ r ≤ Setoid.ker (· ∈ C) := by
  refine ⟨fun ⟨x, hx, y, hy, h⟩ hr => hy ((hr h : (x ∈ C) = (y ∈ C)).mp hx), fun h => ?_⟩
  by_contra hn
  refine h fun x y hxy => propext ⟨fun hx => ?_, fun hy => ?_⟩
  · by_contra hy; exact hn ⟨x, hx, y, hy, hxy⟩
  · by_contra hx; exact hn ⟨y, hy, x, hx, r.symm' hxy⟩

theorem crosses_sup (r s : Setoid α) : crosses (r ⊔ s) = crosses r ∪ crosses s := by
  ext C; simp only [Set.mem_union, mem_crosses_iff, sup_le_iff, not_and_or]

theorem eq_iInf_cuts (r : Setoid α) : r = ⨅ C ∈ (crosses r)ᶜ, Setoid.ker (· ∈ C) := by
  refine le_antisymm (le_iInf₂ fun C hC => not_not.1 (mt mem_crosses_iff.2 hC)) fun x y h => ?_
  have hC : {z | r x z} ∈ (crosses r)ᶜ := fun ⟨_, ha, _, hb, hab⟩ => hb (r.trans' ha hab)
  have := iInf₂_le (f := fun C (_ : C ∈ (crosses r)ᶜ) => Setoid.ker (· ∈ C)) _ hC h
  exact (this : r x x = r x y).mp (r.refl' x)

theorem crosses_injective : Function.Injective (crosses (α := α)) := fun r s h => by
  rw [eq_iInf_cuts r, h, ← eq_iInf_cuts s]

theorem exists_merge_encoding_fin_three : ∃ φ : Setoid (Fin 3) → Fin 3 → Bool,
    Function.Injective φ ∧ ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s := by
  classical
  refine ⟨fun r i => decide ({i} ∈ crosses r), fun r s h => ?_, fun r s => by ext i; simp [crosses_sup]⟩
  suffices ∀ {r s : Setoid (Fin 3)}, (∀ i, {i} ∈ crosses r → {i} ∈ crosses s) → r ≤ s from
    le_antisymm (this fun i => (decide_eq_decide.1 (congrFun h i)).1)
      (this fun i => (decide_eq_decide.1 (congrFun h i)).2)
  intro r s h x y hxy
  by_cases e : x = y
  · exact e ▸ s.refl' x
  obtain ⟨_, ⟨⟩, a, ha, hxa⟩ := h x ⟨x, rfl, y, Ne.symm e, hxy⟩
  obtain ⟨_, ⟨⟩, b, hb, hyb⟩ := h y ⟨y, rfl, x, e, r.symm' hxy⟩
  simp only [Set.mem_singleton_iff] at ha hb
  by_cases hay : a = y
  · exact hay ▸ hxa
  by_cases hbx : b = x
  · exact s.symm' (hbx ▸ hyb)
  have : a = b := by omega
  exact s.trans' hxa (this ▸ s.symm' hyb)

end Cascade.Language.Identifications.FaithfulEncodings
