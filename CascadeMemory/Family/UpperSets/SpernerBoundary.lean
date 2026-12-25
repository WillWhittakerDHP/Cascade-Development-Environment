import CascadeMemory.Family.UpperSets.Boundary

/-!
# A Sperner bound for the boundary of an upper set of finite sets

For an upper set `U` of `Finset α` with `|α| = n`:

* `card_minimal_add_card_maximal_le`: `|Min U| + |Max Uᶜ| ≤ choose (n+1) ((n+1)/2)`, by Sperner's theorem in
  `Finset (Option α)`: minimal members `m` are sent to `lift m` and maximal non-members `K` to `cone K`.
* `choose_succ_half`: `choose (n+1) ((n+1)/2) = choose n (n/2) + choose n (n/2+1)`.
* `card_minimal_threshold`, `card_maximal_threshold`: for the threshold family `{K | r ≤ |K|}` with `1 ≤ r ≤ n + 1`,
  `|Min| = choose n r` and `|Max Uᶜ| = choose n (r-1)`; so the sum is `choose (n+1) r` (`threshold_sum`).
* `middle_threshold_eq`: equality in the bound for `r = n/2 + 1`.
* `exists_determining_le`, `middle_threshold_teaching`: every upper set is determined among upper sets by at most
  `choose n (n/2) + choose n (n/2+1)` labelled sets, and the middle threshold needs that many.

For the positive threshold functions that depend on all their variables,
`Cascade.Family.UpperSets.SpernerBoundary.card_minimal_add_card_maximal_le` is the bound on the number of extremal
points stated in SRC-0149 (arXiv 1706.01747v1, p. 2) and credited there to Anthony, Brightwell and Shawe-Taylor
(1995). Here it is proved for every upper set.
-/

namespace Cascade.Family.UpperSets.SpernerBoundary

open Finset Boundary

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Encoding into `Finset (Option α)` -/

/-- `K` as a set of `Option α` avoiding `none`. -/
def lift (K : Finset α) : Finset (Option α) := K.map Function.Embedding.some

/-- `K` as a set of `Option α` containing `none`. -/
def cone (K : Finset α) : Finset (Option α) := insert none (lift K)

theorem none_notMem_lift (K : Finset α) : (none : Option α) ∉ lift K := by
  simp [lift]

theorem some_mem_lift {K : Finset α} {a : α} : some a ∈ lift K ↔ a ∈ K := by
  simp [lift]

theorem none_mem_cone (K : Finset α) : (none : Option α) ∈ cone K := by
  simp [cone]

theorem some_mem_cone {K : Finset α} {a : α} : some a ∈ cone K ↔ a ∈ K := by
  simp [cone, lift]

theorem lift_subset_lift {K L : Finset α} : lift K ⊆ lift L ↔ K ⊆ L := by
  constructor
  · intro h a ha; exact some_mem_lift.1 (h (some_mem_lift.2 ha))
  · intro h o ho
    cases o with
    | none => exact absurd ho (none_notMem_lift K)
    | some a => exact some_mem_lift.2 (h (some_mem_lift.1 ho))

theorem cone_subset_cone {K L : Finset α} : cone K ⊆ cone L ↔ K ⊆ L := by
  constructor
  · intro h a ha; exact some_mem_cone.1 (h (some_mem_cone.2 ha))
  · intro h o ho
    cases o with
    | none => exact none_mem_cone L
    | some a => exact some_mem_cone.2 (h (some_mem_cone.1 ho))

theorem lift_subset_cone {K L : Finset α} : lift K ⊆ cone L ↔ K ⊆ L := by
  constructor
  · intro h a ha; exact some_mem_cone.1 (h (some_mem_lift.2 ha))
  · intro h o ho
    cases o with
    | none => exact absurd ho (none_notMem_lift K)
    | some a => exact some_mem_cone.2 (h (some_mem_lift.1 ho))

theorem not_cone_subset_lift (K L : Finset α) : ¬ cone K ⊆ lift L :=
  fun h => none_notMem_lift L (h (none_mem_cone K))

theorem lift_injective : Function.Injective (lift (α := α)) :=
  fun _ _ h => Finset.Subset.antisymm (lift_subset_lift.1 h.le) (lift_subset_lift.1 h.ge)

theorem cone_injective : Function.Injective (cone (α := α)) :=
  fun _ _ h => Finset.Subset.antisymm (cone_subset_cone.1 h.le) (cone_subset_cone.1 h.ge)

/-! ## The bound -/

theorem card_minimal_add_card_maximal_le (U : Set (Finset α)) (hU : IsUpperSet U) :
    {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard ≤
      (Fintype.card α + 1).choose ((Fintype.card α + 1) / 2) := by
  classical
  let A : Finset (Finset α) := univ.filter (fun K => Minimal (· ∈ U) K)
  let B : Finset (Finset α) := univ.filter (fun K => Maximal (· ∉ U) K)
  have hA : {K | Minimal (· ∈ U) K}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext K; simp [A]
  have hB : {K | Maximal (· ∉ U) K}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext K; simp [B]
  let 𝒜 : Finset (Finset (Option α)) := A.image lift ∪ B.image cone
  have hdisj : Disjoint (A.image lift) (B.image cone) := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨K, -, hK⟩ := Finset.mem_image.1 hP'
    exact none_notMem_lift m (hK ▸ none_mem_cone K)
  have hcard : 𝒜.card = A.card + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ lift_injective,
      Finset.card_image_of_injective _ cone_injective]
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Option α))) := by
    intro P hP Q hQ hPQ hsub
    simp only [𝒜, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hP hQ
    rcases hP with ⟨m, hm, rfl⟩ | ⟨K, hK, rfl⟩ <;>
      rcases hQ with ⟨m', hm', rfl⟩ | ⟨K', hK', rfl⟩
    · have hmm : m ⊆ m' := lift_subset_lift.1 hsub
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm hm'
      exact hPQ (congrArg lift (le_antisymm hmm (hm'.2 hm.1 hmm)))
    · have hmK : m ⊆ K' := lift_subset_cone.1 hsub
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hm hK'
      exact hK'.1 (hU hmK hm.1)
    · exact not_cone_subset_lift K m' hsub
    · have hKK : K ⊆ K' := cone_subset_cone.1 hsub
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hK hK'
      exact hPQ (congrArg cone (le_antisymm hKK (hK.2 hK'.1 hKK)))
  have hsp := hanti.sperner
  rw [Fintype.card_option] at hsp
  rw [hA, hB, ← hcard]
  exact hsp

theorem choose_succ_half (n : ℕ) :
    (n + 1).choose ((n + 1) / 2) = n.choose (n / 2) + n.choose (n / 2 + 1) := by
  have h1 : (n + 1) - (n + 1) / 2 = n / 2 + 1 := by omega
  rw [← Nat.choose_symm (Nat.div_le_self (n + 1) 2), h1, Nat.choose_succ_succ]

/-! ## Threshold families: the bound is attained -/

theorem minimal_threshold_iff (r : ℕ) (K : Finset α) :
    Minimal (· ∈ {L : Finset α | r ≤ L.card}) K ↔ K.card = r := by
  constructor
  · rintro ⟨hK, hmin⟩
    have hK' : r ≤ K.card := hK
    obtain ⟨L, hLK, hL⟩ := Finset.exists_subset_card_eq hK'
    have hKL : K ⊆ L := hmin (show r ≤ L.card from hL.ge) hLK
    have := Finset.card_le_card hKL
    omega
  · intro h
    refine ⟨show r ≤ K.card by omega, fun L hL hLK => ?_⟩
    have hL' : r ≤ L.card := hL
    exact (Finset.eq_of_subset_of_card_le hLK (by omega)).symm.le

theorem maximal_threshold_iff {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card α + 1)
    (K : Finset α) :
    Maximal (· ∉ {L : Finset α | r ≤ L.card}) K ↔ K.card + 1 = r := by
  constructor
  · rintro ⟨hK, hmax⟩
    have hK' : K.card < r := by simpa using hK
    by_contra hne
    have hlt : K.card < (univ : Finset α).card := by rw [card_univ]; omega
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hins : insert a K ∉ {L : Finset α | r ≤ L.card} := by
      simp only [Set.mem_setOf_eq, not_le]
      rw [Finset.card_insert_of_notMem ha]; omega
    have := hmax hins (Finset.subset_insert a K)
    exact ha (this (Finset.mem_insert_self a K))
  · intro h
    refine ⟨by simp only [Set.mem_setOf_eq, not_le]; omega, fun L hL hKL => ?_⟩
    have hL' : L.card < r := by simpa using hL
    exact (Finset.eq_of_subset_of_card_le hKL (by omega)).symm.le

theorem ncard_card_eq (r : ℕ) :
    {K : Finset α | K.card = r}.ncard = (Fintype.card α).choose r := by
  have : {K : Finset α | K.card = r} = ↑(powersetCard r (univ : Finset α)) := by
    ext K; simp [mem_powersetCard]
  rw [this, Set.ncard_coe_finset, card_powersetCard, card_univ]

theorem card_minimal_threshold (r : ℕ) :
    {K | Minimal (· ∈ {L : Finset α | r ≤ L.card}) K}.ncard = (Fintype.card α).choose r := by
  rw [← ncard_card_eq r]
  congr 1
  ext K
  exact minimal_threshold_iff r K

theorem card_maximal_threshold {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card α + 1) :
    {K | Maximal (· ∉ {L : Finset α | r ≤ L.card}) K}.ncard =
      (Fintype.card α).choose (r - 1) := by
  rw [← ncard_card_eq (r - 1)]
  congr 1
  ext K
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, maximal_threshold_iff hr1 hrn K]
  omega

theorem threshold_sum {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card α + 1) :
    {K | Minimal (· ∈ {L : Finset α | r ≤ L.card}) K}.ncard +
      {K | Maximal (· ∉ {L : Finset α | r ≤ L.card}) K}.ncard =
      (Fintype.card α + 1).choose r := by
  rw [card_minimal_threshold, card_maximal_threshold hr1 hrn]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.add_comm _ _

theorem middle_threshold_eq :
    {K | Minimal (· ∈ {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) K}.ncard +
      {K | Maximal (· ∉ {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) K}.ncard =
      (Fintype.card α).choose (Fintype.card α / 2) +
        (Fintype.card α).choose (Fintype.card α / 2 + 1) := by
  rw [card_minimal_threshold, card_maximal_threshold (by omega) (by omega), Nat.add_sub_cancel]
  exact Nat.add_comm _ _

theorem isUpperSet_threshold (r : ℕ) : IsUpperSet {L : Finset α | r ≤ L.card} :=
  fun _ _ hab ha => le_trans ha (Finset.card_le_card hab)

/-! ## Teaching dimension of upper sets -/

theorem ncard_boundary (U : Set (Finset α)) :
    (boundary U).ncard = {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard := by
  unfold boundary minimals maximalsCompl
  refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
  rw [Set.disjoint_left]
  intro K hK hK'
  exact hK'.1 hK.1

theorem ncard_boundary_le (U : Set (Finset α)) (hU : IsUpperSet U) :
    (boundary U).ncard ≤ (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) := by
  rw [ncard_boundary, ← choose_succ_half]; exact card_minimal_add_card_maximal_le U hU

theorem exists_determining_le (U : Set (Finset α)) (hU : IsUpperSet U) :
    ∃ D, Determines D U ∧ D.ncard ≤ (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) :=
  ⟨boundary U, determines_boundary hU, ncard_boundary_le U hU⟩

theorem middle_threshold_teaching (D : Set (Finset α))
    (hD : Determines D {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) :
    (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) ≤ D.ncard := by
  have hsub := (determines_iff (isUpperSet_threshold _)).1 hD
  rw [← middle_threshold_eq, ← ncard_boundary]
  exact Set.ncard_le_ncard hsub (Set.toFinite D)

/-! ## Small cases -/

/-- `n = 3`: the bound `3 + 3 = 6` is attained by `{K | 2 ≤ |K|}`. -/
example : {K | Minimal (· ∈ {L : Finset (Fin 3) | 2 ≤ L.card}) K}.ncard +
    {K | Maximal (· ∉ {L : Finset (Fin 3) | 2 ≤ L.card}) K}.ncard = 6 := by
  have := middle_threshold_eq (α := Fin 3)
  simpa using this

/-- `n = 0`: the bound is `1`. -/
example (U : Set (Finset (Fin 0))) (hU : IsUpperSet U) :
    {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard ≤ 1 := by
  simpa using card_minimal_add_card_maximal_le U hU

end Cascade.Family.UpperSets.SpernerBoundary
