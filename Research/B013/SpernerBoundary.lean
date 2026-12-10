import Research.B012.UpperBoundary

/-!
# B013 — a Sperner bound for the boundary of an upper set of finite sets

Research Lean (not adopted), commission B013, participant formalizer-2, Cascade 1.0.1
(build 1.0.1+lean4.36.0). Pure order theory over Mathlib, plus B012's `minimals`,
`maximalsCompl`, `boundary`, `Determines` (`Research/B012/UpperBoundary.lean`).

For an upper set `U` of `Finset α` with `|α| = n`:

* `card_minimal_add_card_maximal_le`: `|Min U| + |Max Uᶜ| ≤ choose (n+1) ((n+1)/2)`.
  Proof: send a minimal member `m` to `m ⊆ Option α` (no `none`), a maximal non-member `K` to
  `insert none K`; the image is an antichain in `Finset (Option α)` and Mathlib's
  `IsAntichain.sperner` bounds it.
* `choose_succ_half`: `choose (n+1) ((n+1)/2) = choose n (n/2) + choose n (n/2+1)` (any parity).
* `card_minimal_threshold`, `card_maximal_threshold`: for the threshold family
  `{K | r ≤ |K|}` with `1 ≤ r ≤ n`, `|Min| = choose n r` and `|Max Uᶜ| = choose n (r-1)`;
  so the sum is `choose (n+1) r`.
* `middle_threshold_eq`: equality in the bound for `r = n/2 + 1`.
* `ncard_boundary_le`, `exists_determining_le`, `middle_threshold_teaching`: in B012's terms,
  every upper set is determined among upper sets by at most `choose n (n/2) + choose n (n/2+1)`
  labelled sets, and the middle threshold needs exactly that many.
-/

namespace B013.SpernerBoundary

open Finset B012.UpperBoundary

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

/-- **Sperner bound for the boundary.** For an upper set `U` of finsets of an `n`-element type,
the minimal members and the maximal non-members number at most `choose (n+1) ((n+1)/2)`. -/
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

/-- Pascal at the middle, either parity: `choose (n+1) ((n+1)/2) = choose n (n/2) +
choose n (n/2+1)`. -/
theorem choose_succ_half (n : ℕ) :
    (n + 1).choose ((n + 1) / 2) = n.choose (n / 2) + n.choose (n / 2 + 1) := by
  have h1 : (n + 1) - (n + 1) / 2 = n / 2 + 1 := by omega
  rw [← Nat.choose_symm (Nat.div_le_self (n + 1) 2), h1, Nat.choose_succ_succ]

/-- **The bound in the stated form.** `|Min U| + |Max Uᶜ| ≤ choose n (n/2) + choose n (n/2+1)`. -/
theorem card_minimal_add_card_maximal_le' (U : Set (Finset α)) (hU : IsUpperSet U) :
    {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard ≤
      (Fintype.card α).choose (Fintype.card α / 2) +
        (Fintype.card α).choose (Fintype.card α / 2 + 1) := by
  rw [← choose_succ_half]
  exact card_minimal_add_card_maximal_le U hU

/-- The same on `Finset (Fin n)`. -/
theorem card_minimal_add_card_maximal_le_fin (n : ℕ) (U : Set (Finset (Fin n)))
    (hU : IsUpperSet U) :
    {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard ≤
      n.choose (n / 2) + n.choose (n / 2 + 1) := by
  simpa using card_minimal_add_card_maximal_le' U hU

/-! ## Threshold families: the bound is attained -/

/-- Minimal members of `{K | r ≤ |K|}` are the `r`-sets. -/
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

/-- Maximal non-members of `{K | r ≤ |K|}` (`1 ≤ r ≤ n + 1`) are the `(r-1)`-sets. -/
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

/-- For the threshold family `{K | r ≤ |K|}`, `|Min| = choose n r`. -/
theorem card_minimal_threshold (r : ℕ) :
    {K | Minimal (· ∈ {L : Finset α | r ≤ L.card}) K}.ncard = (Fintype.card α).choose r := by
  rw [← ncard_card_eq r]
  congr 1
  ext K
  exact minimal_threshold_iff r K

/-- For the threshold family `{K | r ≤ |K|}` with `1 ≤ r ≤ n+1`, `|Max Uᶜ| = choose n (r-1)`. -/
theorem card_maximal_threshold {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card α + 1) :
    {K | Maximal (· ∉ {L : Finset α | r ≤ L.card}) K}.ncard =
      (Fintype.card α).choose (r - 1) := by
  rw [← ncard_card_eq (r - 1)]
  congr 1
  ext K
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, maximal_threshold_iff hr1 hrn K]
  omega

/-- The threshold family `{K | r ≤ |K|}` (`1 ≤ r ≤ n+1`) has `|Min| + |Max Uᶜ| = choose (n+1) r`. -/
theorem threshold_sum {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card α + 1) :
    {K | Minimal (· ∈ {L : Finset α | r ≤ L.card}) K}.ncard +
      {K | Maximal (· ∉ {L : Finset α | r ≤ L.card}) K}.ncard =
      (Fintype.card α + 1).choose r := by
  rw [card_minimal_threshold, card_maximal_threshold hr1 hrn]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.add_comm _ _

/-- **Equality at the middle threshold.** For `U = {K | n/2 + 1 ≤ |K|}`,
`|Min U| + |Max Uᶜ| = choose n (n/2) + choose n (n/2+1)`. -/
theorem middle_threshold_eq :
    {K | Minimal (· ∈ {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) K}.ncard +
      {K | Maximal (· ∉ {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) K}.ncard =
      (Fintype.card α).choose (Fintype.card α / 2) +
        (Fintype.card α).choose (Fintype.card α / 2 + 1) := by
  rw [card_minimal_threshold, card_maximal_threshold (by omega) (by omega), Nat.add_sub_cancel]
  exact Nat.add_comm _ _

theorem isUpperSet_threshold (r : ℕ) : IsUpperSet {L : Finset α | r ≤ L.card} :=
  fun _ _ hab ha => le_trans ha (Finset.card_le_card hab)

/-! ## In B012's vocabulary: teaching dimension of upper sets -/

theorem ncard_boundary (U : Set (Finset α)) :
    (boundary U).ncard = {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard := by
  unfold boundary minimals maximalsCompl
  refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
  rw [Set.disjoint_left]
  intro K hK hK'
  exact hK'.1 hK.1

/-- The boundary of an upper set has at most `choose n (n/2) + choose n (n/2+1)` elements. -/
theorem ncard_boundary_le (U : Set (Finset α)) (hU : IsUpperSet U) :
    (boundary U).ncard ≤ (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) := by
  rw [ncard_boundary]; exact card_minimal_add_card_maximal_le' U hU

/-- Every upper set is determined among upper sets by a labelled set of at most
`choose n (n/2) + choose n (n/2+1)` points (B012's `Determines`). -/
theorem exists_determining_le (U : Set (Finset α)) (hU : IsUpperSet U) :
    ∃ D, Determines D U ∧ D.ncard ≤ (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) :=
  ⟨boundary U, determines_boundary hU, ncard_boundary_le U hU⟩

/-- The middle threshold needs that many: every determining set has at least
`choose n (n/2) + choose n (n/2+1)` points. So the bound is the exact maximum, over upper sets
of `Finset α`, of the least determining-set size. -/
theorem middle_threshold_teaching (D : Set (Finset α))
    (hD : Determines D {L : Finset α | Fintype.card α / 2 + 1 ≤ L.card}) :
    (Fintype.card α).choose (Fintype.card α / 2) +
      (Fintype.card α).choose (Fintype.card α / 2 + 1) ≤ D.ncard := by
  have hsub := boundary_subset_of_determines (isUpperSet_threshold _) hD
  rw [← middle_threshold_eq, ← ncard_boundary]
  exact Set.ncard_le_ncard hsub (Set.toFinite D)

/-! ## Small cases -/

/-- `n = 3`: the bound is `3 + 3 = 6`, attained by `{K | 2 ≤ |K|}` (three pairs, three singletons). -/
example : {K | Minimal (· ∈ {L : Finset (Fin 3) | 2 ≤ L.card}) K}.ncard +
    {K | Maximal (· ∉ {L : Finset (Fin 3) | 2 ≤ L.card}) K}.ncard = 6 := by
  have := middle_threshold_eq (α := Fin 3)
  simpa using this

/-- `n = 0` (boundary case): only `∅`; the bound is `1`. -/
example (U : Set (Finset (Fin 0))) (hU : IsUpperSet U) :
    {K | Minimal (· ∈ U) K}.ncard + {K | Maximal (· ∉ U) K}.ncard ≤ 1 := by
  simpa using card_minimal_add_card_maximal_le_fin 0 U hU

end B013.SpernerBoundary
