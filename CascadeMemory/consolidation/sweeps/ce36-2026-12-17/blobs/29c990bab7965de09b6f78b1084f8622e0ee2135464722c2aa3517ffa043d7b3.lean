import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.ByContra

/-!
# Certificates for upper sets of finite sets

`U` is an upper set of finite subsets of a finite type `α` (ordered by inclusion).

* `witness_bound`: every member contains a minimal member, so if every minimal member has at most
  `k` elements, every member contains a member with at most `k` elements (a certificate of
  membership of size at most `k`).
* `eq_of_agree_on_boundary`: `U` is the only upper set agreeing with it on its *boundary*, its
  minimal members together with its maximal non-members.
* `isUpperSet_diff_minimal`, `isUpperSet_insert_maximal`: no boundary point can be dropped:
  removing a minimal member, or adding a maximal non-member, gives another upper set that differs
  from `U` at that point only.
* `teaches_iff`: a set `T` of labelled points singles `U` out among all upper sets exactly when
  `T` contains the boundary. So the boundary is the unique minimum identity certificate
  (teaching set) of `U` within the class of all upper sets.
* `meets_all_iff_compl_not_mem`, `minimalTransversal_iff`: blocker duality. A set meets every
  member of `U` iff its complement is a non-member, so the minimal transversals of `U` are exactly
  the complements of the maximal non-members.
-/

namespace UpperSetCertificates

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The boundary of a family: its minimal members together with its maximal non-members. -/
def boundary (U : Set (Finset α)) : Set (Finset α) :=
  {K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K}

/-- Every member of a family of finite subsets of a finite type contains a minimal member. -/
theorem exists_minimal_subset (U : Set (Finset α)) {s : Finset α} (hs : s ∈ U) :
    ∃ m, m ⊆ s ∧ Minimal (· ∈ U) m :=
  (Set.toFinite U).exists_le_minimal hs

/-- Every non-member lies below a maximal non-member. -/
theorem exists_maximal_supset (U : Set (Finset α)) {s : Finset α} (hs : s ∉ U) :
    ∃ M, s ⊆ M ∧ Maximal (· ∉ U) M :=
  (Set.toFinite Uᶜ).exists_le_maximal (show s ∈ Uᶜ from hs)

/-- Witness bound: if every minimal member has at most `k` elements, every member contains a
member of size at most `k`. -/
theorem witness_bound (U : Set (Finset α)) (k : ℕ)
    (hk : ∀ m, Minimal (· ∈ U) m → m.card ≤ k) {s : Finset α} (hs : s ∈ U) :
    ∃ t, t ⊆ s ∧ t ∈ U ∧ t.card ≤ k := by
  obtain ⟨m, hms, hm⟩ := exists_minimal_subset U hs
  exact ⟨m, hms, hm.prop, hk m hm⟩

/-- Determining set: an upper set agreeing with `U` on `U`'s minimal members and maximal
non-members equals `U`. (`U` itself need not be an upper set.) -/
theorem eq_of_agree_on_boundary {U V : Set (Finset α)} (hV : IsUpperSet V)
    (hmin : ∀ m, Minimal (· ∈ U) m → m ∈ V)
    (hmax : ∀ M, Maximal (· ∉ U) M → M ∉ V) : U = V := by
  ext s
  constructor
  · intro hs
    obtain ⟨m, hms, hm⟩ := exists_minimal_subset U hs
    exact hV hms (hmin m hm)
  · intro hs
    by_contra hns
    obtain ⟨M, hsM, hM⟩ := exists_maximal_supset U hns
    exact hmax M hM (hV hsM hs)

/-- Removing a minimal member from an upper set leaves an upper set. -/
theorem isUpperSet_diff_minimal {U : Set (Finset α)} (hU : IsUpperSet U) {m : Finset α}
    (hm : Minimal (· ∈ U) m) : IsUpperSet (U \ {m}) := by
  intro a b hab ha
  refine ⟨hU hab ha.1, ?_⟩
  rintro rfl
  exact ha.2 (le_antisymm hab (hm.2 ha.1 hab))

/-- Adding a maximal non-member to an upper set gives an upper set. -/
theorem isUpperSet_insert_maximal {U : Set (Finset α)} (hU : IsUpperSet U) {M : Finset α}
    (hM : Maximal (· ∉ U) M) : IsUpperSet (insert M U) := by
  intro a b hab ha
  rcases ha with rfl | ha
  · by_cases hb : b ∈ U
    · exact Or.inr hb
    · exact Or.inl (le_antisymm (hM.2 hb hab) hab)
  · exact Or.inr (hU hab ha)

/-- Minimum identity certificate: labelled points `T` single out the upper set `U` among all
upper sets exactly when `T` contains the boundary of `U`. -/
theorem teaches_iff {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V, IsUpperSet V → (∀ K ∈ T, K ∈ U ↔ K ∈ V) → V = U) ↔ boundary U ⊆ T := by
  constructor
  · intro h K hK
    by_contra hKT
    rcases hK with hm | hM
    · have hm' : Minimal (· ∈ U) K := hm
      have hV := h (U \ {K}) (isUpperSet_diff_minimal hU hm') (fun L hL => by
        constructor
        · intro hLU
          exact ⟨hLU, fun hLK => hKT (by rw [Set.mem_singleton_iff.mp hLK] at hL; exact hL)⟩
        · intro hLV; exact hLV.1)
      have : K ∈ U \ {K} := by rw [hV]; exact hm'.prop
      exact this.2 rfl
    · have hM' : Maximal (· ∉ U) K := hM
      have hV := h (insert K U) (isUpperSet_insert_maximal hU hM') (fun L hL => by
        constructor
        · intro hLU; exact Or.inr hLU
        · rintro (rfl | hLU)
          · exact absurd hL hKT
          · exact hLU)
      have : K ∈ U := by rw [← hV]; exact Or.inl rfl
      exact hM'.prop this
  · intro hT V hV hagree
    symm
    refine eq_of_agree_on_boundary hV (fun m hm => ?_) (fun M hM hMV => ?_)
    · exact (hagree m (hT (Or.inl hm))).1 hm.prop
    · exact hM.prop ((hagree M (hT (Or.inr hM))).2 hMV)

/-- Blocker duality, pointwise: `T` meets every member of an upper set `U` iff the complement of
`T` is not a member. -/
theorem meets_all_iff_compl_not_mem {U : Set (Finset α)} (hU : IsUpperSet U) (T : Finset α) :
    (∀ s ∈ U, (s ∩ T).Nonempty) ↔ Tᶜ ∉ U := by
  constructor
  · intro h hT
    obtain ⟨x, hx⟩ := h _ hT
    simp at hx
  · intro hT s hs
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hT
    refine hU ?_ hs
    intro x hx
    rw [Finset.mem_compl]
    intro hxT
    have : x ∈ s ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
    simp [hne] at this

/-- Blocker duality: the minimal transversals of an upper set are exactly the complements of its
maximal non-members. -/
theorem minimalTransversal_iff {U : Set (Finset α)} (hU : IsUpperSet U) (T : Finset α) :
    Minimal (fun T => ∀ s ∈ U, (s ∩ T).Nonempty) T ↔ Maximal (· ∉ U) Tᶜ := by
  have key := meets_all_iff_compl_not_mem hU
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(key T).1 h1, fun M hM hle => ?_⟩
    have hT' : ∀ s ∈ U, (s ∩ Mᶜ).Nonempty := (key Mᶜ).2 (by simpa using hM)
    have hsub : Mᶜ ⊆ T := by simpa using Finset.compl_subset_compl.mpr hle
    have h3 : T ⊆ Mᶜ := h2 hT' hsub
    simpa using Finset.compl_subset_compl.mpr h3
  · rintro ⟨h1, h2⟩
    refine ⟨(key T).2 h1, fun S hS hle => ?_⟩
    have hS' : Sᶜ ∉ U := (key S).1 hS
    have h3 : Sᶜ ⊆ Tᶜ := h2 hS' (Finset.compl_subset_compl.mpr hle)
    exact Finset.compl_subset_compl.mp h3

end UpperSetCertificates
