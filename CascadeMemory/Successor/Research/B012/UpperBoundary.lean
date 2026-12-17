import Mathlib

/-!
# B012 — the boundary of an upper set: pointwise certificates, determining (teaching) sets,
# interval classes, and blocker duality

Research Lean (not adopted), commission B012, participant formalizer-1, against Cascade 1.0.1
(build 1.0.1+lean4.36.0). Pure order theory: nothing here uses Cascade definitions.

* (a) `exists_minimal_le_of_mem`, `exists_le_maximal_of_not_mem`: in a finite poset every member of
  `U` lies above a minimal member, every non-member below a maximal non-member (no upperness needed).
* (d) `determinesIn_interval_iff`: for the class `Interval L H` of upper sets `V` with `L ⊆ V ⊆ H`,
  `D` determines `U` in the class iff `D` contains every minimal `m` of `U` with `m ∉ L` and every
  maximal `n` of `Uᶜ` with `n ∈ H`.
* (b) `determines_iff` (corollary of (d), `L = ∅`, `H = univ`): `D` determines `U` among all upper
  sets iff `boundary U ⊆ D`; `boundary U` is the least determining set.
* (c) `mem_blocker_iff`, `compl_image_maximalsCompl_eq_minimals_blocker`, `blocker_blocker`: on
  `Set β` (no finiteness needed) the transversal family of an upper family `U` is `{T | Tᶜ ∉ U}`,
  complementation carries the maximal non-members of `U` bijectively onto the minimal
  transversals, and `blocker (blocker U) = U`.
* (e) `R₈_eq_interval`, `determinesIn_R₈_iff`: the class `R₈` of upper families on `Finset (Fin 3)`
  omitting `∅` and containing every pair (a verbatim copy of the definition of
  `B010.Comparisons.R₈`, lab/formal-b010-comparisons, not importable here) is an interval class, and
  every member has the three singletons as its unique minimum teaching set.
-/

namespace B012.UpperBoundary

section Poset

variable {α : Type*} [PartialOrder α]

/-- Minimal members of `U`. -/
def minimals (U : Set α) : Set α := {m | Minimal (· ∈ U) m}

/-- Maximal non-members of `U` (maximal elements of `Uᶜ`). -/
def maximalsCompl (U : Set α) : Set α := {n | Maximal (· ∉ U) n}

/-- The boundary of `U`: its minimal members and its maximal non-members. -/
def boundary (U : Set α) : Set α := minimals U ∪ maximalsCompl U

/-- (a) Every member lies above a minimal member (finite poset; `U` need not be upper). -/
theorem exists_minimal_le_of_mem [Finite α] {U : Set α} {x : α} (hx : x ∈ U) :
    ∃ m ∈ minimals U, m ≤ x := by
  obtain ⟨m, hmx, hm⟩ := (Set.toFinite U).exists_le_minimal hx
  exact ⟨m, hm, hmx⟩

/-- (a) Every non-member lies below a maximal non-member. -/
theorem exists_le_maximal_of_not_mem [Finite α] {U : Set α} {x : α} (hx : x ∉ U) :
    ∃ n ∈ maximalsCompl U, x ≤ n := by
  obtain ⟨n, hxn, hn⟩ := (Set.toFinite (Uᶜ)).exists_le_maximal (show x ∈ Uᶜ from hx)
  exact ⟨n, hn, hxn⟩

/-- `D` determines `U` within the class `C`: every member of `C` agreeing with `U` on `D` is `U`. -/
def DeterminesIn (C : Set (Set α)) (D U : Set α) : Prop :=
  ∀ V ∈ C, V ∩ D = U ∩ D → V = U

/-- `D` determines `U` among all upper sets. -/
def Determines (D U : Set α) : Prop := DeterminesIn {V | IsUpperSet V} D U

/-- The interval class `I(L,H)`: upper sets `V` with `L ⊆ V ⊆ H`. -/
def Interval (L H : Set α) : Set (Set α) := {V | IsUpperSet V ∧ L ⊆ V ∧ V ⊆ H}

/-- Removing a minimal member keeps a set upper. -/
theorem isUpperSet_diff_minimal {U : Set α} (hU : IsUpperSet U) {m : α} (hm : m ∈ minimals U) :
    IsUpperSet (U \ {m}) := by
  rintro a b hab ⟨haU, ham⟩
  refine ⟨hU hab haU, fun hbm => ?_⟩
  rw [Set.mem_singleton_iff] at hbm ham
  subst hbm
  exact ham (le_antisymm hab (hm.2 haU hab))

/-- Adding a maximal non-member keeps a set upper. -/
theorem isUpperSet_insert_maximal {U : Set α} (hU : IsUpperSet U) {n : α}
    (hn : n ∈ maximalsCompl U) : IsUpperSet (insert n U) := by
  rintro a b hab ha
  rcases ha with rfl | haU
  · by_cases hbU : b ∈ U
    · exact Or.inr hbU
    · exact Or.inl (le_antisymm (hn.2 hbU hab) hab)
  · exact Or.inr (hU hab haU)

/-- (d) **Determining sets in an interval class.** For `U ∈ I(L,H)` in a finite poset, `D`
determines `U` within `I(L,H)` iff `D` contains every minimal member of `U` outside `L` and every
maximal non-member of `U` inside `H`. (`L`, `H` arbitrary sets.) -/
theorem determinesIn_interval_iff [Finite α] {L H U D : Set α} (hU : U ∈ Interval L H) :
    DeterminesIn (Interval L H) D U ↔
      (∀ m ∈ minimals U, m ∉ L → m ∈ D) ∧ (∀ n ∈ maximalsCompl U, n ∈ H → n ∈ D) := by
  obtain ⟨hUup, hLU, hUH⟩ := hU
  constructor
  · intro hdet
    refine ⟨fun m hm hmL => ?_, fun n hn hnH => ?_⟩
    · by_contra hmD
      have hV : U \ {m} ∈ Interval L H :=
        ⟨isUpperSet_diff_minimal hUup hm,
          fun x hx => ⟨hLU hx, fun hxm => hmL (Set.mem_singleton_iff.1 hxm ▸ hx)⟩,
          Set.sdiff_subset.trans hUH⟩
      have hagree : (U \ {m}) ∩ D = U ∩ D := by
        ext x
        constructor
        · rintro ⟨⟨hx, -⟩, hxD⟩; exact ⟨hx, hxD⟩
        · rintro ⟨hx, hxD⟩
          exact ⟨⟨hx, fun hxm => hmD (Set.mem_singleton_iff.1 hxm ▸ hxD)⟩, hxD⟩
      have heq := hdet _ hV hagree
      have hmU : m ∈ U \ {m} := by rw [heq]; exact hm.1
      exact hmU.2 rfl
    · by_contra hnD
      have hV : insert n U ∈ Interval L H :=
        ⟨isUpperSet_insert_maximal hUup hn, hLU.trans (Set.subset_insert _ _),
          Set.insert_subset hnH hUH⟩
      have hagree : insert n U ∩ D = U ∩ D := by
        ext x
        constructor
        · rintro ⟨hx | hx, hxD⟩
          · exact absurd (hx ▸ hxD) hnD
          · exact ⟨hx, hxD⟩
        · rintro ⟨hx, hxD⟩; exact ⟨Or.inr hx, hxD⟩
      have heq := hdet _ hV hagree
      have hnU : n ∈ U := by rw [← heq]; exact Set.mem_insert n U
      exact hn.1 hnU
  · rintro ⟨hmin, hmax⟩ V ⟨hVup, hLV, hVH⟩ hagree
    ext x
    constructor
    · intro hxV
      by_contra hxU
      obtain ⟨n, hn, hxn⟩ := exists_le_maximal_of_not_mem hxU
      have hnV : n ∈ V := hVup hxn hxV
      have hnD : n ∈ D := hmax n hn (hVH hnV)
      exact hn.1 ((Set.ext_iff.1 hagree n).1 ⟨hnV, hnD⟩).1
    · intro hxU
      obtain ⟨m, hm, hmx⟩ := exists_minimal_le_of_mem hxU
      by_cases hmL : m ∈ L
      · exact hVup hmx (hLV hmL)
      · have hmD : m ∈ D := hmin m hm hmL
        exact hVup hmx ((Set.ext_iff.1 hagree m).2 ⟨hm.1, hmD⟩).1

/-- All upper sets form the interval `I(∅, univ)`. -/
theorem interval_empty_univ : Interval (∅ : Set α) Set.univ = {V | IsUpperSet V} := by
  ext V
  simp [Interval]

/-- (b) **Determining sets among all upper sets** (corollary of (d)): for `U` upper in a finite
poset, `D` determines `U` among upper sets iff `minimals U ∪ maximals Uᶜ ⊆ D`. -/
theorem determines_iff [Finite α] {U D : Set α} (hU : IsUpperSet U) :
    Determines D U ↔ boundary U ⊆ D := by
  have hI : U ∈ Interval (∅ : Set α) Set.univ := by rw [interval_empty_univ]; exact hU
  unfold Determines
  rw [← interval_empty_univ, determinesIn_interval_iff hI]
  constructor
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx (Set.notMem_empty x)
    · exact h2 x hx trivial
  · intro h
    exact ⟨fun m hm _ => h (Or.inl hm), fun n hn _ => h (Or.inr hn)⟩

/-- (b) The boundary determines `U`. -/
theorem determines_boundary [Finite α] {U : Set α} (hU : IsUpperSet U) :
    Determines (boundary U) U :=
  (determines_iff hU).2 subset_rfl

/-- (b) Every determining set contains the boundary. -/
theorem boundary_subset_of_determines [Finite α] {U D : Set α} (hU : IsUpperSet U)
    (hD : Determines D U) : boundary U ⊆ D :=
  (determines_iff hU).1 hD

/-- (b) Unique minimum: a determining set no larger than the boundary is the boundary. -/
theorem eq_boundary_of_determines_of_ncard_le [Finite α] {U D : Set α} (hU : IsUpperSet U)
    (hD : Determines D U) (hcard : D.ncard ≤ (boundary U).ncard) : D = boundary U :=
  (Set.eq_of_subset_of_ncard_le (boundary_subset_of_determines hU hD) hcard
    (Set.toFinite D)).symm

end Poset

/-! ## (c) Blocker duality on the Boolean lattice `Set β` -/

section Blocker

variable {β : Type*}

/-- The transversal (blocker) family of `U`: sets meeting every member of `U`. -/
def blocker (U : Set (Set β)) : Set (Set β) := {T | ∀ S ∈ U, (S ∩ T).Nonempty}

/-- (c) For an upper family, `T` is a transversal iff its complement is not in `U`. -/
theorem mem_blocker_iff {U : Set (Set β)} (hU : IsUpperSet U) (T : Set β) :
    T ∈ blocker U ↔ Tᶜ ∉ U := by
  constructor
  · intro hT hTc
    obtain ⟨x, hx1, hx2⟩ := hT _ hTc
    exact hx1 hx2
  · intro hTc S hS
    by_contra hne
    apply hTc
    refine hU (fun x hxS hxT => ?_) hS
    exact hne ⟨x, hxS, hxT⟩

theorem blocker_eq {U : Set (Set β)} (hU : IsUpperSet U) : blocker U = {T | Tᶜ ∉ U} := by
  ext T; exact mem_blocker_iff hU T

/-- The blocker of any family is upper. -/
theorem isUpperSet_blocker (U : Set (Set β)) : IsUpperSet (blocker U) := by
  intro T T' hTT' hT S hS
  obtain ⟨x, hxS, hxT⟩ := hT S hS
  exact ⟨x, hxS, hTT' hxT⟩

/-- (c) Pointwise: `n` is a maximal non-member of `U` iff `nᶜ` is a minimal transversal. -/
theorem maximal_compl_iff_minimal_blocker {U : Set (Set β)} (hU : IsUpperSet U) (n : Set β) :
    Maximal (· ∉ U) n ↔ Minimal (· ∈ blocker U) nᶜ := by
  constructor
  · rintro ⟨hn, hmax⟩
    refine ⟨(mem_blocker_iff hU _).2 (by rwa [compl_compl]), fun T hT hTn => ?_⟩
    have hT' : Tᶜ ∉ U := (mem_blocker_iff hU T).1 hT
    have h1 : n ⊆ Tᶜ := Set.subset_compl_comm.1 hTn
    have h2 : Tᶜ ⊆ n := hmax hT' h1
    exact Set.compl_subset_comm.1 h2
  · rintro ⟨hn, hmin⟩
    have hn' : n ∉ U := by
      have := (mem_blocker_iff hU _).1 hn
      rwa [compl_compl] at this
    refine ⟨hn', fun T hT hnT => ?_⟩
    have hTb : Tᶜ ∈ blocker U := (mem_blocker_iff hU _).2 (by rwa [compl_compl])
    have h2 : nᶜ ⊆ Tᶜ := hmin hTb (Set.compl_subset_compl.2 hnT)
    exact Set.compl_subset_compl.1 h2

/-- (c) Complementation maps the maximal non-members of `U` onto the minimal transversals. -/
theorem compl_image_maximalsCompl_eq_minimals_blocker {U : Set (Set β)} (hU : IsUpperSet U) :
    compl '' maximalsCompl U = minimals (blocker U) := by
  ext T
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (maximal_compl_iff_minimal_blocker hU n).1 hn
  · intro hT
    refine ⟨Tᶜ, ?_, compl_compl T⟩
    show Maximal (· ∉ U) Tᶜ
    rw [maximal_compl_iff_minimal_blocker hU, compl_compl]
    exact hT

/-- (c) Bijection form: complementation is a bijection from the maximal non-members of `U` onto
the minimal transversals of `U`. -/
theorem bijOn_compl_maximalsCompl_minimals_blocker {U : Set (Set β)} (hU : IsUpperSet U) :
    Set.BijOn compl (maximalsCompl U) (minimals (blocker U)) := by
  refine ⟨fun n hn => (maximal_compl_iff_minimal_blocker hU n).1 hn,
    compl_injective.injOn, ?_⟩
  rw [← compl_image_maximalsCompl_eq_minimals_blocker hU]
  exact Set.surjOn_image _ _

/-- (c) Sanity check: `blocker (blocker U) = U` for upper `U`. -/
theorem blocker_blocker {U : Set (Set β)} (hU : IsUpperSet U) : blocker (blocker U) = U := by
  ext T
  rw [mem_blocker_iff (isUpperSet_blocker U), mem_blocker_iff hU, compl_compl, not_not]

end Blocker

/-! ## (e) The rival class `R₈` on three premises is an interval class; teaching dimension 3 -/

section R8

/-- Comparisons on three premises (as in `B010.Comparisons.F3`). -/
abbrev F3 := Finset (Fin 3)

/-- Verbatim copy of the definition of `B010.Comparisons.R₈` (lab/formal-b010-comparisons;
not importable on this base): upper families omitting `∅` and containing all three pairs. -/
def R₈ : Set (Set F3) := {U | IsUpperSet U ∧ (∅ : F3) ∉ U ∧ ∀ K : F3, K.card = 2 → K ∈ U}

/-- Lower end: the upper closure of the pairs, i.e. the sets with at least two premises. -/
def L₈ : Set F3 := {K | ∃ P ⊆ K, P.card = 2}

/-- Upper end: everything except `∅`. -/
def H₈ : Set F3 := {K | K ≠ ∅}

theorem mem_L₈_iff (K : F3) : K ∈ L₈ ↔ 2 ≤ K.card := by
  constructor
  · rintro ⟨P, hPK, hP⟩; exact hP ▸ Finset.card_le_card hPK
  · intro h; exact Finset.exists_subset_card_eq h

/-- (e) `R₈ = I(L₈, H₈)`. -/
theorem R₈_eq_interval : R₈ = Interval L₈ H₈ := by
  ext U
  constructor
  · rintro ⟨hup, h0, hpairs⟩
    refine ⟨hup, fun K ⟨P, hPK, hP⟩ => hup hPK (hpairs P hP), fun K hK hK0 => h0 (hK0 ▸ hK)⟩
  · rintro ⟨hup, hLU, hUH⟩
    refine ⟨hup, fun h0 => hUH h0 rfl, fun K hK => hLU ⟨K, subset_rfl, hK⟩⟩

theorem card_eq_one_of {K : F3} (h1 : K.card < 2) (h0 : K ≠ ∅) : ∃ i, K = {i} := by
  apply Finset.card_eq_one.1
  have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
  omega

/-- (e) **Teaching sets in `R₈`.** For every `U ∈ R₈`, `D` determines `U` within `R₈` iff `D`
contains the three singletons. -/
theorem determinesIn_R₈_iff {U D : Set F3} (hU : U ∈ R₈) :
    DeterminesIn R₈ D U ↔ ∀ i : Fin 3, ({i} : F3) ∈ D := by
  rw [R₈_eq_interval] at hU ⊢
  rw [determinesIn_interval_iff hU]
  obtain ⟨hup, hLU, hUH⟩ := hU
  constructor
  · rintro ⟨h1, h2⟩ i
    have hiL : ({i} : F3) ∉ L₈ := by rw [mem_L₈_iff]; simp
    by_cases hi : ({i} : F3) ∈ U
    · refine h1 _ ⟨hi, fun y hy hyle => ?_⟩ hiL
      rcases Finset.subset_singleton_iff.1 hyle with rfl | rfl
      · exact absurd rfl (hUH hy)
      · exact le_rfl
    · refine h2 _ ⟨hi, fun y hy hle => ?_⟩ (by simp [H₈])
      have hy2 : y.card < 2 := by
        by_contra hc
        exact hy (hLU ((mem_L₈_iff y).2 (not_lt.1 hc)))
      have hyi : ({i} : F3) = y :=
        Finset.eq_of_subset_of_card_le hle (by simp; omega)
      exact hyi ▸ le_rfl
  · intro h
    refine ⟨fun m hm hmL => ?_, fun n hn hnH => ?_⟩
    · rw [mem_L₈_iff, not_le] at hmL
      obtain ⟨i, rfl⟩ := card_eq_one_of hmL (hUH hm.1)
      exact h i
    · have hnL : n ∉ L₈ := fun hL => hn.1 (hLU hL)
      rw [mem_L₈_iff, not_le] at hnL
      obtain ⟨i, rfl⟩ := card_eq_one_of hnL hnH
      exact h i

/-- The three singletons. -/
def singletons3 : Set F3 := Set.range (fun i : Fin 3 => ({i} : F3))

theorem ncard_singletons3 : singletons3.ncard = 3 := by
  unfold singletons3
  rw [Set.ncard_range_of_injective (fun a b h => Finset.singleton_injective h)]
  simp

/-- (e) Every member of `R₈` has the three singletons as its unique minimum teaching set within
`R₈`: `D` determines `U` iff `singletons3 ⊆ D`, and `singletons3` has three elements. -/
theorem teaching_R₈ {U : Set F3} (hU : U ∈ R₈) :
    (∀ D, DeterminesIn R₈ D U ↔ singletons3 ⊆ D) ∧ singletons3.ncard = 3 := by
  refine ⟨fun D => ?_, ncard_singletons3⟩
  rw [determinesIn_R₈_iff hU]
  constructor
  · rintro h _ ⟨i, rfl⟩; exact h i
  · intro h i; exact h ⟨i, rfl⟩

end R8

end B012.UpperBoundary
