import Mathlib
import CascadeMemory.Support.Comparisons.Menus

/-!
# The boundary of an upper set, determining sets, interval classes, and blocker duality

`D` determines `U` in a class of sets when `U` is the only member of the class that meets `D` as
`U` does; a determining set is also called a teaching set.

* `exists_minimal_le_of_mem`, `exists_le_maximal_of_not_mem`: in a finite poset every member of `U` lies above a
  minimal member and every non-member below a maximal non-member.  `U` need not be upper.
* `determinesIn_interval_iff_of_boundary`: in the class `Interval L H` of upper sets `V` with `L ⊆ V ⊆ H`, `D`
  determines `U` iff `D` contains every minimal `m` of `U` with `m ∉ L` and every maximal `n` of `Uᶜ` with `n ∈ H`,
  provided that every member of `U` outside `L` lies above a minimal member and every non-member in `H` below a
  maximal non-member.  Over a finite poset this always holds (`determinesIn_interval_iff`).  That `D` contains these
  points is always necessary (`mem_of_determinesIn_interval`).
* `eq_of_agree_on_boundary`: if every member of `U` lies above a minimal member and every non-member below a maximal
  non-member, an upper set that contains the minimal members of `U` and omits its maximal non-members is `U`; `U` need
  not be assumed upper.  An upper set is determined by its minimal members alone when there is no infinite descent
  (`minimals_inj`), and by its maximal non-members alone when there is no infinite ascent (`maximalsCompl_inj`).
* `determines_iff_of_boundary`: under the same hypothesis on an upper set `U`, `D` determines `U` among all upper sets
  iff `boundary U ⊆ D`, so `boundary U` is the least determining set.  Over a finite poset this always holds
  (`determines_iff`).  `boundary U ⊆ D` is always necessary (`boundary_subset_of_determines`).
* `forall_not_disjoint_iff`, `maximal_notMem_iff_minimal_compl`: in a Boolean algebra, the elements disjoint from no
  member of an upper set `U` are the complements of its non-members, and `n` is a maximal non-member iff `nᶜ` is
  minimal among them.
* `exists_minimal_atom_le_iff`: for any `E` in a Boolean algebra such that every member lies above a minimal member and
  every element disjoint from no member lies above a minimal such element, an atom lies below a minimal member of `E`
  iff it lies below a minimal element disjoint from no member.
* `mem_blocker_iff`, `compl_image_maximalsCompl_eq_minimals_blocker`, `blocker_blocker`: on `Set β`, with no finiteness,
  the transversal family of an upper family `U` is `{T | Tᶜ ∉ U}`, complementation carries the maximal non-members of
  `U` onto the minimal transversals, and `blocker (blocker U) = U`.
* `R₈_eq_interval`, `determinesIn_R₈_iff`: the class `R₈` of upper families on `Finset (Fin 3)` omitting `∅` and
  containing every pair (`Cascade.Support.Comparisons.R₈`) is an interval class, and a set determines a member within
  the class iff it contains the three singletons.

The non-faces of a simplicial complex `X` on a finite set `V` form an upper family, and its blocker is the family of
non-faces of the Alexander dual `X* = {σ | V \ σ ∉ X}`.  Read through non-faces in this way,
`Cascade.Family.UpperSets.Boundary.blocker_blocker` on the subsets of a finite set is the identity `X** = X` of SRC-0139
(arXiv 0710.1172v3, §1, p. 1).  The duality of homology and cohomology proved there is not stated here.
-/

namespace Cascade.Family.UpperSets.Boundary

section Poset

variable {α : Type*} [PartialOrder α]

/-- Minimal members of `U`. -/
def minimals (U : Set α) : Set α := {m | Minimal (· ∈ U) m}

/-- Maximal non-members of `U` (maximal elements of `Uᶜ`). -/
def maximalsCompl (U : Set α) : Set α := {n | Maximal (· ∉ U) n}

/-- The boundary of `U`: its minimal members and its maximal non-members. -/
def boundary (U : Set α) : Set α := minimals U ∪ maximalsCompl U

theorem exists_minimal_le_of_mem [Finite α] {U : Set α} {x : α} (hx : x ∈ U) :
    ∃ m ∈ minimals U, m ≤ x := by
  obtain ⟨m, hmx, hm⟩ := (Set.toFinite U).exists_le_minimal hx
  exact ⟨m, hm, hmx⟩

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

theorem isUpperSet_diff_minimal {U : Set α} (hU : IsUpperSet U) {m : α} (hm : m ∈ minimals U) :
    IsUpperSet (U \ {m}) := by
  rintro a b hab ⟨haU, ham⟩
  refine ⟨hU hab haU, fun hbm => ?_⟩
  rw [Set.mem_singleton_iff] at hbm ham
  subst hbm
  exact ham (le_antisymm hab (hm.2 haU hab))

theorem isUpperSet_insert_maximal {U : Set α} (hU : IsUpperSet U) {n : α}
    (hn : n ∈ maximalsCompl U) : IsUpperSet (insert n U) := by
  rintro a b hab ha
  rcases ha with rfl | haU
  · by_cases hbU : b ∈ U
    · exact Or.inr hbU
    · exact Or.inl (le_antisymm (hn.2 hbU hab) hab)
  · exact Or.inr (hU hab haU)

theorem mem_of_determinesIn_interval {L H U D : Set α} (hU : U ∈ Interval L H)
    (h : DeterminesIn (Interval L H) D U) :
    (∀ m ∈ minimals U, m ∉ L → m ∈ D) ∧ ∀ n ∈ maximalsCompl U, n ∈ H → n ∈ D := by
  constructor <;> intro K hK hK' <;> by_contra hD
  · have := h _ ⟨isUpperSet_diff_minimal hU.1 hK, fun x hx => ⟨hU.2.1 hx, fun e => hK' (e ▸ hx)⟩,
      Set.sdiff_subset.trans hU.2.2⟩ (by
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; grind)
    exact (this.symm.subset hK.1).2 rfl
  · have := h _ ⟨isUpperSet_insert_maximal hU.1 hK, hU.2.1.trans (Set.subset_insert _ _),
      Set.insert_subset hK' hU.2.2⟩ (by ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]; grind)
    exact hK.1 (this.subset (.inl rfl))

theorem determinesIn_interval_iff_of_boundary {L H U D : Set α} (hU : U ∈ Interval L H)
    (h1 : ∀ x ∈ U, x ∉ L → ∃ m ∈ minimals U, m ≤ x) (h2 : ∀ x ∉ U, x ∈ H → ∃ n ∈ maximalsCompl U, x ≤ n) :
    DeterminesIn (Interval L H) D U ↔
      (∀ m ∈ minimals U, m ∉ L → m ∈ D) ∧ ∀ n ∈ maximalsCompl U, n ∈ H → n ∈ D := by
  refine ⟨mem_of_determinesIn_interval hU, fun ⟨hm, hn⟩ V ⟨hV, hLV, hVH⟩ he =>
    Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra hxU
    obtain ⟨n, hn', hle⟩ := h2 x hxU (hVH hx)
    exact hn'.1 (he.subset ⟨hV hle hx, hn n hn' (hVH (hV hle hx))⟩).1
  · by_contra hxV
    obtain ⟨m, hm', hle⟩ := h1 x hx fun h => hxV (hLV h)
    exact hxV (hV hle (by_contra fun hmV => hmV (he.superset ⟨hm'.1, hm m hm' fun h => hmV (hLV h)⟩).1))

theorem determinesIn_interval_iff [Finite α] {L H U D : Set α} (hU : U ∈ Interval L H) :
    DeterminesIn (Interval L H) D U ↔
      (∀ m ∈ minimals U, m ∉ L → m ∈ D) ∧ (∀ n ∈ maximalsCompl U, n ∈ H → n ∈ D) :=
  determinesIn_interval_iff_of_boundary hU (fun _ h _ => exists_minimal_le_of_mem h)
    fun _ h _ => exists_le_maximal_of_not_mem h

theorem interval_empty_univ : Interval (∅ : Set α) Set.univ = {V | IsUpperSet V} := by
  ext V
  simp [Interval]

theorem boundary_subset_of_determines {U D : Set α} (hU : IsUpperSet U) (h : Determines D U) : boundary U ⊆ D := by
  have := mem_of_determinesIn_interval (L := ∅) (H := Set.univ) ⟨hU, Set.empty_subset _, Set.subset_univ _⟩
    (by rwa [interval_empty_univ])
  exact Set.union_subset (fun m h => this.1 m h id) fun n h => this.2 n h trivial

theorem eq_of_agree_on_boundary {U V : Set α} (h1 : ∀ x ∈ U, ∃ m ∈ minimals U, m ≤ x)
    (h2 : ∀ x ∉ U, ∃ n ∈ maximalsCompl U, x ≤ n) (hV : IsUpperSet V)
    (hmin : ∀ m ∈ minimals U, m ∈ V) (hmax : ∀ n ∈ maximalsCompl U, n ∉ V) : U = V := by
  ext x
  refine ⟨fun hx => let ⟨m, hm, hle⟩ := h1 x hx; hV hle (hmin m hm), fun hx => by_contra fun hn => ?_⟩
  obtain ⟨n, hn, hle⟩ := h2 x hn
  exact hmax n hn (hV hle hx)

theorem determines_iff_of_boundary {U D : Set α} (hU : IsUpperSet U) (h1 : ∀ x ∈ U, ∃ m ∈ minimals U, m ≤ x)
    (h2 : ∀ x ∉ U, ∃ n ∈ maximalsCompl U, x ≤ n) : Determines D U ↔ boundary U ⊆ D := by
  rw [Determines, ← interval_empty_univ, determinesIn_interval_iff_of_boundary
    ⟨hU, Set.empty_subset _, Set.subset_univ _⟩ (fun x h _ => h1 x h) fun x h _ => h2 x h]
  simp [boundary, Set.subset_def, or_imp, forall_and]

theorem minimals_inj [WellFoundedLT α] {U V : Set α} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    minimals U = minimals V ↔ U = V := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key {U : Set α} (hU : IsUpperSet U) : U = upperClosure (minimals U) := by
    ext x
    exact ⟨fun hx => let ⟨m, h, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) x hx; ⟨m, hm, h⟩,
      fun ⟨m, hm, h⟩ => hU h hm.1⟩
  rw [key hU, key hV, h]

theorem maximalsCompl_inj [WellFoundedGT α] {U V : Set α} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    maximalsCompl U = maximalsCompl V ↔ U = V := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key {U : Set α} (hU : IsUpperSet U) : Uᶜ = lowerClosure (maximalsCompl U) := by
    ext x
    exact ⟨fun hx => let ⟨m, h, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ Uᶜ) x hx; ⟨m, hm, h⟩,
      fun ⟨m, hm, h⟩ hx => hm.1 (hU h hx)⟩
  exact compl_injective ((key hU).trans (h ▸ (key hV).symm))

theorem determines_iff [Finite α] {U D : Set α} (hU : IsUpperSet U) :
    Determines D U ↔ boundary U ⊆ D :=
  determines_iff_of_boundary hU (fun _ => exists_minimal_le_of_mem) fun _ => exists_le_maximal_of_not_mem

theorem determines_boundary [Finite α] {U : Set α} (hU : IsUpperSet U) :
    Determines (boundary U) U :=
  (determines_iff hU).2 subset_rfl

end Poset

/-! ## Blocker duality in a Boolean algebra -/

section BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

theorem forall_not_disjoint_iff {U : Set B} (hU : IsUpperSet U) (T : B) : (∀ S ∈ U, ¬ Disjoint S T) ↔ Tᶜ ∉ U :=
  ⟨fun h hT => h _ hT disjoint_compl_left, fun h _ hS hd => h (hU hd.le_compl_right hS)⟩

theorem maximal_notMem_iff_minimal_compl {U : Set B} (hU : IsUpperSet U) (n : B) :
    Maximal (· ∉ U) n ↔ Minimal (fun T => ∀ S ∈ U, ¬ Disjoint S T) nᶜ := by
  simp only [forall_not_disjoint_iff hU]
  refine ⟨fun h => ⟨by simpa using h.1, fun T hT hTn => ?_⟩, fun h => ⟨by simpa using h.1, fun T hT hnT => ?_⟩⟩
  · exact compl_le_of_compl_le (h.2 hT (le_compl_comm.1 hTn))
  · exact compl_le_compl_iff_le.1 (h.2 (show Tᶜᶜ ∉ U by simpa using hT) (compl_le_compl hnT))

theorem exists_minimal_atom_le_iff {E : Set B} {a : B} (ha : IsAtom a)
    (h1 : ∀ e ∈ E, ∃ m, Minimal (· ∈ E) m ∧ m ≤ e)
    (h2 : ∀ T, (∀ e ∈ E, ¬ Disjoint e T) → ∃ m, Minimal (fun T => ∀ e ∈ E, ¬ Disjoint e T) m ∧ m ≤ T) :
    (∃ e, Minimal (· ∈ E) e ∧ a ≤ e) ↔ ∃ T, Minimal (fun T => ∀ e ∈ E, ¬ Disjoint e T) T ∧ a ≤ T := by
  have no (x : B) : ¬ a ≤ x \ a := fun h => ha.1 (disjoint_self.1 (disjoint_sdiff_self_left.mono_left h))
  have get {x y : B} (h : ¬ Disjoint x y) (hd : Disjoint x (y \ a)) : a ≤ x ⊓ y := by
    have hle : x ⊓ y ≤ a := by
      rw [← sdiff_eq_bot_iff, inf_sdiff_assoc]; exact hd.eq_bot
    exact ((ha.le_iff.1 hle).resolve_left fun e => h (disjoint_iff.2 e)).ge
  constructor
  · rintro ⟨e, he, hae⟩
    obtain ⟨T, hT, hle⟩ := h2 (e \ a)ᶜ fun e' he' hd => by
      have h := disjoint_compl_right_iff.1 hd
      exact no e (hae.trans ((he.2 he' (h.trans sdiff_le)).trans h))
    refine ⟨T, hT, (get (x := T) (y := e) (fun h => hT.1 e he.1 h.symm) ?_).trans inf_le_left⟩
    exact disjoint_compl_left.mono_left hle
  · rintro ⟨T, hT, haT⟩
    have : ¬ ∀ e ∈ E, ¬ Disjoint e (T \ a) := fun h => no T (haT.trans (hT.2 h sdiff_le))
    push Not at this
    obtain ⟨e', he', hd⟩ := this
    obtain ⟨e, he, hle⟩ := h1 e' he'
    exact ⟨e, he, (get (hT.1 e he.1) (hd.mono_left hle)).trans inf_le_left⟩

end BooleanAlgebra

/-! ## Transversals of a family of sets -/

section Blocker

variable {β : Type*}

/-- The transversal (blocker) family of `U`: sets meeting every member of `U`. -/
def blocker (U : Set (Set β)) : Set (Set β) := {T | ∀ S ∈ U, (S ∩ T).Nonempty}

theorem mem_blocker_iff {U : Set (Set β)} (hU : IsUpperSet U) (T : Set β) :
    T ∈ blocker U ↔ Tᶜ ∉ U := by
  simpa only [Set.not_disjoint_iff_nonempty_inter, blocker] using! forall_not_disjoint_iff hU T

theorem blocker_eq {U : Set (Set β)} (hU : IsUpperSet U) : blocker U = {T | Tᶜ ∉ U} := by
  ext T; exact mem_blocker_iff hU T

theorem isUpperSet_blocker (U : Set (Set β)) : IsUpperSet (blocker U) := by
  intro T T' hTT' hT S hS
  obtain ⟨x, hxS, hxT⟩ := hT S hS
  exact ⟨x, hxS, hTT' hxT⟩

theorem maximal_compl_iff_minimal_blocker {U : Set (Set β)} (hU : IsUpperSet U) (n : Set β) :
    Maximal (· ∉ U) n ↔ Minimal (· ∈ blocker U) nᶜ := by
  simpa only [Set.not_disjoint_iff_nonempty_inter, blocker] using! maximal_notMem_iff_minimal_compl hU n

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

theorem blocker_blocker {U : Set (Set β)} (hU : IsUpperSet U) : blocker (blocker U) = U := by
  ext T
  rw [mem_blocker_iff (isUpperSet_blocker U), mem_blocker_iff hU, compl_compl, not_not]

end Blocker

/-! ## The class `R₈` on three premises is an interval class -/

section R8

open Support.Comparisons (F3 R₈)

/-- Lower end: the upper closure of the pairs, i.e. the sets with at least two premises. -/
def L₈ : Set F3 := {K | ∃ P ⊆ K, P.card = 2}

/-- Upper end: everything except `∅`. -/
def H₈ : Set F3 := {K | K ≠ ∅}

theorem mem_L₈_iff (K : F3) : K ∈ L₈ ↔ 2 ≤ K.card := by
  constructor
  · rintro ⟨P, hPK, hP⟩; exact hP ▸ Finset.card_le_card hPK
  · intro h; exact Finset.exists_subset_card_eq h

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

end R8

end Cascade.Family.UpperSets.Boundary
