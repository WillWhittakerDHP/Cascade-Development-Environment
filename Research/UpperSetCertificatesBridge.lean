import Research.UpperSetCertificates

/-!
# Bridges from `UpperSetCertificates` to B005 (duality) and B010 (comparisons)

Research Lean (not adopted), commission B013, participant formalizer-1.

The B005 and B010 modules are not on this workspace's base, so they are not imported. The few
definitions the bridges need are copied verbatim below (same bodies, same `Type` universe), with
their pinned sources:

* `IsMinU`, `IsMaxOut`: `B005.MeetFutures` at
  exp:ba8da7d37a247496f27e31da470dca1704cae3f9, `Research/B005/MeetFutures.lean`.
* `Agree`, `Settles`, `Up`, `Down`, `Fits`, `Determined`: `B010.Comparisons` at
  exp:fc9af9ec144f0a73d5aac1308ccb2f04391c2a52, `Research/B010/Comparisons.lean`.

So the theorems here are checked against these copies, not against the compiled B005/B010
declarations. Statement agreement with those declarations is textual.

Part A. `min_eq_iff_maxOut_eq` below has, word for word, the statement of
`B005.MeetFutures.min_eq_iff_maxOut_eq` (over the copied `IsMinU`, `IsMaxOut`), and is derived
from `UpperSetCertificates.eq_of_agree_on_boundary` by transport along `Finset α → Set α`.

Part B. `teaches_iff` read in B010's vocabulary: it is "the menu `T` settles the identity of `U`
among upper sets" (`teaches_iff_agree`), equivalently "every comparison's answer is determined by
`U`'s results on `T`" (`teaches_iff_forall_determined`), equivalently
`∀ K₀, K₀ ∈ Up (T ∩ U) ∪ Down (T \ U)` (`boundary_subset_iff_up_down`, the form that B010's
`determined_iff` gives pointwise). Over all upper sets at once the identity is settled only by the
whole carrier (`settles_id_iff_univ`), matching B010's `settles_upper_mem_iff` bit by bit
(`settles_id_iff_forall_settles_mem`).
-/

namespace UpperSetCertificatesBridge

open UpperSetCertificates

set_option linter.unusedSectionVars false

/-! ## Part A. B005 duality (G5) -/

section B005

/-- Verbatim copy of `B005.MeetFutures.IsMinU`. -/
def IsMinU {α : Type} (U : Set (Set α)) (S : Set α) : Prop := S ∈ U ∧ ∀ T, T ⊂ S → T ∉ U

/-- Verbatim copy of `B005.MeetFutures.IsMaxOut`. -/
def IsMaxOut {α : Type} (U : Set (Set α)) (M : Set α) : Prop := M ∉ U ∧ ∀ T, M ⊂ T → T ∈ U

section FinsetLevel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two upper sets of finsets with the same minimal members are equal; a corollary of
`eq_of_agree_on_boundary`. -/
theorem eq_of_minimal_iff {U V : Set (Finset α)} (hU : IsUpperSet U) (hV : IsUpperSet V)
    (h : ∀ S, Minimal (· ∈ U) S ↔ Minimal (· ∈ V) S) : U = V := by
  refine eq_of_agree_on_boundary hV (fun m hm => ((h m).1 hm).prop) (fun M hM hMV => ?_)
  obtain ⟨m, hmM, hm⟩ := exists_minimal_subset V hMV
  exact hM.prop (hU hmM ((h m).2 hm).prop)

/-- Two upper sets of finsets with the same maximal non-members are equal; a corollary of
`eq_of_agree_on_boundary`. -/
theorem eq_of_maximal_iff {U V : Set (Finset α)} (hU : IsUpperSet U) (hV : IsUpperSet V)
    (h : ∀ M, Maximal (· ∉ U) M ↔ Maximal (· ∉ V) M) : U = V := by
  refine eq_of_agree_on_boundary hV (fun m hm => ?_) (fun M hM => ((h M).1 hM).prop)
  by_contra hmV
  obtain ⟨M, hmM, hM⟩ := exists_maximal_supset V hmV
  exact ((h M).2 hM).prop (hU hmM hm.prop)

/-- B005's G5 duality on `Finset α`, in Mathlib's `Minimal`/`Maximal`. -/
theorem finset_min_eq_iff_maxOut_eq {U V : Set (Finset α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, Minimal (· ∈ U) S ↔ Minimal (· ∈ V) S) ↔ U = V) ∧
      ((∀ M, Maximal (· ∉ U) M ↔ Maximal (· ∉ V) M) ↔ U = V) :=
  ⟨⟨eq_of_minimal_iff hU hV, fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨eq_of_maximal_iff hU hV, fun h => h ▸ fun _ => Iff.rfl⟩⟩

end FinsetLevel

section Transport

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A family of subsets, read on finsets through the coercion. -/
def pull (U : Set (Set α)) : Set (Finset α) := {s | (↑s : Set α) ∈ U}

theorem isUpperSet_pull {U : Set (Set α)} (hU : IsUpperSet U) : IsUpperSet (pull U) :=
  fun _ _ hab ha => hU (Finset.coe_subset.2 hab) ha

theorem exists_coe (T : Set α) : ∃ t : Finset α, (↑t : Set α) = T :=
  ⟨(Set.toFinite T).toFinset, Set.Finite.coe_toFinset _⟩

theorem pull_injective {U V : Set (Set α)} (h : pull U = pull V) : U = V := by
  ext T
  obtain ⟨t, rfl⟩ := exists_coe T
  exact Set.ext_iff.1 h t

theorem isMinU_coe (U : Set (Set α)) (s : Finset α) :
    IsMinU U (↑s : Set α) ↔ Minimal (· ∈ pull U) s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hts => ?_⟩
    by_contra hst
    exact h2 (↑t : Set α) (ssubset_iff_subset_not_subset.2
      ⟨Finset.coe_subset.2 hts, fun h => hst (Finset.coe_subset.1 h)⟩) ht
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun T hT hTU => ?_⟩
    obtain ⟨t, rfl⟩ := exists_coe T
    obtain ⟨hts, hst⟩ := ssubset_iff_subset_not_subset.1 hT
    exact hst (Finset.coe_subset.2 (@h2 t hTU (Finset.coe_subset.1 hts)))

theorem isMaxOut_coe (U : Set (Set α)) (s : Finset α) :
    IsMaxOut U (↑s : Set α) ↔ Maximal (· ∉ pull U) s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hst => ?_⟩
    by_contra hts
    exact ht (h2 (↑t : Set α) (ssubset_iff_subset_not_subset.2
      ⟨Finset.coe_subset.2 hst, fun h => hts (Finset.coe_subset.1 h)⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun T hT => ?_⟩
    by_contra hTU
    obtain ⟨t, rfl⟩ := exists_coe T
    obtain ⟨hst, hts⟩ := ssubset_iff_subset_not_subset.1 hT
    exact hts (Finset.coe_subset.2 (@h2 t hTU (Finset.coe_subset.1 hst)))

theorem min_eq_iff_maxOut_eq_of_fintype {U V : Set (Set α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, IsMinU U S ↔ IsMinU V S) ↔ U = V) ∧ ((∀ M, IsMaxOut U M ↔ IsMaxOut V M) ↔ U = V) := by
  refine ⟨⟨fun h => pull_injective (eq_of_minimal_iff (isUpperSet_pull hU) (isUpperSet_pull hV)
      fun s => ?_), fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨fun h => pull_injective (eq_of_maximal_iff (isUpperSet_pull hU) (isUpperSet_pull hV)
      fun s => ?_), fun h => h ▸ fun _ => Iff.rfl⟩⟩
  · exact (isMinU_coe U s).symm.trans ((h _).trans (isMinU_coe V s))
  · exact (isMaxOut_coe U s).symm.trans ((h _).trans (isMaxOut_coe V s))

end Transport

/-- **Bridge (a).** The statement of `B005.MeetFutures.min_eq_iff_maxOut_eq` (over verbatim copies
of `IsMinU`, `IsMaxOut`), derived from `UpperSetCertificates.eq_of_agree_on_boundary`. -/
theorem min_eq_iff_maxOut_eq {α : Type} [Finite α] {U V : Set (Set α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, IsMinU U S ↔ IsMinU V S) ↔ U = V) ∧ ((∀ M, IsMaxOut U M ↔ IsMaxOut V M) ↔ U = V) := by
  haveI := Fintype.ofFinite α
  classical
  exact min_eq_iff_maxOut_eq_of_fintype hU hV

end B005

/-! ## Part B. B010 comparisons -/

section B010

section Copies

variable {X D : Type}

/-- Verbatim copy of `B010.Comparisons.Agree`. -/
def Agree (M U V : Set X) : Prop := ∀ K ∈ M, (K ∈ U ↔ K ∈ V)

/-- Verbatim copy of `B010.Comparisons.Settles`. -/
def Settles (R : Set (Set X)) (M : Set X) (d : Set X → D) : Prop :=
  ∀ U ∈ R, ∀ V ∈ R, Agree M U V → d U = d V

/-- Verbatim copy of `B010.Comparisons.Fits`. -/
def Fits (P N U : Set X) : Prop := P ⊆ U ∧ ∀ n ∈ N, n ∉ U

/-- Verbatim copy of `B010.Comparisons.Up`. -/
def Up [Preorder X] (P : Set X) : Set X := {T | ∃ p ∈ P, p ≤ T}

/-- Verbatim copy of `B010.Comparisons.Down`. -/
def Down [Preorder X] (N : Set X) : Set X := {T | ∃ n ∈ N, T ≤ n}

/-- Verbatim copy of `B010.Comparisons.Determined`. -/
def Determined [Preorder X] (P N : Set X) (K₀ : X) : Prop :=
  ∀ U V, IsUpperSet U → IsUpperSet V → Fits P N U → Fits P N V → (K₀ ∈ U ↔ K₀ ∈ V)

/-- Same statement and proof as `B010.Comparisons.agree_iff_fits`. -/
theorem agree_iff_fits {M U V : Set X} : Agree M U V ↔ Fits (M ∩ U) (M \ U) V := by
  constructor
  · intro h
    exact ⟨fun K ⟨hM, hU⟩ => (h K hM).1 hU, fun K ⟨hM, hU⟩ hV => hU ((h K hM).2 hV)⟩
  · intro h K hK
    refine ⟨fun hU => h.1 ⟨hK, hU⟩, fun hV => ?_⟩
    by_contra hU
    exact h.2 K ⟨hK, hU⟩ hV

/-- Settling the identity of the family is settling every membership bit, on any rival class. -/
theorem settles_id_iff_forall_settles_mem {R : Set (Set X)} {M : Set X} :
    Settles R M id ↔ ∀ K₀, Settles R M (fun U => K₀ ∈ U) := by
  constructor
  · intro h K₀ U hU V hV ha
    exact congrArg (K₀ ∈ ·) (h U hU V hV ha)
  · intro h U hU V hV ha
    ext K
    exact Iff.of_eq (h K U hU V hV ha)

end Copies

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Bridge (b), identity form.** `teaches_iff` in B010's words: among upper sets, every rival
agreeing with `U` on the menu `T` is `U` iff `T` contains the boundary of `U`. -/
theorem teaches_iff_agree {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V ∈ {W : Set (Finset α) | IsUpperSet W}, Agree T U V → U = V) ↔ boundary U ⊆ T := by
  rw [← teaches_iff hU T]
  constructor
  · intro h V hV ha
    exact (h V hV ha).symm
  · intro h V hV ha
    exact (h V hV ha).symm

/-- **Bridge (b), determination form.** `T` contains the boundary of `U` iff every comparison
`K₀` is `Determined` by `U`'s results on `T` (positives `T ∩ U`, negatives `T \ U`). -/
theorem teaches_iff_forall_determined {U : Set (Finset α)} (hU : IsUpperSet U)
    (T : Set (Finset α)) :
    boundary U ⊆ T ↔ ∀ K₀, Determined (T ∩ U) (T \ U) K₀ := by
  rw [← teaches_iff hU T]
  constructor
  · intro h K₀ V W hV hW hfV hfW
    have hV' : Agree T U V := agree_iff_fits.2 hfV
    have hW' : Agree T U W := agree_iff_fits.2 hfW
    rw [h V hV hV', h W hW hW']
  · intro h V hV ha
    have ha' : Agree T U V := ha
    have hfU : Fits (T ∩ U) (T \ U) U := agree_iff_fits.1 (fun _ _ => Iff.rfl)
    ext K
    exact (h K U V hU hV hfU (agree_iff_fits.1 ha')).symm

/-- **Bridge (b), closure form.** `T` contains the boundary of `U` iff every comparison lies above
a positive result or below a negative one; B010's `determined_iff` is the pointwise version of
this, for consistent results. -/
theorem boundary_subset_iff_up_down {U : Set (Finset α)} (hU : IsUpperSet U)
    (T : Set (Finset α)) :
    boundary U ⊆ T ↔ ∀ K₀, K₀ ∈ Up (T ∩ U) ∪ Down (T \ U) := by
  constructor
  · intro h K₀
    by_cases hK : K₀ ∈ U
    · obtain ⟨m, hmK, hm⟩ := exists_minimal_subset U hK
      have hmB : m ∈ boundary U := Or.inl hm
      exact Or.inl ⟨m, ⟨h hmB, hm.prop⟩, hmK⟩
    · obtain ⟨M, hKM, hM⟩ := exists_maximal_supset U hK
      have hMB : M ∈ boundary U := Or.inr hM
      exact Or.inr ⟨M, ⟨h hMB, hM.prop⟩, hKM⟩
  · intro h K hK
    rcases hK with hm | hM
    · have hm' : Minimal (· ∈ U) K := hm
      rcases h K with ⟨p, ⟨hpT, hpU⟩, hpK⟩ | ⟨n, ⟨_, hnU⟩, hKn⟩
      · have hpK' : p = K := le_antisymm hpK (hm'.2 hpU hpK)
        rw [← hpK']
        exact hpT
      · exact absurd (hU hKn hm'.prop) hnU
    · have hM' : Maximal (· ∉ U) K := hM
      rcases h K with ⟨p, ⟨_, hpU⟩, hpK⟩ | ⟨n, ⟨hnT, hnU⟩, hKn⟩
      · exact absurd (hU hpK hpU) hM'.prop
      · have hnK : n = K := le_antisymm (hM'.2 hnU hKn) hKn
        rw [← hnK]
        exact hnT

/-- **Bridge (b), global form.** Over the class of all upper sets, a menu settles the identity of
the family iff it is the whole carrier `Finset α`; by `settles_id_iff_forall_settles_mem` this is
B010's `settles_upper_mem_iff` (a menu settles "`K₀ ∈ U`" iff `K₀` is on it) for every `K₀` at
once. Derived from `teaches_iff`. -/
theorem settles_id_iff_univ (T : Set (Finset α)) :
    Settles {W : Set (Finset α) | IsUpperSet W} T id ↔ ∀ K, K ∈ T := by
  constructor
  · intro h K
    have hU : IsUpperSet {L : Finset α | K ⊆ L} := fun _ _ hab ha => Finset.Subset.trans ha hab
    have hK : K ∈ boundary {L : Finset α | K ⊆ L} :=
      Or.inl ⟨(Finset.Subset.refl K : K ⊆ K), fun L hL _ => hL⟩
    exact (teaches_iff_agree hU T).1 (fun V hV ha => h {L : Finset α | K ⊆ L} hU V hV ha) hK
  · intro h U hU V hV ha
    exact (teaches_iff_agree hU T).2 (fun K _ => h K) V hV ha

end B010

/-! ## Small examples -/

/-- On two points, the boundary of the family of all finsets is `{∅}`. -/
theorem boundary_univ_fin2 : boundary (Set.univ : Set (Finset (Fin 2))) = {∅} := by
  ext K
  constructor
  · rintro (hK | hK)
    · have hK' : Minimal (· ∈ (Set.univ : Set (Finset (Fin 2)))) K := hK
      exact Finset.subset_empty.1 (hK'.2 (Set.mem_univ ∅) (Finset.empty_subset K))
    · have hK' : Maximal (· ∉ (Set.univ : Set (Finset (Fin 2)))) K := hK
      exact absurd (Set.mem_univ K) hK'.prop
  · rintro rfl
    exact Or.inl ⟨Set.mem_univ _, fun L _ _ => Finset.empty_subset L⟩

/-- The single labelled point `∅` singles out `univ` among all upper sets on two points. -/
theorem teaches_univ_fin2 :
    ∀ V : Set (Finset (Fin 2)), IsUpperSet V →
      (∀ K ∈ ({∅} : Set (Finset (Fin 2))), K ∈ Set.univ ↔ K ∈ V) → V = Set.univ :=
  (teaches_iff isUpperSet_univ _).2 (fun K hK => by rw [boundary_univ_fin2] at hK; exact hK)

/-- Boundary case: the empty menu does not single out `univ`. -/
theorem not_teaches_univ_fin2_empty :
    ¬ ∀ V : Set (Finset (Fin 2)), IsUpperSet V →
      (∀ K ∈ (∅ : Set (Finset (Fin 2))), K ∈ Set.univ ↔ K ∈ V) → V = Set.univ := by
  rw [teaches_iff isUpperSet_univ]
  intro h
  have hmem : (∅ : Finset (Fin 2)) ∈ boundary (Set.univ : Set (Finset (Fin 2))) := by
    rw [boundary_univ_fin2]
    exact Set.mem_singleton _
  simpa using h hmem

end UpperSetCertificatesBridge
