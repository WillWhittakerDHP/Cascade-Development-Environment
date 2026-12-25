import Mathlib.Data.Set.Lattice
import CascadeMemory.Withdrawal.Infinite

/-!
# The grounds of a union of families

Let `U a` be families of sets, one for each label `a`.  A ground of the union `⋃ a, U a` is a ground of some `U a`
(`grounds_iUnion_subset`), and even a minimal one among the grounds of all of them (`grounds_iUnion_subset_grounds`).
`grounds_iUnion_eq_iff` says when the converse holds; it can fail (`grounds_iUnion_ne`).

`LabelledComplete U C` says that every member of the union inside `C` contains a ground of some `U a`.

* It follows from completeness of the union (`LabelledComplete.of_union`) and from completeness of every `U a`
  (`LabelledComplete.of_each`), and can hold where both fail (`labelledComplete_neither`).
* It makes the grounds of the union the minimal members among the grounds of all `U a` (`LabelledComplete.grounds_eq`),
  and is not necessary for that (`infSets_eq_not_labelledComplete`).
* For upward-closed `U a` it says that membership in the union, inside `C`, is read from the grounds of the `U a`
  (`labelledComplete_iff`); then membership survives a withdrawal exactly when some ground of some `U a` avoids it
  (`LabelledComplete.survives_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

variable {α A : Type} {U : A → Set (Set α)} {C : Set α}

theorem grounds_iUnion_subset : Grounds (⋃ a, U a) C ⊆ ⋃ a, Grounds (U a) C := by
  rintro S ⟨hSC, hS, hmin⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hS
  exact Set.mem_iUnion.2 ⟨a, hSC, ha, fun T hT hTa => hmin T hT (Set.mem_iUnion.2 ⟨a, hTa⟩)⟩

theorem grounds_iUnion_subset_grounds : Grounds (⋃ a, U a) C ⊆ Grounds (⋃ a, Grounds (U a) C) C :=
  fun _ hS => ⟨hS.1, grounds_iUnion_subset hS, fun T hT hTU => hS.2.2 T hT <| by
    obtain ⟨a, h⟩ := Set.mem_iUnion.1 hTU
    exact Set.mem_iUnion.2 ⟨a, h.2.1⟩⟩

theorem grounds_iUnion_eq_iff :
    Grounds (⋃ a, U a) C = Grounds (⋃ a, Grounds (U a) C) C ↔
      ∀ S ∈ Grounds (⋃ a, Grounds (U a) C) C, ∀ T ⊂ S, T ∈ ⋃ a, U a → ∃ N ∈ ⋃ a, Grounds (U a) C, N ⊆ T := by
  constructor
  · exact fun h S hS T hT hTD => ((h ▸ hS : S ∈ Grounds (⋃ a, U a) C).2.2 T hT hTD).elim
  · refine fun h => grounds_iUnion_subset_grounds.antisymm fun S hS => ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hS.2.1
    refine ⟨hS.1, Set.mem_iUnion.2 ⟨a, ha.2.1⟩, fun T hT hTD => ?_⟩
    obtain ⟨N, hN, hNT⟩ := h S hS T hT hTD
    exact hS.2.2 N (hNT.trans_ssubset hT) hN

/-- Every member of the union inside `C` contains a ground of some member family. -/
def LabelledComplete (U : A → Set (Set α)) (C : Set α) : Prop :=
  ∀ T ⊆ C, T ∈ ⋃ a, U a → ∃ N ∈ ⋃ a, Grounds (U a) C, N ⊆ T

theorem LabelledComplete.of_union (h : MinComplete (⋃ a, U a) C) : LabelledComplete U C := fun T hT hTU => by
  obtain ⟨N, hNT, hN⟩ := h T hT hTU
  exact ⟨N, grounds_iUnion_subset ⟨hNT.trans hT, hN⟩, hNT⟩

theorem LabelledComplete.of_each (h : ∀ a, MinComplete (U a) C) : LabelledComplete U C := fun T hT hTU => by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hTU
  obtain ⟨N, hNT, hN⟩ := h a T hT ha
  exact ⟨N, Set.mem_iUnion.2 ⟨a, hNT.trans hT, hN⟩, hNT⟩

theorem LabelledComplete.grounds_eq (h : LabelledComplete U C) :
    Grounds (⋃ a, U a) C = Grounds (⋃ a, Grounds (U a) C) C :=
  grounds_iUnion_eq_iff.2 fun _ hS T hT => h T (hT.subset.trans hS.1)

theorem labelledComplete_iff (hU : ∀ a, IsUpperSet (U a)) :
    LabelledComplete U C ↔ ∀ S ⊆ C, S ∈ ⋃ a, U a ↔ ∃ a, ∃ N ∈ Grounds (U a) C, N ⊆ S := by
  constructor
  · intro h S hS
    refine ⟨fun hSU => ?_, fun ⟨a, N, hN, hNS⟩ => Set.mem_iUnion.2 ⟨a, hU a hNS hN.2.1⟩⟩
    obtain ⟨N, hN, hNS⟩ := h S hS hSU
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hN
    exact ⟨a, N, ha, hNS⟩
  · intro h T hT hTU
    obtain ⟨a, N, hN, hNT⟩ := (h T hT).1 hTU
    exact ⟨N, Set.mem_iUnion.2 ⟨a, hN⟩, hNT⟩

theorem LabelledComplete.survives_iff (hU : ∀ a, IsUpperSet (U a)) (h : LabelledComplete U C) (Y : Set α) :
    C \ Y ∈ ⋃ a, U a ↔ ∃ a, ∃ N ∈ Grounds (U a) C, Disjoint N Y := by
  rw [(labelledComplete_iff hU).1 h _ Set.sdiff_subset]
  exact exists_congr fun a => exists_congr fun N => and_congr_right fun hN =>
    Set.subset_sdiff.trans (and_iff_right hN.1)

/-! ## Separating examples -/

/-- `some n ↦` the sets containing every natural from `n` on; `none ↦` the union of these families. -/
def tailsOrUnion : Option ℕ → Set (Set ℕ)
  | none => ⋃ n, tails n
  | some n => tails n

theorem iUnion_tailsOrUnion : ⋃ a, tailsOrUnion a = ⋃ n, tails n := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun a => ?_) (Set.subset_iUnion tailsOrUnion none)
  cases a with
  | none => exact subset_rfl
  | some n => exact Set.subset_iUnion tails n

theorem labelledComplete_neither :
    LabelledComplete tailsOrUnion Set.univ ∧ ¬ MinComplete (⋃ a, tailsOrUnion a) Set.univ ∧
      ¬ ∀ a, MinComplete (tailsOrUnion a) Set.univ := by
  refine ⟨fun T _ hT => ?_, ?_, fun h => parts_complete_union_not.2 (h none)⟩
  · rw [iUnion_tailsOrUnion] at hT
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hT
    exact ⟨Set.Ici n, Set.mem_iUnion.2 ⟨some n, Set.subset_univ _, isGround_tails n⟩, hn⟩
  · rw [iUnion_tailsOrUnion]; exact parts_complete_union_not.2

theorem infSets_eq_not_labelledComplete :
    Grounds (⋃ _ : Unit, infSets) Set.univ = Grounds (⋃ _ : Unit, Grounds infSets Set.univ) Set.univ ∧
      ¬ LabelledComplete (fun _ : Unit => infSets) Set.univ := by
  constructor
  · simp only [Set.iUnion_const, grounds_infSets]
    exact (Set.eq_empty_of_forall_notMem fun S (hS : S ∈ Grounds ∅ Set.univ) => hS.2.1).symm
  · intro h
    obtain ⟨N, hN, -⟩ := h Set.univ subset_rfl (Set.mem_iUnion.2 ⟨(), Set.infinite_univ⟩)
    simp [grounds_infSets] at hN

theorem grounds_iUnion_ne :
    let U : Bool → Set (Set ℕ) := fun b => if b then {Set.univ} else infSets
    (∀ b, IsUpperSet (U b)) ∧ Set.univ ∈ Grounds (⋃ a, Grounds (U a) Set.univ) Set.univ ∧
      Set.univ ∉ Grounds (⋃ a, U a) Set.univ := by
  intro U
  refine ⟨fun b => ?_, ⟨subset_rfl, Set.mem_iUnion.2 ⟨true, subset_rfl, rfl, fun T hT h => hT.ne h⟩,
    fun T hT h => ?_⟩, fun h => ?_⟩
  · cases b
    · exact isUpperSet_infSets
    · exact fun S T hST (hS : S = Set.univ) => Set.univ_subset_iff.1 (hS ▸ hST)
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 h
    cases b
    · exact not_isGround_infSets T hb.2
    · exact hT.ne hb.2.1
  · exact h.2.2 (Set.univ \ {0}) (Set.sdiff_singleton_ssubset.2 trivial)
      (Set.mem_iUnion.2 ⟨false, Set.infinite_univ.sdiff (Set.finite_singleton 0)⟩)

end Cascade.Withdrawal
