import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Infinite

/-!
# Which results fix an upper set, without finiteness

Over a preorder, results that some upper set fits are fitted by exactly one when every point lies above a positive or
below a negative result (`existsUnique_fits_iff`).  So over any partial order the menu `T` determines the upper set `U`
among upper sets iff the results of `U` on `T` determine the result of every comparison
(`determines_iff_forall_determined`), iff every point lies in `upperClosure (T ∩ U) ∪ lowerClosure (T \ U)`
(`determines_iff_up_down`).  Over a finite order this says that `T` contains the boundary of `U`
(`Boundary.determines_iff`).

Without finiteness the boundary need not determine: on `Finset ℕ` the upper set `∅` has empty boundary and is not the
only upper set (`teaches_suff_fails_nat`).  There may be no least set of results fixing an upper set: for the infinite
sets of naturals any one result can be dropped, but not all (`no_least_determining`).

To settle the identity of a family over a class of rivals is to settle every membership bit
(`settles_id_iff_forall_settles_mem`).  A menu settles "`K₀ ∈ U`" over all upper sets iff `K₀` is on it
(`Cascade.Support.Comparisons.settles_upper_mem_iff`), so the identity is settled over all upper sets at once only by
the whole carrier.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets.Boundary

open Support.Comparisons Withdrawal

theorem existsUnique_fits_iff {X : Type} [Preorder X] {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) :
    (∃! U, IsUpperSet U ∧ Fits P N U) ↔ ∀ K, K ∈ (upperClosure P : Set X) ∪ (lowerClosure N : Set X) := by
  simp only [← determined_iff h]
  constructor
  · rintro ⟨W, -, hW⟩ K U V hU hV hfU hfV
    rw [hW U ⟨hU, hfU⟩, hW V ⟨hV, hfV⟩]
  · exact fun H => ⟨_, ⟨(upperClosure P).upper, fits_up h⟩, fun V hV =>
      Set.ext fun K => H K V _ hV.1 (upperClosure P).upper hV.2 (fits_up h)⟩

theorem agree_iff_inter_eq {X : Type*} (U V T : Set X) : (∀ K ∈ T, K ∈ U ↔ K ∈ V) ↔ V ∩ T = U ∩ T := by
  rw [Set.ext_iff]; exact forall_congr' fun K => by simp only [Set.mem_inter_iff]; tauto

theorem determines_iff_forall_determined {X : Type} [PartialOrder X] {U : Set X} (hU : IsUpperSet U) (T : Set X) :
    Determines T U ↔ ∀ K, Determined (T ∩ U) (T \ U) K := by
  have ha (V : Set X) : V ∩ T = U ∩ T ↔ Fits (T ∩ U) (T \ U) V := (agree_iff_inter_eq U V T).symm.trans agree_iff_fits
  simp only [determined_iff (results_consistent hU), ← existsUnique_fits_iff (results_consistent hU)]
  exact ⟨fun h => ⟨U, ⟨hU, (ha U).1 rfl⟩, fun V hV => h V hV.1 ((ha V).2 hV.2)⟩,
    fun h V hV he => h.unique ⟨hV, (ha V).1 he⟩ ⟨hU, (ha U).1 rfl⟩⟩

theorem determines_iff_up_down {X : Type} [PartialOrder X] {U : Set X} (hU : IsUpperSet U) (T : Set X) :
    Determines T U ↔ ∀ K, K ∈ (upperClosure (T ∩ U) : Set X) ∪ (lowerClosure (T \ U) : Set X) := by
  simp only [determines_iff_forall_determined hU, determined_iff (results_consistent hU)]

theorem settles_id_iff_forall_settles_mem {X : Type} {R : Set (Set X)} {M : Set X} :
    Settles R M id ↔ ∀ K₀, Settles R M (fun U => K₀ ∈ U) :=
  ⟨fun h K₀ U hU V hV ha => congrArg (K₀ ∈ ·) (h U hU V hV ha),
    fun h U hU V hV ha => Set.ext fun K => Iff.of_eq (h K U hU V hV ha)⟩

theorem teaches_suff_fails_nat :
    ∃ U : Set (Finset ℕ), IsUpperSet U ∧
      ({K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} : Set (Finset ℕ)) = ∅ ∧
      ∃ V : Set (Finset ℕ), IsUpperSet V ∧ V ≠ U := by
  refine ⟨∅, isUpperSet_empty, Set.eq_empty_of_forall_notMem ?_, Set.univ, isUpperSet_univ, Set.empty_ne_univ.symm⟩
  rintro K (h | h)
  · exact h.1
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset K
    exact hx (h.2 (Set.notMem_empty (insert x K)) (Finset.subset_insert x K) (Finset.mem_insert_self x K))

theorem no_least_determining :
    (∀ S : Set ℕ, Determines {S}ᶜ infSets) ∧ ¬ ∃ D, IsLeast {D | Determines D infSets} D := by
  have key (S : Set ℕ) : Determines {S}ᶜ infSets := by
    intro V hV he
    have h (T) (hT : T ≠ S) : T ∈ V ↔ T ∈ infSets := by simpa [hT] using Set.ext_iff.1 he T
    ext T
    by_cases hT : T = S
    · subst hT
      constructor
      · intro hTV
        by_contra hfin
        obtain ⟨x, hx⟩ := (Set.not_infinite.1 hfin).exists_notMem
        exact (h _ (Set.insert_ne_self.2 hx)).1 (hV (Set.subset_insert x T) hTV)
          ((Set.not_infinite.1 hfin).insert x)
      · intro hinf
        obtain ⟨x, hx⟩ := Set.Infinite.nonempty hinf
        exact hV Set.sdiff_subset ((h (T \ {x}) fun e => (e.symm.subset hx).2 rfl).2
          (Set.Infinite.sdiff hinf (Set.finite_singleton x)))
    · exact h T hT
  refine ⟨key, fun ⟨D, hD, hl⟩ => ?_⟩
  have h0 : D = ∅ := Set.eq_empty_of_forall_notMem fun S hS => hl (key S) hS rfl
  have := hD ∅ isUpperSet_empty (by simp [h0])
  exact (this.superset (Set.infinite_univ : Set.univ ∈ infSets)).elim

end Cascade.Family.UpperSets.Boundary
