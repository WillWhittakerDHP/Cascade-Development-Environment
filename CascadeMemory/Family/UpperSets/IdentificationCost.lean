import CascadeMemory.Family.UpperSets.AdaptiveComparisons
import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Support.Relevance.ExponentiallyManySets

/-!
# The cost of identifying an upper set by chosen comparisons

A run that identifies `U` among all upper sets asks at least `|Min U| + |Max Uᶜ|` comparisons (`boundary_subset_asked`).
This can be exponential in `|Min U|` alone (`ncard_containing_pair`), and no strategy stays within a constant factor of
it on every `U`: on the subsets of an `n`-set the factor is at least `(log₂ n) / 2` (`le_two_pow_of_identifiesWithin`).

On a chain every boundary has at most two members, while identifying one of the `m + 1` upper sets of `m` elements takes
at least `log₂ (m + 1)` comparisons (`chain_cost`).  In a class that is not an interval class a least determining set
need not be unique nor meet the boundary (`determinesIn_pair_not_unique`).
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Boundary Settling Settling.BlockSensitivity
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

theorem encard_leaf_le {ι X Y : Type} (t : ι → X → Prop) : ∀ (σ : Tree ι Prop Y) (n : ℕ),
    (leaf t σ '' {x | (branch t σ x).length ≤ n}).encard ≤ 2 ^ n
  | .done y, n => by
    refine (Set.encard_le_encard (t := {y}) (by rintro _ ⟨x, -, rfl⟩; rfl)).trans ?_
    rw [Set.encard_singleton]
    exact one_le_pow₀ (by norm_num)
  | .ask i k, 0 => by simp [branch, Tree.path]
  | .ask i k, n + 1 => by
    have h : leaf t (.ask i k) '' {x | (branch t (.ask i k) x).length ≤ n + 1} ⊆
        leaf t (k True) '' {x | (branch t (k True) x).length ≤ n} ∪
          leaf t (k False) '' {x | (branch t (k False) x).length ≤ n} := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hi : t i x
      · exact .inl ⟨x, by simpa [branch, Tree.path, hi] using hx, by simp [leaf, Tree.run, hi]⟩
      · exact .inr ⟨x, by simpa [branch, Tree.path, hi] using hx, by simp [leaf, Tree.run, hi]⟩
    refine (Set.encard_le_encard h).trans ((Set.encard_union_le _ _).trans ?_)
    rw [pow_succ, mul_two]
    exact add_le_add (encard_leaf_le t _ n) (encard_leaf_le t _ n)

theorem encard_le_two_pow {X : Type} {C : Set (Set X)} {σ : Tree X Prop (Set X)}
    (hσ : settles (fun U y => U = y) (fun K U => K ∈ U) σ C) {n : ℕ}
    (hn : ∀ U ∈ C, (branch (fun K U => K ∈ U) σ U).length ≤ n) : C.encard ≤ 2 ^ n :=
  (Set.encard_le_encard (t := leaf (fun K U => K ∈ U) σ '' {U | (branch (fun K U => K ∈ U) σ U).length ≤ n})
    fun U hU => ⟨U, hn U hU, ((settles_iff_run _ _ σ C).1 hσ U hU).symm⟩).trans (encard_leaf_le _ σ n)

/-- For every `n` some strategy identifies each upper set `U` of subsets of an `n`-set with at most
`f n * (|Min U| + |Max Uᶜ|)` comparisons. -/
def IdentifiesWithin (f : ℕ → ℕ) : Prop :=
  ∀ n, ∃ σ : Tree (Set (Fin n)) Prop (Set (Set (Fin n))),
    settles (fun U y => U = y) (fun K U => K ∈ U) σ {U | IsUpperSet U} ∧
      ∀ U, IsUpperSet U →
        (branch (fun K U => K ∈ U) σ U).length ≤ f n * ((minimals U).ncard + (maximalsCompl U).ncard)

theorem boundary_mem {α : Type*} (a : α) :
    minimals {K : Set α | a ∈ K} = {{a}} ∧ maximalsCompl {K : Set α | a ∈ K} = {{a}ᶜ} := by
  constructor <;> ext K
  · refine ⟨fun h => Set.Subset.antisymm (h.2 (Set.mem_singleton a : {a} ∈ {K : Set α | a ∈ K}) (by simpa using h.1))
      (by simpa using h.1), ?_⟩
    rintro rfl
    exact ⟨rfl, fun L hL _ => by simpa using hL⟩
  · refine ⟨fun h => Set.Subset.antisymm (by simpa using h.1) (h.2 (by simp : {a}ᶜ ∉ {K : Set α | a ∈ K})
      (by simpa using h.1)), ?_⟩
    rintro rfl
    exact ⟨by simp, fun L hL _ => by simpa using hL⟩

theorem le_two_pow_of_identifiesWithin {f : ℕ → ℕ} (h : IdentifiesWithin f) (n : ℕ) : n ≤ 2 ^ (2 * f n) := by
  obtain ⟨σ, hσ, hb⟩ := h n
  have hup (i : Fin n) : IsUpperSet {K : Set (Fin n) | i ∈ K} := fun _ _ hle hi => hle hi
  have := encard_le_two_pow (C := Set.range fun i : Fin n => {K : Set (Fin n) | i ∈ K}) (n := 2 * f n)
    (settles_mono _ _ σ (by rintro _ ⟨i, rfl⟩; exact hup i) hσ) (by
      rintro _ ⟨i, rfl⟩
      simpa [boundary_mem, mul_comm] using hb _ (hup i))
  rw [← Set.image_univ, Function.Injective.encard_image fun i j hij => by
    simpa using (Set.ext_iff.1 hij {j}).2 rfl, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact_mod_cast this

theorem not_identifiesWithin_const (c : ℕ) : ¬ IdentifiesWithin fun _ => c := fun h =>
  absurd (le_two_pow_of_identifiesWithin h (2 ^ (2 * c) + 1)) (by simp)

def identifiesWithin_log : Wanted := ⟨∃ c, IdentifiesWithin fun n => c * (Nat.log 2 n + 1)⟩

def interval_worst_case : Wanted := ⟨∀ (n m : ℕ) (L H : Set (Set (Fin n))),
  (∀ U ∈ Interval L H, ({K ∈ minimals U | K ∉ L} ∪ {K ∈ maximalsCompl U | K ∈ H}).ncard ≤ m) →
    Settleable (fun U y => U = y) (fun K U => K ∈ U) Set.univ m (Interval L H)⟩

theorem chain_cost :
    (∀ {α : Type} [LinearOrder α] (U : Set α), (boundary U).encard ≤ 2) ∧
      ∀ m n, Settleable (fun U y => U = y) (fun K U => K ∈ U) Set.univ n {U : Set (Fin m) | IsUpperSet U} →
        m + 1 ≤ 2 ^ n := by
  constructor
  · intro α _ U
    have h1 : (minimals U).Subsingleton := fun a ha b hb => (le_total a b).elim
      (fun h => le_antisymm h (hb.2 ha.1 h)) fun h => le_antisymm (ha.2 hb.1 h) h
    have h2 : (maximalsCompl U).Subsingleton := fun a ha b hb => (le_total a b).elim
      (fun h => le_antisymm h (ha.2 hb.1 h)) fun h => le_antisymm (hb.2 ha.1 h) h
    exact (Set.encard_union_le _ _).trans
      ((add_le_add (Set.encard_le_one_iff_subsingleton.2 h1) (Set.encard_le_one_iff_subsingleton.2 h2)).trans
        (by norm_num))
  · rintro m n ⟨σ, hw, hσ⟩
    have := (Set.encard_le_encard (s := Set.range fun i : Fin (m + 1) => {x : Fin m | i ≤ x.castSucc}) (by
      rintro _ ⟨i, rfl⟩ a b hab ha; exact le_trans ha (Fin.castSucc_le_castSucc_iff.2 hab))).trans
        (encard_le_two_pow hσ fun U _ => (branch_within _ _ σ n U hw).1)
    rw [← Set.image_univ, Function.Injective.encard_image (fun i j hij => by
      have h (x : Fin m) : i ≤ x.castSucc ↔ j ≤ x.castSucc := Set.ext_iff.1 hij x
      refine le_antisymm ?_ ?_
      · induction j using Fin.lastCases with
        | last => exact Fin.le_last i
        | cast j => exact (h j).2 le_rfl
      · induction i using Fin.lastCases with
        | last => exact Fin.le_last j
        | cast i => exact (h i).1 le_rfl), Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this

theorem ncard_containing_pair {J : Type} [Fintype J] :
    let U := {S : Set (J × Bool) | ∃ j, ∀ b, (j, b) ∈ S}
    (minimals U).ncard = Fintype.card J ∧ (minimals (blocker U)).ncard = 2 ^ Fintype.card J ∧
      (maximalsCompl U).ncard = 2 ^ Fintype.card J := by
  intro U
  have hU : IsUpperSet U := fun S T h ⟨j, hj⟩ => ⟨j, fun b => h (hj b)⟩
  let p (j : J) : Set (J × Bool) := {x | x.1 = j}
  have hp {S : Set (J × Bool)} {j : J} : p j ⊆ S ↔ ∀ b, (j, b) ∈ S :=
    ⟨fun h b => h rfl, by rintro h ⟨_, b⟩ rfl; exact h b⟩
  have hmin : minimals U = Set.range p := by
    ext S
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      exact ⟨j, Set.Subset.antisymm (hp.2 hj) (h ⟨j, fun _ => rfl⟩ (hp.2 hj))⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, fun _ => rfl⟩, fun T ⟨k, hk⟩ hT => ?_⟩
      obtain rfl : k = j := hT (hk true)
      exact hp.2 hk
  have hb : (minimals (blocker U)).ncard = 2 ^ Fintype.card J := by
    rw [← (Support.Relevance.Limits.CoordinatePairs.ncard (J := J)).2]
    congr 1
    ext S
    have h (S : Set (J × Bool)) : S ∈ blocker U ↔ ∀ j, ∃ b, (j, b) ∈ S := by
      rw [mem_blocker_iff hU]; simp only [U, Set.mem_setOf_eq, Set.mem_compl_iff]; push Not; rfl
    simp only [minimals, Set.mem_setOf_eq, Set.minimal_iff_forall_ssubset, h, Support.Relevance.MinDet,
      Support.Relevance.Limits.CoordinatePairs.determines_iff]
  refine ⟨?_, hb, ?_⟩
  · rw [hmin, Set.ncard_range_of_injective fun i j hij => ((Set.ext_iff.1 hij (i, true)).1 rfl : i = j),
      Nat.card_eq_fintype_card]
  · rw [← hb, ← compl_image_maximalsCompl_eq_minimals_blocker hU, Set.ncard_image_of_injective _ compl_injective]

theorem determinesIn_pair_not_unique :
    (∀ D, DeterminesIn {∅, Set.univ} D (Set.univ : Set Bool) ↔ D.Nonempty) ∧
      boundary (Set.univ : Set Bool) = {false} := by
  constructor
  · intro D
    simp only [DeterminesIn, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, implies_true,
      and_true, Set.empty_inter, Set.univ_inter, Set.empty_ne_univ, imp_false, Set.nonempty_iff_ne_empty,
      ne_comm, ne_eq]
  · ext b
    simp only [boundary, minimals, maximalsCompl, Minimal, Maximal, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ,
      Set.mem_singleton_iff]
    revert b
    simp

end Cascade.Family.UpperSets
