import CascadeMemory.Withdrawal.Windows.Relaxation
import Mathlib.Data.Set.Finite.Lattice

/-!
# What a withdrawn node is relaxed to

A list of relations that covers every schema exists iff there are finitely many values or no coordinates
(`exists_covers_iff`).  For a tree of one node, withdrawn, some relation in its place gives `J D T` iff there are
finitely many values or its schema is empty (`exists_fullJoin_relax_one_iff`).

On a carrier `Γ` a withdrawn node can be given the restrictions of the members of `Γ` instead of all tuples.  The full
join then contains `Γ ∩ J D T`, and equals it iff `Γ` contains every member of `J D T` that agrees on each withdrawn
schema with some member of `Γ` (`fullJoin_relax_carrier`).  This holds if `Γ` is the join of its restrictions to the
schemas and every other node allows only restrictions of `Γ` (`fullJoin_relax_carrier_of_join`).  In general the pass is
not exact for `Γ ∩ J D T`, even at the withdrawn node: `carrier_not_exact` has the diagonal of `Bool → Bool` as carrier,
a withdrawn root that reads one coordinate and a child that reads the other.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows.Relaxation

open JoinTree TreeFamily

variable {K V : Type} {rel : List K → List (K → V)} {D : List ℕ → Bool} {T : RelTree K V}

theorem fullJoin_relax_carrier {Γ : Set (K → V)}
    (hrel : ∀ (S : List K) (u : K → V), (∃ t ∈ rel S, ∀ k ∈ S, t k = u k) ↔ ∃ g ∈ Γ, ∀ k ∈ S, g k = u k) :
    Γ ∩ Relaxation.J D T ⊆ (relax rel D T).FullJoin ∧ ((relax rel D T).FullJoin = Γ ∩ Relaxation.J D T ↔
      ∀ u ∈ Relaxation.J D T, (∀ p U, T.sub p = some U → D p = true → ∃ g ∈ Γ, ∀ k ∈ U.S, g k = u k) → u ∈ Γ) := by
  have h : Γ ∩ Relaxation.J D T ⊆ (relax rel D T).FullJoin := by
    rw [fullJoin_relax_eq]
    exact fun u hu => ⟨hu.2, fun _ U _ _ => (hrel U.S u).2 ⟨u, hu.1, fun _ _ => rfl⟩⟩
  refine ⟨h, ?_⟩
  rw [Set.Subset.antisymm_iff, and_iff_left h, fullJoin_relax_eq]
  simp only [hrel]
  exact ⟨fun h u hu hg => (h ⟨hu, hg⟩).1, fun h u hu => ⟨h u hu.1 hu.2, hu.1⟩⟩

theorem fullJoin_relax_carrier_of_join {Γ : Set (K → V)}
    (hrel : ∀ (S : List K) (u : K → V), (∃ t ∈ rel S, ∀ k ∈ S, t k = u k) ↔ ∃ g ∈ Γ, ∀ k ∈ S, g k = u k)
    (hΓ : ∀ u, (∀ p U, T.sub p = some U → ∃ g ∈ Γ, ∀ k ∈ U.S, g k = u k) → u ∈ Γ)
    (hR : ∀ p U, T.sub p = some U → D p = false → ∀ t ∈ U.R, ∃ g ∈ Γ, ∀ k ∈ U.S, g k = t k) :
    (relax rel D T).FullJoin = Γ ∩ Relaxation.J D T := by
  refine (fullJoin_relax_carrier hrel).2.2 fun u hu h => hΓ u fun p U hp => ?_
  cases hD : D p with
  | true => exact h p U hp hD
  | false =>
    obtain ⟨t, ht, e⟩ := hu p U hp hD
    obtain ⟨g, hg, e'⟩ := hR p U hp hD t ht
    exact ⟨g, hg, fun k hk => (e' k hk).trans (e k hk)⟩

theorem carrier_not_exact :
    let diag : List (Bool → Bool) := [fun _ => false, fun _ => true]
    let T : RelTree Bool Bool := ⟨[false], [], .cons [true] [fun _ => true] .nil .nil⟩
    let D : List ℕ → Bool := fun p => p == []
    T.RunningIntersection ∧ (∃ t ∈ (relax (fun _ => diag) D T).toTree.feasibleAt [], t false = false) ∧
      ∀ u ∈ Relaxation.J D T, u ∈ diag → u false = true := by
  refine ⟨by decide, by decide, fun u hu hd => ?_⟩
  obtain ⟨t, ht, h⟩ := hu [0] _ rfl rfl
  have h := h true (by simp)
  simp only [List.mem_singleton] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst ht
  rcases hd with rfl | rfl <;> simp_all

theorem exists_fullJoin_relax_one_iff (S : List K) (R : List (K → V)) :
    (∃ full : List K → List (K → V),
      (relax full (fun _ => true) ⟨S, R, .nil⟩).FullJoin = Relaxation.J (fun _ => true) ⟨S, R, .nil⟩) ↔
        Finite V ∨ S = [] := by
  classical
  simp only [fullJoin_relax_one_iff]
  constructor
  · rintro ⟨full, h⟩
    refine or_iff_not_imp_right.2 fun hS => ?_
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil S hS
    refine Set.finite_univ_iff.1 (((full S).finite_toSet.image (· k)).subset fun v _ => ?_)
    obtain ⟨t, ht, e⟩ := h fun _ => v
    exact ⟨t, ht, e k hk⟩
  · obtain _ | ⟨⟨d⟩⟩ := isEmpty_or_nonempty (K → V)
    · exact fun _ => ⟨fun _ => [], fun u => isEmptyElim u⟩
    rintro (_ | rfl)
    · have := Fintype.ofFinite V
      exact ⟨_, covers_allTuples Finset.univ.toList (by simp) d S⟩
    · exact ⟨fun _ => [d], fun _ => ⟨d, by simp⟩⟩

theorem exists_covers_iff : (∃ full : List K → List (K → V), Covers full) ↔ Finite V ∨ IsEmpty K := by
  classical
  constructor
  · rintro ⟨full, h⟩
    refine (isEmpty_or_nonempty K).symm.imp_left fun ⟨k⟩ => ?_
    exact ((exists_fullJoin_relax_one_iff [k] []).1 ⟨full, fullJoin_relax full h _ _⟩).resolve_right (by simp)
  · rintro (_ | _)
    · have := Fintype.ofFinite V
      obtain _ | ⟨⟨d⟩⟩ := isEmpty_or_nonempty (K → V)
      · exact ⟨fun _ => [], fun _ u => isEmptyElim u⟩
      · exact ⟨_, covers_allTuples Finset.univ.toList (by simp) d⟩
    · exact ⟨fun _ => [isEmptyElim], fun _ _ => ⟨_, List.mem_singleton_self _, fun k => isEmptyElim k⟩⟩

end Cascade.Withdrawal.Windows.Relaxation
