import Mathlib.Order.SetNotation
import Research.Memory.Corpus.Withdrawal.Core

/-!
# Withdrawal · the infinite obstruction

The family of infinite sets of naturals is upward closed and has no ground.  So nothing can be read from
its grounds: the stock is a member, nothing is withdrawn, and no ground avoids the withdrawal.  Two further
families show that completeness of a union and completeness of its parts are independent.
-/

namespace Corpus.Withdrawal

/-- The infinite sets of naturals. -/
def infSets : Set (Set ℕ) := {S | S.Infinite}

theorem isUpperSet_infSets : IsUpperSet infSets := fun _ _ h hS => hS.mono h

/-- **No ground**: an infinite set stays infinite after losing a point. -/
theorem not_isGround_infSets (S : Set ℕ) : ¬ IsGround infSets S := by
  rintro ⟨hS, hmin⟩
  obtain ⟨p, hp⟩ := hS.nonempty
  exact hmin (S \ {p}) (Set.sdiff_singleton_ssubset.2 hp) (Set.Infinite.sdiff hS (Set.finite_singleton p))

theorem grounds_infSets (C : Set ℕ) : Grounds infSets C = ∅ :=
  Set.eq_empty_of_forall_notMem fun S hS => not_isGround_infSets S hS.2

/-- **The criterion fails without completeness.**  Withdrawing nothing keeps membership, and no ground
avoids the (empty) withdrawal. -/
theorem survives_fails_infinite :
    IsUpperSet infSets ∧ (Set.univ \ ∅ : Set ℕ) ∈ infSets ∧
      ¬ ∃ S ∈ Grounds infSets Set.univ, Disjoint S (∅ : Set ℕ) := by
  refine ⟨isUpperSet_infSets, ?_, ?_⟩
  · rw [Set.sdiff_empty]; exact Set.infinite_univ
  · rintro ⟨S, hS, -⟩; exact not_isGround_infSets S hS.2

theorem not_minComplete_infSets : ¬ MinComplete infSets Set.univ := fun hc =>
  survives_fails_infinite.2.2 ((survives_iff isUpperSet_infSets hc ∅).1 survives_fails_infinite.2.1)

/-! ## Completeness of a union and of its parts are independent -/

/-- `tails n`: the sets containing every natural from `n` on. -/
def tails (n : ℕ) : Set (Set ℕ) := {S | Set.Ici n ⊆ S}

theorem isUpperSet_tails (n : ℕ) : IsUpperSet (tails n) := fun _ _ h hS => hS.trans h

theorem isGround_tails (n : ℕ) : IsGround (tails n) (Set.Ici n) :=
  ⟨(subset_rfl : Set.Ici n ⊆ Set.Ici n), fun _ hT hTU => hT.2 hTU⟩

/-- Every member of `tails n` is infinite. -/
theorem infinite_of_mem_tails {n : ℕ} {S : Set ℕ} (hS : S ∈ tails n) : S.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => n + k) (fun _ _ h => Nat.add_left_cancel h)
    fun k => hS (Set.mem_Ici.2 (Nat.le_add_right n k))

/-- **Complete, not compact.**  For every `n` the family `tails n` is not compact. -/
theorem not_compact_tails (n : ℕ) : ¬ Compact (tails n) := fun hc => by
  obtain ⟨T₀, -, hfin, hT₀⟩ := hc (Set.Ici n) (isGround_tails n).1
  exact infinite_of_mem_tails hT₀ hfin

/-- **Each part complete, the union not.**  Every `tails n` has the ground `Ici n` below each member; the
union over `n` has no ground at all. -/
theorem parts_complete_union_not :
    (∀ n, MinComplete (tails n) Set.univ) ∧ ¬ MinComplete (⋃ n, tails n) Set.univ := by
  refine ⟨fun n T _ hT => ⟨Set.Ici n, hT, isGround_tails n⟩, fun hc => ?_⟩
  obtain ⟨S, -, hS, hmin⟩ := hc Set.univ subset_rfl (Set.mem_iUnion.2 ⟨0, Set.subset_univ _⟩)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hS
  refine hmin (S \ {n}) (Set.sdiff_singleton_ssubset.2 (hn (Set.mem_Ici.2 le_rfl))) (Set.mem_iUnion.2 ⟨n + 1, ?_⟩)
  intro m hm
  have hm' : n + 1 ≤ m := hm
  exact ⟨hn (Set.mem_Ici.2 (by omega)), fun h => by simp at h; omega⟩

/-- `nonemptyOrInf b`: the nonempty sets (`b = true`) or the infinite sets (`b = false`). -/
def nonemptyOrInf (b : Bool) : Set (Set ℕ) := if b then {S | S.Nonempty} else infSets

/-- **The union complete, a part not.**  The union is the family of nonempty sets, whose grounds are the
singletons; the part `false` is `infSets`. -/
theorem union_complete_part_not :
    MinComplete (⋃ b, nonemptyOrInf b) Set.univ ∧ ¬ MinComplete (nonemptyOrInf false) Set.univ := by
  refine ⟨fun T _ hT => ?_, not_minComplete_infSets⟩
  have hne : T.Nonempty := by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hT
    cases b
    · exact Set.Infinite.nonempty hb
    · exact hb
  obtain ⟨x, hx⟩ := hne
  refine ⟨{x}, Set.singleton_subset_iff.2 hx, Set.mem_iUnion.2 ⟨true, Set.singleton_nonempty x⟩, ?_⟩
  intro V hV hVU
  have hVne : V.Nonempty := by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hVU
    cases b
    · exact Set.Infinite.nonempty hb
    · exact hb
  obtain ⟨y, hy⟩ := hVne
  have hyx : y = x := hV.1 hy
  exact hV.2 (fun z hz => by rw [Set.mem_singleton_iff.1 hz, ← hyx]; exact hy)

end Corpus.Withdrawal
