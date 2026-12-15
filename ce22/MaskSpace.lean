import Combined.PublicClass

/-!
# CE-22: the combined-cone view never enlarges the mask space

Not stated in release 1.0.1.  `UT I sh` (T-view variables) is a duplicate-free list whose members
are among those of `Uof I sh` (route-cone variables), because `es2T ⊆ es2`.  Hence
`|UT| ≤ |Uof|` and the valuation plan of the T-route scans at most as many masks
(`2 ^ |UT| ≤ 2 ^ |Uof|`).  (Order is not preserved — mask bit positions differ — so only
membership and length transfer.)
-/

namespace CE22.MaskSpace
open Cascade Prep Reduce Ops Combined Combined.Public

theorem nodup_foldl_nub {α : Type} [DecidableEq α] :
    ∀ (l acc : List α), acc.Nodup →
      (l.foldl (fun acc k => if k ∈ acc then acc else acc ++ [k]) acc).Nodup
  | [], acc, h => by simpa using h
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    apply nodup_foldl_nub l
    split
    · exact h
    · rename_i ha
      refine List.nodup_append.mpr ⟨h, List.nodup_singleton a, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact fun hxy => ha (hxy ▸ hx)

theorem nodup_nub {α : Type} [DecidableEq α] (l : List α) : (nub l).Nodup :=
  nodup_foldl_nub l [] List.nodup_nil

theorem UT_subset_Uof (I : Input) (sh : Shape) : ∀ k ∈ UT I sh, k ∈ Uof I sh := by
  intro k hk
  unfold UT at hk
  unfold Uof
  rw [mem_nub] at hk ⊢
  obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp hk
  exact List.mem_flatMap.mpr ⟨e, es2T_sub_es2 I sh e he, hk⟩

/-- **The T-view has at most as many unsettled variables as the route-cone view.** -/
theorem UT_length_le (I : Input) (sh : Shape) : (UT I sh).length ≤ (Uof I sh).length :=
  List.Nodup.length_le_of_subset (nodup_nub _) (UT_subset_Uof I sh)

theorem maskSpace_le (I : Input) (sh : Shape) : 2 ^ (UT I sh).length ≤ 2 ^ (Uof I sh).length :=
  Nat.pow_le_pow_right (by decide) (UT_length_le I sh)

end CE22.MaskSpace
