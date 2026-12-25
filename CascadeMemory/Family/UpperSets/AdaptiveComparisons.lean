import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Settling.Obstructions.BlockSensitivity

/-!
# Comparisons chosen one at a time

Comparing a rival `U` with `K` is a test that reports whether `K ∈ U`, so choosing each comparison after seeing the
earlier results is a strategy.  A strategy that settles a decision on a class of rivals ends, over the class, with a
menu that settles it too (`settles_asked`): choosing adaptively does not change what can be settled, only what it costs.
A run that identifies `U` within a class has asked comparisons that determine `U` in the class; when the class is all
upper sets of a finite order, it has asked about every minimal member and every maximal non-member of `U`
(`boundary_subset_asked`).

`Cascade.Family.UpperSets.boundary_subset_asked`, with its bound `|Min U| + |Max Uᶜ|`, is Theorem 10 of SRC-0136
(Gunopulos, Khardon, Mannila, Saluja, Toivonen and Sharma, ACM Transactions on Database Systems 28(2), 2003, p. 150),
credited there to Mannila and Toivonen (SRC-0137, not read here).  The statement here is for any finite order.  There
the theory is the set of interesting sentences, closed downwards, and the queries ask whether a sentence is interesting.
With the non-members of `U` as the theory, its negative border is `Min U`, its maximal sentences (the positive border)
are `Max Uᶜ`, and the bound is the size of the whole border.  In learning form it is Corollary 39 (p. 165): learning a
monotone Boolean function `f` takes at least `|DNF(f)| + |CNF(f)|` membership queries, the numbers of terms and clauses
of its irredundant forms.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Boundary Settling Settling.BlockSensitivity Support.Comparisons
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X D : Type}

/-- The comparisons asked when the rival is `U`.  On the subsets of an `n`-set an upper set is a monotone Boolean
function of `n` variables and a comparison is a membership query, so identifying an unknown upper set is learning such a
function exactly from membership queries, and the length of the longest run is the number of queries in the worst case.
-/
def asked (σ : Tree X Prop D) (U : Set X) : Set X := {K | K ∈ branch (fun K U => K ∈ U) σ U}

theorem eq_of_agree_asked {C : Set (Set X)} {d : Set X → D} {σ : Tree X Prop D}
    (hσ : settles (fun U y => d U = y) (fun K U => K ∈ U) σ C) {U V : Set X} (hU : U ∈ C) (hV : V ∈ C)
    (h : Agree (asked σ U) U V) : d U = d V := by
  have hl := (leaf_eq_of_agree _ σ U V fun K hK => propext (h K hK).symm).2
  exact ((settles_iff_run _ _ σ C).1 hσ U hU).trans (hl.symm.trans ((settles_iff_run _ _ σ C).1 hσ V hV).symm)

theorem settles_asked {C : Set (Set X)} {d : Set X → D} {σ : Tree X Prop D}
    (hσ : settles (fun U y => d U = y) (fun K U => K ∈ U) σ C) : Support.Comparisons.Settles C (⋃ U ∈ C, asked σ U) d :=
  fun _ hU _ hV h => eq_of_agree_asked hσ hU hV (h.mono (Set.subset_biUnion_of_mem (u := asked σ) hU))

theorem determinesIn_asked {C : Set (Set X)} {σ : Tree X Prop (Set X)}
    (hσ : settles (fun U y => U = y) (fun K U => K ∈ U) σ C) {U : Set X} (hU : U ∈ C) :
    DeterminesIn C (asked σ U) U := fun V hV h =>
  (eq_of_agree_asked (d := id) hσ hU hV fun K hK => by simpa [hK] using (Set.ext_iff.1 h K).symm).symm

theorem boundary_subset_asked [PartialOrder X] [Finite X] {σ : Tree X Prop (Set X)}
    (hσ : settles (fun U y => U = y) (fun K U => K ∈ U) σ {U | IsUpperSet U}) {U : Set X} (hU : IsUpperSet U) :
    boundary U ⊆ asked σ U ∧
      (minimals U).ncard + (maximalsCompl U).ncard ≤ (branch (fun K U => K ∈ U) σ U).length := by
  classical
  have h := (determines_iff hU).1 (determinesIn_asked hσ hU)
  refine ⟨h, ?_⟩
  rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun x (h : Minimal (· ∈ U) x) (h' : Maximal (· ∉ U) x) => h'.1 h.1)]
  refine (Set.ncard_le_ncard (t := ↑(branch (fun K U => K ∈ U) σ U).toFinset)
    (fun K hK => List.mem_toFinset.2 (h hK))).trans ?_
  rw [Set.ncard_coe_finset]
  exact List.toFinset_card_le _

end Cascade.Family.UpperSets
