import CascadeMemory.Form.Splits.Closure.OneGate
import CascadeMemory.Causation.DifferenceHypergraph.Basic

/-!
# The finest splitting from minimal failure certificates

`Certifies Set.univ Cᶜ S x` says that the values of `x` on `S` already exclude `C`.  For nonempty `C`
under finite exclusion, `C` splits along a partition iff every finite inclusion-minimal such `S` lies in
one group (`splitsS_iff_certificates`), so co-occurrence in a finite minimal certificate generates the
finest splitting (`isFinest_certificates`); infinite minimal certificates need not be examined.  With `Cᶜ`
in place of `C`, success certificates give the finest disjunctive splitting (`relSplits_compl_iff_disj`).

With finitely many coordinates every nonempty `C` therefore has a finest grouping along which it splits
(`exists_finest`).  This is the form for sets of configurations of Parikh's finite splitting theorem (factorization in
Schlechta).  It is relative to the given coordinates: parity of two bits does not split, and after a bijective recoding
of the pair it is a condition on one new bit (`Recoding.XorRecoding.rect_image`).  With infinitely many coordinates some
hypothesis such as finite exclusion is needed (`Counterexamples.Infinite.no_finest`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.Causation.DifferenceHypergraph (Certifies)

variable {ι : Type} {X : ι → Type}

theorem finiteExclusion_of_finite [Finite ι] (C : Set (∀ i, X i)) : FiniteExclusion C := fun _ hx =>
  have := Fintype.ofFinite ι
  ⟨Finset.univ, fun _ hc h => hx (funext (fun i => h i (Finset.mem_univ i)) ▸ hc)⟩

/-- Two coordinates occur together in a finite minimal failure certificate of `C`. -/
def CoCertified (C : Set (∀ i, X i)) (i j : ι) : Prop :=
  ∃ x S, S.Finite ∧ Minimal (Certifies Set.univ Cᶜ · x) S ∧ i ∈ S ∧ j ∈ S

theorem splitsS_iff_certificates {C : Set (∀ i, X i)} (hne : C.Nonempty) (hfe : FiniteExclusion C)
    (r : Setoid ι) : SplitsS r C ↔ ∀ i j, CoCertified C i j → r i j := by
  constructor
  · rintro h i j ⟨x, S, -, hS, hi, hj⟩
    obtain ⟨k, hk⟩ : ∃ k, Certifies Set.univ Cᶜ (S ∩ {l | Quotient.mk r l = k}) x := by
      by_contra! hk
      simp only [Certifies, Set.mem_compl_iff, not_forall, not_not] at hk
      choose y _ hy hyC using hk
      exact hS.1 _ trivial (fun l hl => hy _ l ⟨hl, rfl⟩) (h y hyC)
    have hsub := hS.2 hk Set.inter_subset_left
    exact Quotient.exact ((hsub hi).2.trans (hsub hj).2.symm)
  · intro h y hy
    by_contra hx
    obtain ⟨F, hF⟩ := hfe _ hx
    obtain ⟨S, -, hS⟩ := exists_minimal_le_of_wellFoundedLT
      (fun S : Finset ι => Certifies Set.univ Cᶜ ↑S (glue (Quotient.mk r) y)) F
      fun c _ hc hcC => hF c hcC hc
    have hS' : Minimal (Certifies Set.univ Cᶜ · (glue (Quotient.mk r) y)) (S : Set ι) := by
      refine ⟨hS.1, fun T hT hTS => ?_⟩
      lift T to Finset ι using S.finite_toSet.subset hTS
      exact Finset.coe_subset.2 (hS.2 hT (Finset.coe_subset.1 hTS))
    obtain ⟨c, hc⟩ := hne
    obtain ⟨i, hi⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e =>
      hS.1 c trivial (by simp [e]) hc
    exact hS.1 (y (Quotient.mk r i)) trivial (fun j hj => by
      rw [glue, Quotient.sound (h i j ⟨_, _, S.finite_toSet, hS', hi, hj⟩)]) (hy _)

theorem isFinest_certificates {C : Set (∀ i, X i)} (hne : C.Nonempty) (hfe : FiniteExclusion C) :
    IsFinest (Relation.EqvGen.setoid (CoCertified C)) C :=
  ⟨(splitsS_iff_certificates hne hfe _).2 fun _ _ h => .rel _ _ h,
    fun s hs => Setoid.eqvGen_le ((splitsS_iff_certificates hne hfe s).1 hs)⟩

theorem exists_finest [Finite ι] (C : Set (∀ i, X i)) (hne : C.Nonempty) :
    ∃ r : Setoid ι, SplitsS r C ∧ ∀ s : Setoid ι, SplitsS s C → r ≤ s :=
  ⟨_, isFinest_certificates hne (finiteExclusion_of_finite C)⟩

end Cascade.Form.Splits.Closure
