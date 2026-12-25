import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Coarsest sufficient reports

Let `𝓘` be a family of sets that is closed under subsets and has the empty set and the singletons of a finite `Γ`.
Among the reports whose fibres on `Γ` all belong to `𝓘` there is a coarsest one iff the maximal members of `𝓘` inside
`Γ` are pairwise disjoint (`exists_coarsest_fibres_iff`).  The forward direction needs only closure under subsets
(`pairwiseDisjoint_maximal_of_coarsest_fibres`); for the converse, the report sends each case to the maximal member
that contains it.

With the settleable sets as `𝓘`: if some response exists, then over a finite `Γ` whose singletons are all settleable, a
coarsest sufficient report exists iff the maximal settleable subsets of `Γ` are pairwise equal or disjoint
(`exists_coarsest_iff`).  The forward direction needs none of these hypotheses (`maxSettleableDisjoint_of_coarsest`).

If each case of `Γ` has exactly one acceptable response, the report of that response is coarsest sufficient at allowance
`0`, whether or not `Γ` is finite (`answer_coarsestSufficient`).  For parity with one reading there is
no coarsest sufficient report (`Examples.TwoSwitchParity.no_coarsest_sufficient_report`), so the maximal settleable sets
are not pairwise disjoint.
-/

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.Schema
open Settling

variable {X Y ι O : Type}

theorem pairwiseDisjoint_maximal_of_coarsest_fibres {Γ : Set X} {𝓘 : Set (Set X)} (hI : IsLowerSet 𝓘) {β : Type}
    {L : X → β} (hL : ∀ b, OutcomeCells.cell Γ L b ∈ 𝓘)
    (h : ∀ (γ : Type) (g : X → γ), (∀ c, OutcomeCells.cell Γ g c ∈ 𝓘) →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x') : {M | Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M}.PairwiseDisjoint id := by
  classical
  have hfib : ∀ M, Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M → ∀ x ∈ M, M = OutcomeCells.cell Γ L (L x) := by
    intro M hM x hx
    refine hM.eq_of_le ⟨fun z hz => hz.1, hL _⟩ fun z hz => ⟨hM.1.1 hz, ?_⟩
    refine h (Option X) (fun z => if z ∈ M then none else some z) (fun c => ?_) z (hM.1.1 hz) x (hM.1.1 hx)
      (by simp [hx, hz])
    cases c with
    | none =>
      refine hI ?_ hM.1.2
      rintro w ⟨-, hw⟩
      by_contra hwM
      simp [hwM] at hw
    | some w =>
      refine hI ?_ (hL (L w))
      rintro v ⟨hv, hvw⟩
      by_cases hvM : v ∈ M
      · simp [hvM] at hvw
      · obtain rfl : v = w := by simpa [hvM] using hvw
        exact ⟨hv, rfl⟩
  exact fun M hM M' hM' hne => Set.disjoint_left.2 fun x hx hx' =>
    hne ((hfib M hM x hx).trans (hfib M' hM' x hx').symm)

theorem exists_coarsest_fibres_iff {Γ : Set X} (hΓ : Γ.Finite) {𝓘 : Set (Set X)} (hI : IsLowerSet 𝓘) (h0 : ∅ ∈ 𝓘)
    (h1 : ∀ x ∈ Γ, {x} ∈ 𝓘) :
    (∃ (β : Type) (L : X → β), (∀ b, OutcomeCells.cell Γ L b ∈ 𝓘) ∧
      ∀ (γ : Type) (g : X → γ), (∀ c, OutcomeCells.cell Γ g c ∈ 𝓘) →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x') ↔
      {M | Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M}.PairwiseDisjoint id := by
  refine ⟨fun ⟨β, L, hL, h⟩ => pairwiseDisjoint_maximal_of_coarsest_fibres hI hL h, fun hd => ?_⟩
  have hex {S : Set X} (hS : S ⊆ Γ) (hS' : S ∈ 𝓘) : ∃ M, S ⊆ M ∧ Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M :=
    (hΓ.finite_subsets.subset fun _ h => h.1 : {S : Set X | S ⊆ Γ ∧ S ∈ 𝓘}.Finite).exists_le_maximal ⟨hS, hS'⟩
  have hM : ∀ x, ∃ M, x ∈ Γ → x ∈ M ∧ Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M := fun x => by
    by_cases hx : x ∈ Γ
    · obtain ⟨M, hxM, hM⟩ := hex (Set.singleton_subset_iff.2 hx) (h1 x hx)
      exact ⟨M, fun _ => ⟨hxM rfl, hM⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose L hL using hM
  have huniq {x M} (hx : x ∈ Γ) (hxM : x ∈ M) (hM : Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M) : L x = M :=
    hd.elim_set (hL x hx).2 hM x (hL x hx).1 hxM
  refine ⟨Set X, L, fun b => ?_, fun γ g hg x hx x' hx' e => ?_⟩
  · obtain hb | ⟨x, hx, rfl⟩ := (OutcomeCells.cell Γ L b).eq_empty_or_nonempty
    · rwa [hb]
    · exact hI (fun z hz => hz.2 ▸ (hL z hz.1).1) (hL x hx).2.1.2
  · obtain ⟨M, hgM, hM⟩ := hex (S := OutcomeCells.cell Γ g (g x)) (fun z hz => hz.1) (hg _)
    rw [huniq hx (hgM ⟨hx, rfl⟩) hM, huniq hx' (hgM ⟨hx', e.symm⟩) hM]

/-- `S` is a maximal settleable subset of `Γ` (with access `A`, allowance `n`). -/
def MaxSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    (S : Set X) : Prop :=
  Maximal (fun S' : Set X => S' ⊆ Γ ∧ Settleable R t A n S') S

/-- `L` is a coarsest sufficient report on `Γ`: it suffices, and every sufficient report (of any
type) refines it on `Γ`. -/
def CoarsestSufficient (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    {β : Type} (L : X → β) : Prop :=
  ReportSuffices R t A n Γ L ∧
    ∀ (γ : Type) (g : X → γ), ReportSuffices R t A n Γ g →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x'

/-- The maximal settleable subsets of `Γ` are pairwise equal or disjoint. -/
def MaxSettleableDisjoint (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∀ M M', MaxSettleable R t A n Γ M → MaxSettleable R t A n Γ M' → M = M' ∨ Disjoint M M'

theorem maxSettleableDisjoint_iff {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} :
    MaxSettleableDisjoint R t A n Γ ↔ {M | MaxSettleable R t A n Γ M}.PairwiseDisjoint id :=
  ⟨fun h M hM M' hM' hne => (h M M' hM hM').resolve_left hne,
    fun h _ _ hM hM' => or_iff_not_imp_left.2 (h hM hM')⟩

theorem isLowerSet_settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) :
    IsLowerSet {S | Settleable R t A n S} := fun _ _ h => settleable_mono _ _ subset_rfl le_rfl h

theorem maxSettleableDisjoint_of_coarsest {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {n : ℕ} {Γ : Set X} {β : Type} {L : X → β} (hL : CoarsestSufficient R t A n Γ L) :
    MaxSettleableDisjoint R t A n Γ :=
  maxSettleableDisjoint_iff.2 (pairwiseDisjoint_maximal_of_coarsest_fibres (isLowerSet_settleable R t A n) hL.1 hL.2)

theorem exists_coarsest_iff [Inhabited Y] {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {n : ℕ} {Γ : Set X} (hΓ : Γ.Finite) (hsing : ∀ x ∈ Γ, Settleable R t A n {x}) :
    (∃ (β : Type) (L : X → β), CoarsestSufficient R t A n Γ L) ↔
      MaxSettleableDisjoint R t A n Γ :=
  (exists_coarsest_fibres_iff hΓ (isLowerSet_settleable R t A n) (settleable_empty R t A n) hsing).trans
    maxSettleableDisjoint_iff.symm

theorem settleable_singleton_of_total {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {x : X} (h : ∃ y, R x y) : Settleable R t A n {x} := by
  obtain ⟨y, hy⟩ := h
  exact ⟨.done y, trivial, fun z hz => by rw [hz]; exact hy⟩

theorem answer_coarsestSufficient {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ : Set X}
    {f : X → Y} (hf : ∀ x ∈ Γ, R x (f x) ∧ ∀ y, R x y → y = f x) :
    CoarsestSufficient R t A 0 Γ f := by
  refine ⟨fun y => ⟨.done y, trivial, ?_⟩, ?_⟩
  · rintro x ⟨hx, rfl⟩; exact (hf x hx).1
  · intro γ g hg x hx x' hx' hgx
    obtain ⟨σ, hw, hs⟩ := hg (g x)
    cases σ with
    | done y =>
        rw [← (hf x hx).2 y (hs x ⟨hx, rfl⟩), ← (hf x' hx').2 y (hs x' ⟨hx', hgx.symm⟩)]
    | ask i k => exact hw.elim

end Cascade.Settling.Remedies
