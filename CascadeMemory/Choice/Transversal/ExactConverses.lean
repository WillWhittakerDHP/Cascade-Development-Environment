import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Inquiry.Issues.ObstructionBreaking

/-!
# Pair and k-element criteria, disturbing joint observations and comparison menus

1. `PairCriterion`: for `I` downward closed with `∅ ∈ I`, it implies sufficiency for the empty choice of any one test
   family, on every state, iff `I` is pairwise witnessed (`pairwiseWitnessed_iff_forall_empty`), and then for every
   choice of every test family (`sufficient_iff_separates_pairs`).  `∅ ∈ I` is needed: for the empty issue the
   implication holds too, though it is not pairwise witnessed (`BoundaryWitnesses.pairCriterion_empty_issue`).
2. `KCriterion`, for `Inquiry.Issues.ObstructionBreaking.KWitnessed` issues, in the same way
   (`sufficient_iff_kCriterion`, `kWitnessed_iff_forall_empty`); the pair criterion is the case `k = 2`
   (`kCriterion_two_iff`).  `∅ ∈ I` is needed in the first (`kCriterion_needs_empty_mem`).
3. Disturbing joint observation `tJ : Set ι → X → P`.  It is a test family indexed by choices, and
   sufficiency of the choice `J` for it is `Sufficient I tJ {J} Γ`: ordinary sufficiency of the one
   compound test `J`.  `MeetAt tJ J Γ` holds iff the compound test `J` and the single tests of `J` are equally
   sufficient for every downward-closed issue (`meetAt_iff_forall_sufficient_iff`).  Tests that do not disturb each
   other are the instance `ofTests` (`sufficient_ofTests_iff`, `meetAt_ofTests`).  For `tEx` the meet condition fails
   at `{false, true}` and holds at its proper subsets (`tEx_not_meetAt`, `tEx_meetAt_of_ssubset`).
4. Comparison menus: `ComparisonMenus.settles_iff_sufficient`: a menu settling a decision
   (`Cascade.Support.Comparisons.Settles`) is sufficiency for the partition issue of the decision, with the rivals as
   situations and the comparisons as tests.
-/

namespace Cascade.Choice.Transversal.ExactConverses

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal
open Settling (Inseparable)

/-! ## Common lemma: the empty choice -/

section Empty

variable {X ι O : Type}

theorem jointCell_empty (t : ι → X → O) (Γ : Set X) (x : X) : jointCell t ∅ Γ x = Γ := by
  ext y
  simp [jointCell]

theorem sufficient_empty_iff {I : Issue X} (t : ι → X → O) {Γ : Set X} (hI : IsLowerSet I)
    (h0 : (∅ : Set X) ∈ I) : Sufficient I t ∅ Γ ↔ Γ ∈ I := by
  constructor
  · intro h
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h0
    · have := h x hx
      rwa [jointCell_empty] at this
  · intro h x _
    exact hI (jointCell_subset x) h

end Empty

/-! ## 1. The pair criterion -/

section Pair

variable {X : Type}

/-- The choice `J` separates every pair of `Γ` that does not resolve `I`. -/
def PairCriterion {ι O : Type} (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set X) ∉ I → ∃ i ∈ J, t i x ≠ t i y

end Pair

/-! ## 2. The k-witness form -/

section KWitness

variable {X ι O : Type}

open Inquiry.Issues.ObstructionBreaking (KWitnessed)

/-- The choice `J` breaks every non-resolving subset of `Γ` with at most `k` elements. -/
def KCriterion (k : ℕ) (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ T ⊆ Γ, T.encard ≤ k → T ∉ I → ∃ i ∈ J, Breaks t i T

theorem sufficient_iff_kCriterion {k : ℕ} {I : Issue X} {t : ι → X → O} {J : Set ι}
    {Γ : Set X} (hI : IsLowerSet I) (h0 : (∅ : Set X) ∈ I) (hk : KWitnessed k I) :
    Sufficient I t J Γ ↔ KCriterion k I t J Γ := by
  have := sufficient_union_iff_of_cofinal (t := t) (A := ∅) (B := J) (Γ := Γ) (C := {T | T.encard ≤ k ∧ T ∉ I}) hI
    (fun T hT _ => ⟨Set.nonempty_iff_ne_empty.2 fun e => hT.2 (e ▸ h0), hT.2⟩) fun S ⟨_, _, hSI, _⟩ => by
      by_contra hc
      exact hSI (hk S fun T hT hTk => by_contra fun hn => hc ⟨T, ⟨hTk, hn⟩, hT⟩)
  rw [Set.empty_union] at this
  rw [this]
  exact ⟨fun h T hT hk hn => h T ⟨hk, hn⟩ hT fun _ h => h.elim, fun h T hT hΓ _ => h T hΓ hT.1 hT.2⟩

theorem kWitnessed_iff_forall_empty {k : ℕ} {I : Issue X} (t : ι → X → O) (hI : IsLowerSet I)
    (h0 : (∅ : Set X) ∈ I) : KWitnessed k I ↔ ∀ Γ, KCriterion k I t ∅ Γ → Sufficient I t ∅ Γ :=
  ⟨fun hk _ => (sufficient_iff_kCriterion hI h0 hk).2, fun h Γ hs =>
    (sufficient_empty_iff t hI h0).1 (h Γ fun T hT hk hn => (hn (hs T hT hk)).elim)⟩

theorem kCriterion_two_iff {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X} (h0 : (∅ : Set X) ∈ I) :
    KCriterion 2 I t J Γ ↔ PairCriterion I t J Γ := by
  constructor
  · intro h x hx y hy hn
    obtain ⟨i, hi, a, ha, b, hb, hne⟩ := h {x, y} (Set.pair_subset hx hy)
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; exact one_add_one_eq_two.le)) hn
    refine ⟨i, hi, fun e => hne ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]
  · intro h T hT hk hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun e : T = ∅ => hn (e ▸ h0)
    have : ∃ y ∈ T, ({x, y} : Set X) = T := by
      by_cases hs : T = {x}
      · exact ⟨x, hx, by simp [hs]⟩
      · obtain ⟨y, hy, hne⟩ := ((Set.nontrivial_iff_ne_singleton hx).2 hs).exists_ne x
        exact ⟨y, hy, (Set.finite_of_encard_le_coe hk).eq_of_subset_of_encard_le' (Set.pair_subset hx hy)
          (by rw [Set.encard_pair hne.symm]; exact hk)⟩
    obtain ⟨y, hy, rfl⟩ := this
    obtain ⟨i, hi, hne⟩ := h x (hT hx) y (hT hy) hn
    exact ⟨i, hi, x, hx, y, hy, hne⟩

theorem pairwiseWitnessed_iff_forall_empty {I : Issue X} (t : ι → X → O) (hI : IsLowerSet I)
    (h0 : (∅ : Set X) ∈ I) : PairwiseWitnessed I ↔ ∀ Γ, PairCriterion I t ∅ Γ → Sufficient I t ∅ Γ := by
  rw [Inquiry.Issues.ObstructionBreaking.pairwiseWitnessed_iff_kWitnessed_two, and_iff_left h0]
  simpa only [kCriterion_two_iff h0] using kWitnessed_iff_forall_empty (k := 2) t hI h0

theorem kCriterion_needs_empty_mem (k : ℕ) (t : ι → X → O) (J : Set ι) :
    IsLowerSet (∅ : Issue X) ∧ KWitnessed k (∅ : Issue X) ∧
    Sufficient (∅ : Issue X) t J ∅ ∧ ¬ KCriterion k (∅ : Issue X) t J ∅ := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), fun Γ h => ?_,
    fun x hx => absurd hx (Set.notMem_empty _), fun h => ?_⟩
  · exact absurd (h ∅ (Set.empty_subset _) (by simp)) (Set.notMem_empty _)
  · obtain ⟨i, -, x, hx, -⟩ := h ∅ subset_rfl (by simp) (Set.notMem_empty _)
    exact Set.notMem_empty _ hx

end KWitness

/-! ## 3. Disturbing joint observations -/

section Disturbing

variable {X ι P : Type}

/-! A joint observation `tJ : Set ι → X → P` is a test family indexed by choices.  The cell of `x`
under the joint observation `tJ J` is `jointCell tJ {J} Γ x`, and sufficiency of the choice `J` for
the joint observation (every `tJ J`-cell of a point of `Γ` resolves) is `Sufficient I tJ {J} Γ`:
the menu holding the one compound test `J`. -/

/-- The single tests read off a joint observation: test `i` is the joint observation of `{i}`. -/
def single (tJ : Set ι → X → P) : ι → X → P := fun i => tJ {i}

/-- The meet condition at `J` on `Γ`: `tJ J` identifies two points of `Γ` exactly when every
single test `tJ {i}`, `i ∈ J`, does. -/
def MeetAt (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, (tJ J x = tJ J y ↔ ∀ i ∈ J, tJ {i} x = tJ {i} y)

variable {tJ : Set ι → X → P} {J : Set ι} {Γ : Set X}

theorem meetAt_iff_forall_sufficient_iff :
    MeetAt tJ J Γ ↔ ∀ I : Issue X, IsLowerSet I → (Sufficient I tJ {J} Γ ↔ Sufficient I (single tJ) J Γ) := by
  rw [forall_sufficient_iff_iff]; simp [MeetAt, single]

end Disturbing

/-! ### The undisturbed case is an instance -/

section OfTests

variable {X ι O : Type}

/-- The joint observation of a fixed test family: record `t i x` for `i ∈ J`, nothing elsewhere. -/
noncomputable def ofTests (t : ι → X → O) : Set ι → X → (ι → Option O) := fun J x i => by
  classical exact if i ∈ J then some (t i x) else none

theorem ofTests_eq_iff (t : ι → X → O) (J : Set ι) (x y : X) :
    ofTests t J x = ofTests t J y ↔ ∀ i ∈ J, t i x = t i y := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [ofTests, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ J
    · simp [ofTests, hi, h i hi]
    · simp [ofTests, hi]

theorem meetAt_ofTests (t : ι → X → O) (J : Set ι) (Γ : Set X) : MeetAt (ofTests t) J Γ := by
  intro x _ y _
  simp only [ofTests_eq_iff, Set.mem_singleton_iff, forall_eq]

theorem sufficient_ofTests_iff {I : Issue X} (t : ι → X → O) (J : Set ι) (Γ : Set X) :
    Sufficient I (ofTests t) {J} Γ ↔ Sufficient I t J Γ :=
  sufficient_congr (by simp [ofTests_eq_iff])

end OfTests

/-! ### The meet condition at every proper subset and not at the set -/

section Example

/-- Two tests `false` (`a`) and `true` (`b`) on `X = Bool`: alone, `a` reports `x`; but choosing
`b` (with or without `a`) disturbs the joint observation into a constant. -/
noncomputable def tEx : Set Bool → Bool → Bool := fun J x => by
  classical exact if true ∈ J then false else if false ∈ J then x else false

theorem tEx_false (x : Bool) : tEx {false} x = x := by simp [tEx]

theorem tEx_both (x : Bool) : tEx {false, true} x = «false» := by simp [tEx]

theorem tEx_not_meetAt : ¬ MeetAt tEx {false, true} Set.univ := by
  intro h
  have := (h true trivial false trivial).1 (by rw [tEx_both, tEx_both]) false (Or.inl rfl)
  rw [tEx_false, tEx_false] at this
  exact absurd this (by decide)

theorem tEx_meetAt_of_ssubset {J : Set Bool} (hJ : J ⊂ {false, true}) : MeetAt tEx J Set.univ := by
  obtain rfl | ⟨i, rfl⟩ : J = ∅ ∨ ∃ i, J = {i} := by
    refine J.eq_empty_or_nonempty.imp id fun ⟨i, hi⟩ => ⟨i, Set.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩⟩
    by_contra hij
    refine hJ.2 fun k _ => ?_
    cases i <;> cases j <;> cases k <;> simp_all
  · intro x _ y _
    simp [tEx]
  · intro x _ y _
    simp

end Example

/-! ## 4. Comparison menus as an instance -/

namespace ComparisonMenus

open Support.Comparisons (Agree Settles)

section T1

variable {X D : Type}

/-- The comparison `K` as a test on rivals: does `U` contain `K`? (Outcome type `Prop`.) -/
def cmp (X : Type) : X → Set X → Prop := fun K U => K ∈ U

theorem settles_iff_sufficient {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ Sufficient (partIssue d) (cmp X) M R := by
  constructor
  · intro h U hU
    exact ⟨d U, fun V hV => h V hV.1 U hU (fun K hK => Iff.of_eq (hV.2 K hK))⟩
  · intro h U hU V hV hA
    obtain ⟨a, ha⟩ := h U hU
    have hu := ha U (mem_jointCell_self hU)
    have hv := ha V ⟨hV, fun K hK => propext (hA K hK).symm⟩
    exact hu.trans hv.symm

end T1

end ComparisonMenus

end Cascade.Choice.Transversal.ExactConverses
