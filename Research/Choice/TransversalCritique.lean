import Research.Choice.Transversal
import Research.A009Copy.Settle

/-!
# Choice.TransversalCritique — instance bridges and boundary witnesses for a83cgxg4

Research Lean (not adopted), commission B011, participant critic-1.

* `settles_iff_sufficient`: B010's `Settles` (definitions restated verbatim below) is
  `Sufficient (partIssue d)` with comparisons as tests and rivals as situations.
* `exists_settleable_iff_sufficient`, `exists_settleable_union_iff`: the access instance,
  `A009.Settle.settleable_iff_no_obstruction` composed with `sufficient_iff_no_obstruction` /
  `sufficient_union_iff`; needs `[Nonempty Y]` (`nonempty_response_needed`).
* `pairCriterion_empty_issue`, `pairwiseWitnessed_of_pairCriterion`: the converse of the pair
  criterion fails for the empty issue and holds once `∅ ∈ I`.
* `cantor_*`: finite outcomes and a closed profile image do NOT make a sufficient access have a
  finite sufficient sub-choice.
* `nat_*`: the ℕ infinite-access example.
Bounded allowance and adaptive witnesses: TransversalCritiqueDepth.lean.
-/

namespace Choice.TransversalCritique

open Inquiry.Resolution B004.OverlapResolution Choice.Transversal A009.Settle

/-! ## Comparison menus (B010) -/

section Comparisons

variable {C D : Type}

/-- Verbatim from `B010.Comparisons` (Research/B010/Comparisons.lean @ exp:fc9af9ec). -/
def Agree (M U V : Set C) : Prop := ∀ K ∈ M, (K ∈ U ↔ K ∈ V)

/-- Verbatim from `B010.Comparisons`. -/
def Settles (R : Set (Set C)) (M : Set C) (d : Set C → D) : Prop :=
  ∀ U ∈ R, ∀ V ∈ R, Agree M U V → d U = d V

/-- B010's settling of a decision is `Sufficient` for the partition issue of `d`, with rivals as
situations and the comparison `K` as the test `U ↦ (K ∈ U)`. No hypothesis. -/
theorem settles_iff_sufficient (R : Set (Set C)) (M : Set C) (d : Set C → D) :
    Settles R M d ↔ Sufficient (partIssue d) (fun (K : C) (U : Set C) => (K ∈ U : Prop)) M R := by
  haveI : Nonempty D := ⟨d ∅⟩
  rw [sufficient_partIssue_iff]
  constructor
  · intro h U hU V hV hne
    by_contra hc
    push_neg at hc
    exact hne (h U hU V hV fun K hK => Iff.of_eq (hc K hK))
  · intro h U hU V hV hag
    by_contra hne
    obtain ⟨K, hK, hKne⟩ := h U hU V hV hne
    exact hKne (propext (hag K hK))

end Comparisons

/-! ## Access (A009) -/

section Access

variable {X Y ι O : Type}

/-- With finite access and some response, settleable at some allowance iff the access is
sufficient for `mentionSome R`. -/
theorem exists_settleable_iff_sufficient [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔ Sufficient (mentionSome R) t (↑A : Set ι) Γ := by
  rw [settleable_iff_no_obstruction, sufficient_iff_no_obstruction (mentionSome_down R)]
  constructor
  · rintro h S ⟨hS, hne, hnI, hins⟩
    exact hnI (h S hS hne hins)
  · intro h Δ hΔ hne hins
    by_contra hc
    exact h Δ ⟨hΔ, hne, hc, hins⟩

/-- The access instance (h6rx46t7 §4): supplying finite `B` to finite `A` makes the inquiry
settleable at some allowance iff `B` breaks every obstruction `A` leaves. -/
theorem exists_settleable_union_iff [DecidableEq ι] [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A B : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑(A ∪ B) : Set ι) n Γ) ↔
      ∀ S, Obstruction (mentionSome R) t (↑A : Set ι) Γ S → ∃ i ∈ (↑B : Set ι), Breaks t i S := by
  rw [exists_settleable_iff_sufficient, Finset.coe_union, sufficient_union_iff (mentionSome_down R)]

theorem strat_empty : Strat Unit Unit Empty → False
  | .stop e => e.elim
  | .ask _ k => strat_empty (k ())

/-- `[Nonempty Y]` is needed in the composition: with no responses and `Γ = ∅`, the empty access is
(vacuously) sufficient but no strategy exists. -/
theorem nonempty_response_needed :
    Sufficient (mentionSome (fun (_ : Unit) (_ : Empty) => True)) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) (∅ : Set Unit) ∧
    ¬ ∃ n, Settleable (fun (_ : Unit) (_ : Empty) => True) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) n (∅ : Set Unit) :=
  ⟨fun _ hx => hx.elim, fun ⟨_, σ, _, _⟩ => strat_empty σ⟩

end Access

/-! ## The converse of the pair criterion -/

section Pairs

variable {X ι O : Type}

/-- The pair criterion, for one `t`, `J`, `Γ`. -/
def PairCriterion (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set X) ∉ I → ∃ i ∈ J, t i x ≠ t i y

/-- For the empty issue the pair criterion is exact for all tests, choices and states, yet the issue
is downward closed and not pairwise witnessed. So "valid for every Γ and J only if pairwise
witnessed" needs `∅ ∈ I` (or obstructions taken nonempty). -/
theorem pairCriterion_empty_issue :
    DownClosed (∅ : Issue X) ∧ ¬ PairwiseWitnessed (∅ : Issue X) ∧
    ∀ (t : ι → X → O) (J : Set ι) (Γ : Set X),
      (Sufficient (∅ : Issue X) t J Γ ↔ PairCriterion (∅ : Issue X) t J Γ) := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _),
    fun h => Set.notMem_empty _ (h ∅ fun _ hx => hx.elim), fun t J Γ => ⟨?_, ?_⟩⟩
  · intro h x hx
    exact absurd (h x hx) (Set.notMem_empty _)
  · intro h x hx
    obtain ⟨i, -, hne⟩ := h x hx x hx (Set.notMem_empty _)
    exact absurd rfl hne

/-- With `∅ ∈ I`, the converse holds: if the pair criterion is exact for every state (already with
the empty choice), the issue is pairwise witnessed. -/
theorem pairwiseWitnessed_of_pairCriterion {I : Issue X} (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I)
    (t : ι → X → O)
    (h : ∀ Γ : Set X, Sufficient I t ∅ Γ ↔ PairCriterion I t ∅ Γ) : PairwiseWitnessed I := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact h0
  · have hsuff : Sufficient I t ∅ S := (h S).2 fun a ha b hb hab => absurd (hS a ha b hb) hab
    exact hI (jointCell t ∅ S x) S (fun y hy => ⟨hy, fun i hi => hi.elim⟩) (hsuff x hx)

end Pairs

/-! ## Compactness: finite outcomes and a closed profile image are not enough -/

section Cantor

def cT (i : ℕ) (x : ℕ → Bool) : Bool := x i

/-- Two responses: `true` exactly at the all-`false` sequence. -/
def cR (x : ℕ → Bool) (b : Bool) : Prop := (b = true ↔ ∀ n, x n = false)

/-- The profile map is the identity, so its image is all of `Bool^ℕ`, closed. -/
theorem cantor_profile_closed : IsClosed (Set.range fun (x : ℕ → Bool) (i : ℕ) => cT i x) := by
  have : (Set.range fun (x : ℕ → Bool) (i : ℕ) => cT i x) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [this]
  exact isClosed_univ

/-- The whole access is sufficient. -/
theorem cantor_sufficient : Sufficient (mentionSome cR) cT Set.univ Set.univ := by
  intro x _
  by_cases hx : ∀ n, x n = false
  · refine ⟨true, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx
  · refine ⟨false, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx

/-- No finite sub-choice is sufficient. -/
theorem cantor_no_finite (B : Finset ℕ) : ¬ Sufficient (mentionSome cR) cT (↑B : Set ℕ) Set.univ := by
  intro h
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset B
  obtain ⟨b, hb⟩ := h (fun _ => false) trivial
  have h0 := hb (fun _ => false) ⟨trivial, fun _ _ => rfl⟩
  have h1 := hb (fun n => decide (n = m)) ⟨trivial, fun i hi => by
    have : i ≠ m := fun e => hm (e ▸ hi)
    simp [cT, this]⟩
  have hb' : b = true := h0.2 fun _ => rfl
  have := (h1.1 hb') m
  simp at this

end Cantor

/-! ## ℕ with "is it i?" -/

section NatAccess

def nT (i x : ℕ) : Bool := decide (x = i)

theorem nat_sufficient : Sufficient (mentionSome (fun x y : ℕ => x = y)) nT Set.univ Set.univ := by
  intro x _
  refine ⟨x, fun x' hx' => ?_⟩
  have := hx'.2 x trivial
  simpa [nT] using this

theorem nat_not_settles_aux :
    ∀ (σ : Strat ℕ Bool ℕ) (F : Finset ℕ) (Γ : Set ℕ), (∀ x, x ∉ F → x ∈ Γ) →
      ¬ settles (fun x y : ℕ => x = y) nT σ Γ := by
  intro σ
  induction σ with
  | stop y =>
    intro F Γ hF hs
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
    obtain ⟨m', hm'⟩ := Infinite.exists_notMem_finset (insert m F)
    have a := hs m (hF m hm)
    have b := hs m' (hF m' fun h => hm' (Finset.mem_insert_of_mem h))
    exact hm' (Finset.mem_insert.2 (Or.inl (b.trans a.symm)))
  | ask i k ih =>
    intro F Γ hF hs
    refine ih false (insert i F) (cell nT Γ i false) (fun x hx => ⟨hF x fun h =>
      hx (Finset.mem_insert_of_mem h), ?_⟩) (hs false)
    have : x ≠ i := fun e => hx (Finset.mem_insert.2 (Or.inl e))
    simp [nT, this]

/-- With every "is it i?" test available, no strategy of any allowance settles `ℕ`. -/
theorem nat_not_settleable (n : ℕ) :
    ¬ Settleable (fun x y : ℕ => x = y) nT Set.univ n Set.univ := by
  rintro ⟨σ, -, hs⟩
  exact nat_not_settles_aux σ ∅ Set.univ (fun _ _ => trivial) hs

end NatAccess

end Choice.TransversalCritique
