import Research.Choice.TransversalCritique

/-!
# Choice.Compactness — when infinite access has a finite sufficient sub-choice

Research Lean (not adopted), commission B014, participant formalizer-2, against Cascade 1.0.1.
Built on `Research/Choice/Transversal.lean` (`Sufficient`, `jointCell`, `DownClosed`),
`Research/Choice/TransversalCritique.lean` (`exists_settleable_iff_sufficient`, the Cantor and ℕ
examples) and `Research/A009Copy/Settle.lean` (`Strat`, `settles`, `Settleable`,
`settleable_readAll`), all as on branch `lab/formal-b011-transversal` @ 377b8d48.

**(A) Compactness theorem** (`exists_finset_of_isCompact`, dependent outcome types;
`exists_finite_sufficient_of_isCompact`, the `Sufficient` form). Tests `t i : X → O i`, each `O i`
discrete; profile `x ↦ (t i x)_{i ∈ J}`. If the profile image of `Γ` is compact and every `x ∈ Γ`
has a finite `F ⊆ J` whose `F`-cell of `x` in `Γ` lies in the downward-closed demand `I` (*local
certificates*, `LocallyCertified`), then some finite `K ⊆ J` is sufficient on `Γ`.
With finite outcome types, compact image ⇔ closed image (`isCompact_iff_isClosed`).

**(B)** A finite sufficient `K ⊆ J` is itself a local certificate everywhere
(`locallyCertified_of_sufficient`), so under compact image the two coincide
(`exists_finite_sufficient_iff_locallyCertified`). Local certificates imply sufficiency of all of
`J` (`LocallyCertified.sufficient`). Neither hypothesis can be dropped: the ℕ example
(`nat_locallyCertified`, `nat_no_finite`, hence `nat_profile_not_compact`) and the Cantor example
(`cantor_profile_image_closed`, `cantor_not_certified_at_zero`, `cantor_no_finite`).

**(C)** For `mentionSome R`, local certificates say: each case has a finite `F ⊆ J` and a response
acceptable throughout its `F`-cell. This is exactly per-case settling with a per-case allowance
(`locallyCertified_iff_forall_exists_settlesAt`, using A009's `settlesAt`, copied verbatim
below). Every uniform `Settleable R t J n Γ` (any `J`) gives local certificates
(`locallyCertified_of_settleable`); conversely under compact image and `[Nonempty Y]` local
certificates give `Settleable R t J K.card Γ` for a finite `K ⊆ J`
(`exists_settleable_of_isCompact`), so settleable at some allowance ⇔ local certificates ⇔
`∃ n, PointSettleable R t J n Γ` (`settleable_iff_locallyCertified_of_isCompact`,
`pointSettleable_iff_locallyCertified_of_isCompact`). Without compactness `PointSettleable` at one
allowance is strictly stronger than local certificates (`locallyCertified_not_pointSettleable`:
finite bit strings, test `j` reads position `j`).
-/

namespace Choice.Compactness

open Inquiry.Resolution B004.OverlapResolution Choice.Transversal A009.Settle
  Choice.TransversalCritique

/-! ## (A) The compactness theorem, dependent outcome types -/

section Dependent

variable {X ι : Type} {O : ι → Type} [∀ i, TopologicalSpace (O i)] [∀ i, DiscreteTopology (O i)]

/-- The profile of `x` on the tests of `J`, a point of the product `Π i : J, O i`. -/
def profile (t : ∀ i, X → O i) (J : Set ι) (x : X) : ∀ i : J, O i := fun i => t i x

/-- The set of profiles agreeing with `x` on the tests of `F` that lie in `J` is open
(a finite-coordinate cylinder over discrete factors). -/
theorem isOpen_agree (t : ∀ i, X → O i) (J : Set ι) (F : Finset ι) (x : X) :
    IsOpen {f : ∀ i : J, O i | ∀ i : J, (i : ι) ∈ F → f i = t i x} := by
  have : {f : ∀ i : J, O i | ∀ i : J, (i : ι) ∈ F → f i = t i x} =
      Set.pi (Subtype.val ⁻¹' (F : Set ι)) (fun i : J => ({t i x} : Set (O i))) := by
    ext f
    simp [Set.mem_pi]
  rw [this]
  exact isOpen_set_pi (F.finite_toSet.preimage Subtype.val_injective.injOn)
    (fun _ _ => isOpen_discrete _)

/-- **Compactness theorem (A).** Discrete outcome types, `I` downward closed, the profile image of
`Γ` compact, and every `x ∈ Γ` with a finite `F ⊆ J` whose `F`-cell of `x` in `Γ` lies in `I`:
then one finite `K ⊆ J` has every `K`-cell of a point of `Γ` in `I`. -/
theorem exists_finset_of_isCompact {I : Set (Set X)}
    (hI : ∀ s u : Set X, u ⊆ s → s ∈ I → u ∈ I)
    (t : ∀ i, X → O i) (J : Set ι) (Γ : Set X)
    (hc : IsCompact (profile t J '' Γ))
    (hloc : ∀ x ∈ Γ, ∃ F : Finset ι, ↑F ⊆ J ∧ {y | y ∈ Γ ∧ ∀ i ∈ F, t i y = t i x} ∈ I) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ ∀ x ∈ Γ, {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I := by
  classical
  choose F hFJ hFI using hloc
  let U : Γ → Set (∀ i : J, O i) := fun z => {f | ∀ i : J, (i : ι) ∈ F z z.2 → f i = t i z}
  have hU : ∀ z, IsOpen (U z) := fun z => isOpen_agree t J (F z z.2) z
  have hcov : profile t J '' Γ ⊆ ⋃ z, U z := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, fun i _ => rfl⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover U hU hcov
  refine ⟨T.biUnion (fun z => F z z.2), ?_, ?_⟩
  · intro i hi
    obtain ⟨z, -, hiz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hi)
    exact hFJ z z.2 hiz
  · intro x hx
    have hx' := hT ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨z, hzT, hz⟩ := hx'
    refine hI _ _ ?_ (hFI z z.2)
    rintro y ⟨hy, hyK⟩
    refine ⟨hy, fun i hi => ?_⟩
    have h1 := hyK i (Finset.mem_biUnion.2 ⟨z, hzT, hi⟩)
    have h2 : t i x = t i z := hz ⟨i, hFJ z z.2 hi⟩ hi
    exact h1.trans h2

/-- With finite outcome types the product is compact Hausdorff, so a set of profiles is compact
iff it is closed. -/
theorem isCompact_iff_isClosed [∀ i, Finite (O i)] {J : Set ι} (S : Set (∀ i : J, O i)) :
    IsCompact S ↔ IsClosed S :=
  ⟨IsCompact.isClosed, IsClosed.isCompact⟩

end Dependent

/-! ## (A, B) The `Sufficient` form: one outcome type -/

section Sufficient

variable {X ι O : Type}

/-- **Local certificates** (new notion): every `x ∈ Γ` has a finite `F ⊆ J` whose joint cell of `x`
in `Γ` lies in `I`. -/
def LocallyCertified (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∃ F : Finset ι, ↑F ⊆ J ∧ jointCell t (↑F : Set ι) Γ x ∈ I

variable {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X}

/-- **(B), necessity.** A finite sufficient `K ⊆ J` is a local certificate at every point
(`F = K`). No compactness, no downward closure. -/
theorem locallyCertified_of_sufficient {K : Finset ι} (hK : ↑K ⊆ J)
    (h : Sufficient I t (↑K : Set ι) Γ) : LocallyCertified I t J Γ :=
  fun x hx => ⟨K, hK, h x hx⟩

/-- Local certificates make the whole choice `J` sufficient (its cells are smaller). -/
theorem LocallyCertified.sufficient (hI : DownClosed I) (h : LocallyCertified I t J Γ) :
    Sufficient I t J Γ := by
  intro x hx
  obtain ⟨F, hFJ, hF⟩ := h x hx
  exact hI (jointCell t (↑F : Set ι) Γ x) (jointCell t J Γ x)
    (fun y hy => ⟨hy.1, fun i hi => hy.2 i (hFJ hi)⟩) hF

variable [TopologicalSpace O] [DiscreteTopology O]

/-- **(A), `Sufficient` form.** Compact profile image and local certificates give a finite
sufficient sub-choice. -/
theorem exists_finite_sufficient_of_isCompact (hI : DownClosed I)
    (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) (h : LocallyCertified I t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t (↑K : Set ι) Γ :=
  exists_finset_of_isCompact (O := fun _ => O) hI t J Γ hc h

/-- **(A), finite outcomes.** With `O` finite, a closed profile image suffices. -/
theorem exists_finite_sufficient_of_isClosed [Finite O] (hI : DownClosed I)
    (hc : IsClosed ((fun x (i : J) => t i x) '' Γ)) (h : LocallyCertified I t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t (↑K : Set ι) Γ :=
  exists_finite_sufficient_of_isCompact hI
    ((isCompact_iff_isClosed (O := fun _ => O) _).2 hc) h

/-- **(A) + (B).** Under compact profile image: a finite sufficient sub-choice exists iff local
certificates hold. -/
theorem exists_finite_sufficient_iff_locallyCertified (hI : DownClosed I)
    (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t (↑K : Set ι) Γ) ↔ LocallyCertified I t J Γ :=
  ⟨fun ⟨_, hK, h⟩ => locallyCertified_of_sufficient hK h,
    exists_finite_sufficient_of_isCompact hI hc⟩

end Sufficient

/-! ## (B) Each hypothesis is needed -/

section Boundary

/-- ℕ, "is it `i`?": every point is certified by the single test `{x}`. -/
theorem nat_locallyCertified :
    LocallyCertified (mentionSome (fun x y : ℕ => x = y)) nT Set.univ Set.univ := by
  intro x _
  refine ⟨{x}, Set.subset_univ _, x, fun y hy => ?_⟩
  have := hy.2 x (by simp)
  simpa [nT] using this

/-- ℕ: no finite sub-choice is sufficient (two points outside `K` share every `K`-outcome). -/
theorem nat_no_finite (K : Finset ℕ) :
    ¬ Sufficient (mentionSome (fun x y : ℕ => x = y)) nT (↑K : Set ℕ) Set.univ := by
  intro h
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset K
  obtain ⟨m', hm'⟩ := Infinite.exists_notMem_finset (insert m K)
  obtain ⟨y, hy⟩ := h m trivial
  have a : m = y := hy m ⟨trivial, fun _ _ => rfl⟩
  have b : m' = y := hy m' ⟨trivial, fun i hi => by
    have h1 : m' ≠ i := fun e => hm' (Finset.mem_insert_of_mem (e ▸ hi))
    have h2 : m ≠ i := fun e => hm (e ▸ hi)
    simp [nT, h1, h2]⟩
  exact hm' (Finset.mem_insert.2 (Or.inl (b.trans a.symm)))

/-- **Compactness is needed.** In the ℕ example local certificates hold but no finite sub-choice is
sufficient; so, by the compactness theorem, the profile image is not compact. -/
theorem nat_profile_not_compact :
    ¬ IsCompact ((fun x (i : (Set.univ : Set ℕ)) => nT i x) '' (Set.univ : Set ℕ)) := by
  intro hc
  obtain ⟨K, -, hK⟩ :=
    exists_finite_sufficient_of_isCompact (mentionSome_down _) hc nat_locallyCertified
  exact nat_no_finite K hK

/-- Cantor: the profile image (image form) is closed. -/
theorem cantor_profile_image_closed :
    IsClosed ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) := by
  have : ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun f => ⟨fun n => f ⟨n, trivial⟩, trivial, rfl⟩
  rw [this]
  exact isClosed_univ

/-- Cantor: the local certificate fails at the all-`false` point. -/
theorem cantor_not_certified_at_zero (F : Finset ℕ) :
    jointCell cT (↑F : Set ℕ) Set.univ (fun _ => false) ∉ mentionSome cR := by
  rintro ⟨b, hb⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
  have h0 := hb (fun _ => false) ⟨trivial, fun _ _ => rfl⟩
  have h1 := hb (fun n => decide (n = m)) ⟨trivial, fun i hi => by
    have : i ≠ m := fun e => hm (e ▸ hi)
    simp [cT, this]⟩
  have hb' : b = true := h0.2 fun _ => rfl
  have := (h1.1 hb') m
  simp at this

/-- Cantor: every other point is certified, by one test where it is `true`. -/
theorem cantor_certified_elsewhere (x : ℕ → Bool) (hx : ∃ n, x n = true) :
    ∃ F : Finset ℕ, jointCell cT (↑F : Set ℕ) Set.univ x ∈ mentionSome cR := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨{n}, false, fun y hy => ?_⟩
  have : y n = true := by
    have := hy.2 n (by simp)
    simpa [cT, hn] using this
  simp only [cR]
  constructor
  · intro h; exact absurd h (by simp)
  · intro h; rw [h n] at this; exact absurd this (by simp)

/-- **Local certificates are needed.** Cantor: closed (so compact) profile image, `J` sufficient,
yet no finite sub-choice is sufficient; the certificate fails exactly at the all-`false` point. -/
theorem cantor_boundary :
    IsClosed ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) ∧
    Sufficient (mentionSome cR) cT Set.univ Set.univ ∧
    ¬ LocallyCertified (mentionSome cR) cT Set.univ Set.univ ∧
    ∀ K : Finset ℕ, ¬ Sufficient (mentionSome cR) cT (↑K : Set ℕ) Set.univ :=
  ⟨cantor_profile_image_closed, cantor_sufficient,
    fun h => by
      obtain ⟨F, -, hF⟩ := h (fun _ => false) trivial
      exact cantor_not_certified_at_zero F hF,
    cantor_no_finite⟩

/-- Local certificates are strictly stronger than sufficiency of `J` (Cantor). -/
theorem sufficient_not_locallyCertified :
    ∃ (I : Issue (ℕ → Bool)) (t : ℕ → (ℕ → Bool) → Bool),
      DownClosed I ∧ Sufficient I t Set.univ Set.univ ∧
      ¬ LocallyCertified I t Set.univ Set.univ :=
  ⟨_, cT, mentionSome_down cR, cantor_boundary.2.1, cantor_boundary.2.2.1⟩

end Boundary

/-! ## (C) Settling: local certificates are per-case settling at per-case allowance -/

section Settling

variable {X Y ι O : Type}

/-- Verbatim from `A009/Settle.lean` @ exp:b59ce880 (not in the `A009Copy` excerpt): success at one
case `x`, the branch `x` follows ends in a response acceptable throughout its cell. -/
def settlesAt (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → X → Prop
  | .stop y, Γ, _ => ∀ x' ∈ Γ, R x' y
  | .ask i k, Γ, x => settlesAt R t (k (t i x)) (cell t Γ i (t i x)) x

/-- Verbatim from `A009/Settle.lean` @ exp:b59ce880: each case admits some successful course,
within access `A` and allowance `n`. -/
def PointSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∃ σ : Strat ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x

/-- Verbatim from `A009/Settle.lean` @ exp:b59ce880. -/
theorem settles_iff_forall_settlesAt (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) (Γ : Set X), settles R t σ Γ ↔ ∀ x ∈ Γ, settlesAt R t σ Γ x
  | .stop y, Γ => by
      constructor
      · intro h x _; exact h
      · intro h x hx; exact h x hx x hx
  | .ask i k, Γ => by
      constructor
      · intro h x hx
        exact (settles_iff_forall_settlesAt R t (k (t i x)) _).1 (h _) x ⟨hx, rfl⟩
      · intro h o
        refine (settles_iff_forall_settlesAt R t (k o) _).2 ?_
        rintro x ⟨hx, rfl⟩
        exact h x hx

theorem settleable_pointSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Settleable R t A n Γ → PointSettleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩ x hx
  exact ⟨σ, hw, (settles_iff_forall_settlesAt R t σ Γ).1 hs x hx⟩

/-- For `mentionSome R`, local certificates unfold to: a finite `F ⊆ J` and a response acceptable
on every case of `Γ` agreeing with `x` on `F`. -/
theorem locallyCertified_mentionSome_iff (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (Γ : Set X) :
    LocallyCertified (mentionSome R) t J Γ ↔
      ∀ x ∈ Γ, ∃ F : Finset ι, ↑F ⊆ J ∧
        ∃ y, ∀ x' ∈ Γ, (∀ i ∈ F, t i x' = t i x) → R x' y := by
  constructor
  · intro h x hx
    obtain ⟨F, hFJ, y, hy⟩ := h x hx
    exact ⟨F, hFJ, y, fun x' hx' hag => hy x' ⟨hx', hag⟩⟩
  · intro h x hx
    obtain ⟨F, hFJ, y, hy⟩ := h x hx
    exact ⟨F, hFJ, y, fun x' hx' => hy x' hx'.1 hx'.2⟩

/-- The tests read along the route of `x` certify `x`: success at `x` within `J` and allowance `n`
yields a finite `F ⊆ J` with at most `n` tests (those on `x`'s branch) and a response acceptable on
`x`'s `F`-cell. -/
theorem certificate_of_settlesAt_card (R : X → Y → Prop) (t : ι → X → O) (J : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) (Γ : Set X) (x : X), σ.Within J n → settlesAt R t σ Γ x →
      ∃ F : Finset ι, ↑F ⊆ J ∧ F.card ≤ n ∧
        ∃ y, ∀ x' ∈ Γ, (∀ i ∈ F, t i x' = t i x) → R x' y := by
  classical
  intro σ
  induction σ with
  | stop y => exact fun _ _ _ _ h => ⟨∅, by simp, by simp, y, fun x' hx' _ => h x' hx'⟩
  | ask i k ih =>
    intro n Γ x hw h
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨hiJ, hk⟩ := hw
      obtain ⟨F, hFJ, hFn, y, hy⟩ := ih (t i x) n _ x (hk _) h
      refine ⟨insert i F, ?_, (Finset.card_insert_le i F).trans (by omega), y,
        fun x' hx' hag => hy x' ⟨hx', hag i (Finset.mem_insert_self _ _)⟩
          fun j hj => hag j (Finset.mem_insert_of_mem hj)⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset hiJ hFJ

/-- The tests read along the route of `x` certify `x` (card bound dropped). -/
theorem certificate_of_settlesAt (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (σ : Strat ι O Y) (n : ℕ) (Γ : Set X) (x : X) (hw : σ.Within J n)
    (hs : settlesAt R t σ Γ x) :
    ∃ F : Finset ι, ↑F ⊆ J ∧ ∃ y, ∀ x' ∈ Γ, (∀ i ∈ F, t i x' = t i x) → R x' y :=
  let ⟨F, hFJ, _, hy⟩ := certificate_of_settlesAt_card R t J σ n Γ x hw hs
  ⟨F, hFJ, hy⟩

/-- Read the tests of `L` in order whatever the outcomes, then answer `y`. -/
def readThen : List ι → Y → Strat ι O Y
  | [], y => .stop y
  | i :: L, y => .ask i (fun _ => readThen L y)

theorem readThen_within (J : Set ι) (y : Y) :
    ∀ L : List ι, (∀ i ∈ L, i ∈ J) → (readThen (O := O) L y).Within J L.length
  | [], _ => trivial
  | i :: L, h => ⟨h i List.mem_cons_self,
      fun _ => readThen_within J y L (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem settlesAt_readThen (R : X → Y → Prop) (t : ι → X → O) (y : Y) (x : X) :
    ∀ (L : List ι) (Γ : Set X),
      settlesAt R t (readThen L y) Γ x ↔ ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y
  | [], Γ => by simp [readThen, settlesAt]
  | i :: L, Γ => by
      simp only [readThen, settlesAt]
      rw [settlesAt_readThen R t y x L]
      constructor
      · intro h x' hx' hag
        exact h x' ⟨hx', hag i List.mem_cons_self⟩ fun j hj => hag j (List.mem_cons_of_mem _ hj)
      · rintro h x' ⟨hx', hi⟩ hag
        refine h x' hx' fun j hj => ?_
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hi
        · exact hag j hj

/-- **(C), the per-case reading.** For `mentionSome R`, local certificates are exactly: each case
of `Γ` admits a successful course within `J` at some allowance that may depend on the case. -/
theorem locallyCertified_iff_forall_exists_settlesAt (R : X → Y → Prop) (t : ι → X → O)
    (J : Set ι) (Γ : Set X) :
    LocallyCertified (mentionSome R) t J Γ ↔
      ∀ x ∈ Γ, ∃ n, ∃ σ : Strat ι O Y, σ.Within J n ∧ settlesAt R t σ Γ x := by
  rw [locallyCertified_mentionSome_iff]
  constructor
  · intro h x hx
    obtain ⟨F, hFJ, y, hy⟩ := h x hx
    refine ⟨F.toList.length, readThen F.toList y,
      readThen_within J y _ fun i hi => hFJ (Finset.mem_toList.1 hi), ?_⟩
    rw [settlesAt_readThen]
    exact fun x' hx' hag => hy x' hx' fun i hi => hag i (Finset.mem_toList.2 hi)
  · rintro h x hx
    obtain ⟨n, σ, hw, hs⟩ := h x hx
    exact certificate_of_settlesAt R t J σ n Γ x hw hs

/-- Pointwise settleability at one allowance (A009's `PointSettleable`, any `J`) gives local
certificates. -/
theorem locallyCertified_of_pointSettleable (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (n : ℕ) (Γ : Set X) (h : PointSettleable R t J n Γ) :
    LocallyCertified (mentionSome R) t J Γ :=
  (locallyCertified_iff_forall_exists_settlesAt R t J Γ).2 fun x hx =>
    let ⟨σ, hw, hs⟩ := h x hx
    ⟨n, σ, hw, hs⟩

/-- Uniform settleability (any `J`, possibly infinite, any allowance) gives local certificates. -/
theorem locallyCertified_of_settleable (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (n : ℕ) (Γ : Set X) (h : Settleable R t J n Γ) :
    LocallyCertified (mentionSome R) t J Γ :=
  locallyCertified_of_pointSettleable R t J n Γ (settleable_pointSettleable R t J n Γ h)

variable [TopologicalSpace O] [DiscreteTopology O]

/-- **(C), settling.** Compact profile image, local certificates and some response: one finite
`K ⊆ J` read in full settles `Γ` within `K.card` readings (with access `K`, hence with access `J`).
-/
theorem exists_settleable_of_isCompact [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ))
    (h : LocallyCertified (mentionSome R) t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ Settleable R t (↑K : Set ι) K.card Γ ∧
      Settleable R t J K.card Γ := by
  obtain ⟨K, hKJ, hK⟩ := exists_finite_sufficient_of_isCompact (mentionSome_down R) hc h
  have hcell : ∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ K.toList, t i x' = t i x) → R x' y := by
    intro x hx
    obtain ⟨y, hy⟩ := hK x hx
    exact ⟨y, fun x' hx' hag => hy x' ⟨hx', fun i hi => hag i (Finset.mem_toList.2 hi)⟩⟩
  refine ⟨K, hKJ, ?_, ?_⟩
  · rw [← Finset.length_toList]
    exact settleable_readAll R t _ K.toList (fun i hi => Finset.mem_toList.1 hi) Γ hcell
  · rw [← Finset.length_toList]
    exact settleable_readAll R t J K.toList (fun i hi => hKJ (Finset.mem_toList.1 hi)) Γ hcell

/-- The same through B011's `exists_settleable_iff_sufficient`, with access `K`. -/
theorem exists_settleable_of_isCompact' [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ))
    (h : LocallyCertified (mentionSome R) t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ ∃ n, Settleable R t (↑K : Set ι) n Γ := by
  obtain ⟨K, hKJ, hK⟩ := exists_finite_sufficient_of_isCompact (mentionSome_down R) hc h
  exact ⟨K, hKJ, (exists_settleable_iff_sufficient R t K Γ).2 hK⟩

/-- **(C), the equivalence.** Under compact profile image and `[Nonempty Y]`: settleable with
access `J` at some allowance ⇔ local certificates. -/
theorem settleable_iff_locallyCertified_of_isCompact [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) :
    (∃ n, Settleable R t J n Γ) ↔ LocallyCertified (mentionSome R) t J Γ :=
  ⟨fun ⟨n, h⟩ => locallyCertified_of_settleable R t J n Γ h,
    fun h => let ⟨K, _, _, hK⟩ := exists_settleable_of_isCompact R t J Γ hc h; ⟨K.card, hK⟩⟩

/-- **(C), against A009's pointwise notion.** Under compact profile image and `[Nonempty Y]`,
local certificates ⇔ `PointSettleable` at some (uniform) allowance. -/
theorem pointSettleable_iff_locallyCertified_of_isCompact [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) :
    (∃ n, PointSettleable R t J n Γ) ↔ LocallyCertified (mentionSome R) t J Γ :=
  ⟨fun ⟨n, h⟩ => locallyCertified_of_pointSettleable R t J n Γ h,
    fun h => let ⟨n, hn⟩ := (settleable_iff_locallyCertified_of_isCompact R t J Γ hc).2 h
      ⟨n, settleable_pointSettleable R t J n Γ hn⟩⟩

end Settling

/-! ## (C) Without compactness, local certificates do not give `PointSettleable` at one allowance -/

section ListExample

/-- Situations: finite bit strings. Test `j` reads position `j` (`none` past the end). -/
def lT (j : ℕ) (w : List Bool) : Option Bool := w[j]?

/-- The acceptable response names the string exactly. -/
def lR (w v : List Bool) : Prop := w = v

/-- Every string `w` is certified by the tests `0, …, |w|`. -/
theorem list_locallyCertified : LocallyCertified (mentionSome lR) lT Set.univ Set.univ := by
  intro w _
  refine ⟨Finset.range (w.length + 1), Set.subset_univ _, w, fun v hv => ?_⟩
  have hag : ∀ j ≤ w.length, v[j]? = w[j]? := fun j hj =>
    hv.2 j (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
  show v = w
  have hlen : v.length ≤ w.length := by
    have h := hag w.length le_rfl
    rw [List.getElem?_eq_none_iff.2 le_rfl] at h
    exact List.getElem?_eq_none_iff.1 h
  apply List.ext_getElem?
  intro j
  by_cases hj : j ≤ w.length
  · exact hag j hj
  · rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)]

/-- No set of at most `n` tests certifies the all-`false` string of length `n + 1`. -/
theorem list_no_small_certificate (n : ℕ) (F : Finset ℕ) (hF : F.card ≤ n) :
    ¬ ∃ y, ∀ v ∈ (Set.univ : Set (List Bool)),
      (∀ i ∈ F, lT i v = lT i (List.replicate (n + 1) false)) → lR v y := by
  rintro ⟨y, hy⟩
  obtain ⟨j, hjr, hjF⟩ : ∃ j ∈ Finset.range (n + 1), j ∉ F := by
    by_contra h
    push_neg at h
    have := Finset.card_le_card (fun j hj => h j hj : Finset.range (n + 1) ⊆ F)
    simp at this
    omega
  have hj : j < n + 1 := Finset.mem_range.1 hjr
  have h1 : lR (List.replicate (n + 1) false) y := hy _ trivial (fun _ _ => rfl)
  have h2 : lR ((List.replicate (n + 1) false).set j true) y := hy _ trivial (fun i hi => by
    have hne : j ≠ i := fun e => hjF (e ▸ hi)
    simp [lT, hne])
  have e : (List.replicate (n + 1) false).set j true = List.replicate (n + 1) false :=
    h2.trans h1.symm
  have := congrArg (fun l : List Bool => l[j]?) e
  simp [hj] at this

/-- Hence, for no allowance `n` is the inquiry pointwise settleable, although it is locally
certified: A009's `PointSettleable` (one allowance for all cases) is strictly stronger than local
certificates (a per-case allowance). -/
theorem list_not_pointSettleable (n : ℕ) :
    ¬ PointSettleable lR lT Set.univ n (Set.univ : Set (List Bool)) := by
  intro h
  obtain ⟨σ, hw, hs⟩ := h (List.replicate (n + 1) false) trivial
  obtain ⟨F, -, hF, y, hy⟩ :=
    certificate_of_settlesAt_card lR lT Set.univ σ n Set.univ _ hw hs
  exact list_no_small_certificate n F hF ⟨y, hy⟩

/-- **Separation.** Local certificates hold, yet no single allowance gives pointwise settling. -/
theorem locallyCertified_not_pointSettleable :
    LocallyCertified (mentionSome lR) lT Set.univ (Set.univ : Set (List Bool)) ∧
      ∀ n, ¬ PointSettleable lR lT Set.univ n (Set.univ : Set (List Bool)) :=
  ⟨list_locallyCertified, list_not_pointSettleable⟩

end ListExample

end Choice.Compactness
