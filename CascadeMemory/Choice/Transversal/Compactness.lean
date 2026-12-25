import CascadeMemory.Choice.Transversal.BoundaryWitnesses
import CascadeMemory.Settling.Obstructions.Limits
import CascadeMemory.Settling.Strategies.FreeAccess

/-!
# When infinite access has a finite sufficient sub-choice

**(A)** Tests `t i : X → O i`, each `O i` discrete; profile `x ↦ (t i x)_{i ∈ J}`. If the closure of the profile image
of `Γ` is compact, in particular if tests have finitely many outcomes, some finite `K ⊆ J` has all its cells on `Γ` in
the downward-closed demand `I` exactly when each profile in the closure has a finite certificate, whether or not a case
has that profile (`exists_finset_iff_closure`; `exists_finite_sufficient_iff_closure`, the `Sufficient` form).  If the
profile image itself is compact, it is enough that every `x ∈ Γ` has a finite `F ⊆ J` whose `F`-cell of `x` in `Γ` lies
in `I` (*local certificates*, `LocallyCertified`; `exists_finset_of_isCompact`).

**(B)** A finite sufficient `K ⊆ J` is itself a local certificate everywhere
(`locallyCertified_of_sufficient`), so under compact image the two coincide
(`exists_finite_sufficient_iff_locallyCertified`). Local certificates imply sufficiency of all of
`J` (`LocallyCertified.sufficient`). Neither hypothesis can be dropped: the ℕ example
(`nat_locallyCertified`, `nat_profile_not_compact`; no finite choice is sufficient) and the Cantor example
(`cantor_profile_image_closed`, `cantor_boundary`), where the certificate fails at the all-`false` point only
(`cantor_not_certified_at_zero`, `cantor_certified_elsewhere`).

**(C)** For `mentionSome R`, local certificates say: each case has a finite `F ⊆ J` and a response
acceptable throughout its `F`-cell. This is exactly per-case settling with a per-case allowance
(`locallyCertified_iff_forall_exists_settlesAt`). Every uniform `Settleable R t J n Γ` (any `J`) gives local
certificates (`locallyCertified_of_settleable`); conversely under compact image and `[Nonempty Y]` local
certificates give `Settleable R t J K.card Γ` for a finite `K ⊆ J`
(`exists_settleable_of_isCompact`), so settleable at some allowance ⇔ local certificates ⇔
`∃ n, PointSettleable R t J n Γ` (`settleable_iff_locallyCertified_of_isCompact`,
`pointSettleable_iff_locallyCertified_of_isCompact`). Without compactness `PointSettleable` at one
allowance is strictly stronger than local certificates (`locallyCertified_not_pointSettleable`:
finite bit strings, test `j` reads position `j`).
-/

namespace Cascade.Choice.Transversal.Compactness

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal Settling
  BoundaryWitnesses
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-! ## (A) Certificates at limit profiles, dependent outcome types -/

section Dependent

variable {X ι : Type} {O : ι → Type} [∀ i, TopologicalSpace (O i)] [∀ i, DiscreteTopology (O i)]

theorem mem_closure_profile_iff {t : ∀ i, X → O i} {Γ : Set X} {p : ∀ i, O i} :
    p ∈ closure ((fun x i => t i x) '' Γ) ↔ ∀ F : Finset ι, ∃ x ∈ Γ, ∀ i ∈ F, t i x = p i := by
  rw [mem_closure_iff]
  constructor
  · intro h F
    obtain ⟨_, hp, x, hx, rfl⟩ := h ((F : Set ι).pi fun i => {p i})
      (isOpen_set_pi F.finite_toSet fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact ⟨x, hx, hp⟩
  · intro h U hU hp
    obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hU p hp
    obtain ⟨x, hx, hxp⟩ := h F
    exact ⟨_, hF fun i hi => by simpa only [hxp i hi] using (hu i hi).2, x, hx, rfl⟩

theorem certificate_of_mem_closure {I : Set (Set X)} {t : ∀ i, X → O i} {J : Set ι} {Γ : Set X} {K : Finset ι}
    (hK : ↑K ⊆ J) (h : ∀ x ∈ Γ, {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I) {p : ∀ i : J, O i}
    (hp : p ∈ closure ((fun x (i : J) => t i x) '' Γ)) : ∃ F : Finset J, {y ∈ Γ | ∀ i ∈ F, t i y = p i} ∈ I := by
  classical
  obtain ⟨x, hx, hxp⟩ := mem_closure_profile_iff.1 hp (K.subtype (· ∈ J))
  refine ⟨K.subtype (· ∈ J), ?_⟩
  convert h x hx using 1
  ext y
  simp only [Finset.mem_subtype, Subtype.forall] at hxp ⊢
  exact and_congr_right fun _ => ⟨fun hy i hi => (hy i (hK hi) hi).trans (hxp i (hK hi) hi).symm,
    fun hy i _ hi => (hy i hi).trans (hxp i _ hi)⟩

theorem exists_finset_iff_closure {I : Set (Set X)} (hI : IsLowerSet I) {t : ∀ i, X → O i} {J : Set ι} {Γ : Set X}
    (hc : IsCompact (closure ((fun x (i : J) => t i x) '' Γ))) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ ∀ x ∈ Γ, {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I) ↔
      ∀ p ∈ closure ((fun x (i : J) => t i x) '' Γ), ∃ F : Finset J, {y ∈ Γ | ∀ i ∈ F, t i y = p i} ∈ I := by
  classical
  refine ⟨fun ⟨K, hK, h⟩ p hp => certificate_of_mem_closure hK h hp, fun h => ?_⟩
  choose! F hF using h
  obtain ⟨T, hTc, hT⟩ := hc.elim_nhds_subcover (fun p => (F p : Set J).pi fun i => {p i}) fun p _ =>
    set_pi_mem_nhds (F p).finite_toSet fun _ _ => mem_nhds_discrete.2 rfl
  refine ⟨(T.biUnion F).map (Function.Embedding.subtype _), by simp, fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hT (subset_closure ⟨x, hx, rfl⟩))
  refine hI (a := {y ∈ Γ | ∀ i ∈ F p, t i y = p i}) (fun y hy => ⟨hy.1, fun i hi => ?_⟩) (hF p (hTc p hp))
  exact (hy.2 i (by simpa using ⟨p, hp, hi⟩)).trans (hxp i hi)

theorem exists_finset_of_isCompact {I : Set (Set X)} (hI : IsLowerSet I)
    (t : ∀ i, X → O i) (J : Set ι) (Γ : Set X)
    (hc : IsCompact ((fun x (i : J) => t i x) '' Γ))
    (hloc : ∀ x ∈ Γ, ∃ F : Finset ι, ↑F ⊆ J ∧ {y | y ∈ Γ ∧ ∀ i ∈ F, t i y = t i x} ∈ I) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ ∀ x ∈ Γ, {y | y ∈ Γ ∧ ∀ i ∈ K, t i y = t i x} ∈ I := by
  classical
  rw [exists_finset_iff_closure hI (hc.isClosed.closure_eq.symm ▸ hc), hc.isClosed.closure_eq]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨F, hF, h⟩ := hloc x hx
  refine ⟨F.subtype (· ∈ J), hI ?_ h⟩
  exact fun y hy => ⟨hy.1, fun i hi => hy.2 ⟨i, hF hi⟩ (by simpa using hi)⟩

end Dependent

/-! ## (A, B) The `Sufficient` form: one outcome type -/

section Sufficient

variable {X ι O : Type}

/-- **Local certificates**: every `x ∈ Γ` has a finite `F ⊆ J` whose joint cell of `x`
in `Γ` lies in `I`. -/
def LocallyCertified (I : Issue X) (t : ι → X → O) (J : Set ι) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∃ F : Finset ι, ↑F ⊆ J ∧ jointCell t (↑F : Set ι) Γ x ∈ I

variable {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem locallyCertified_of_sufficient {K : Finset ι} (hK : ↑K ⊆ J)
    (h : Sufficient I t (↑K : Set ι) Γ) : LocallyCertified I t J Γ :=
  fun x hx => ⟨K, hK, h x hx⟩

theorem LocallyCertified.sufficient (hI : IsLowerSet I) (h : LocallyCertified I t J Γ) :
    Sufficient I t J Γ := by
  intro x hx
  obtain ⟨F, hFJ, hF⟩ := h x hx
  exact hI (a := jointCell t (↑F : Set ι) Γ x) (fun y hy => ⟨hy.1, fun i hi => hy.2 i (hFJ hi)⟩) hF

variable [TopologicalSpace O] [DiscreteTopology O]

theorem exists_finite_sufficient_iff_closure (hI : IsLowerSet I)
    (hc : IsCompact (closure ((fun x (i : J) => t i x) '' Γ))) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t K Γ) ↔ ∀ p ∈ closure ((fun x (i : J) => t i x) '' Γ),
      ∃ F : Finset J, {y ∈ Γ | ∀ i ∈ F, t i y = p i} ∈ I :=
  exists_finset_iff_closure (O := fun _ => O) hI hc

theorem exists_finite_sufficient_iff_locallyCertified (hI : IsLowerSet I)
    (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t (↑K : Set ι) Γ) ↔ LocallyCertified I t J Γ :=
  ⟨fun ⟨_, hK, h⟩ => locallyCertified_of_sufficient hK h,
    exists_finset_of_isCompact (O := fun _ => O) hI t J Γ hc⟩

end Sufficient

/-! ## (B) Each hypothesis is needed -/

section Boundary

theorem nat_locallyCertified :
    LocallyCertified (mentionSome (fun x y : ℕ => x = y)) Limits.InfiniteFamily.t Set.univ Set.univ := by
  intro x _
  refine ⟨{x}, Set.subset_univ _, x, fun y hy => ?_⟩
  have := hy.2 x (by simp)
  simpa [Limits.InfiniteFamily.t] using this

theorem nat_profile_not_compact :
    ¬ IsCompact ((fun x (i : (Set.univ : Set ℕ)) => Limits.InfiniteFamily.t i x) '' (Set.univ : Set ℕ)) := by
  intro hc
  obtain ⟨K, -, hK⟩ :=
    (exists_finite_sufficient_iff_locallyCertified (mentionSome_down _) hc).2 nat_locallyCertified
  obtain ⟨n, hn⟩ := (exists_settleable_iff_sufficient _ _ K _).2 hK
  exact Limits.InfiniteFamily.never n (settleable_mono _ _ (Set.subset_univ _) le_rfl subset_rfl hn)

theorem cantor_profile_image_closed :
    IsClosed ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) := by
  have : ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun f => ⟨fun n => f ⟨n, trivial⟩, trivial, rfl⟩
  rw [this]
  exact isClosed_univ

theorem cantor_not_certified_at_zero (F : Finset ℕ) :
    jointCell cT (↑F : Set ℕ) Set.univ (fun _ => false) ∉ mentionSome cR := by
  rintro ⟨b, hb⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
  have h0 := hb (fun _ => false) ⟨trivial, fun _ _ => rfl⟩
  have h1 := hb (fun n => decide (n = m)) ⟨trivial, fun i hi => by
    have : i ≠ m := fun e => hm (e ▸ hi)
    simp [cT, this]⟩
  have hb' : b = «true» := h0.2 fun _ => rfl
  have := (h1.1 hb') m
  simp at this

theorem cantor_certified_elsewhere (x : ℕ → Bool) (hx : ∃ n, x n = true) :
    ∃ F : Finset ℕ, jointCell cT (↑F : Set ℕ) Set.univ x ∈ mentionSome cR := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨{n}, false, fun y hy => ?_⟩
  have : y n = «true» := by
    have := hy.2 n (by simp)
    simpa [cT, hn] using this
  simp only [cR]
  constructor
  · intro h; exact absurd h (by simp)
  · intro h; rw [h n] at this; exact absurd this (by simp)

theorem cantor_boundary :
    IsClosed ((fun x (i : (Set.univ : Set ℕ)) => cT i x) '' (Set.univ : Set (ℕ → Bool))) ∧
    Sufficient (mentionSome cR) cT Set.univ Set.univ ∧
    ¬ LocallyCertified (mentionSome cR) cT Set.univ Set.univ ∧
    ∀ K : Finset ℕ, ¬ Sufficient (mentionSome cR) cT (↑K : Set ℕ) Set.univ :=
  ⟨cantor_profile_image_closed, cantor_sufficient,
    fun h => by
      obtain ⟨F, -, hF⟩ := h (fun _ => false) trivial
      exact cantor_not_certified_at_zero F hF,
    fun K h => cantor_not_certified_at_zero K (h _ trivial)⟩

end Boundary

/-! ## (C) Settling: local certificates are per-case settling at per-case allowance -/

section Settling

variable {X Y ι O : Type}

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

theorem locallyCertified_iff_forall_exists_settlesAt (R : X → Y → Prop) (t : ι → X → O)
    (J : Set ι) (Γ : Set X) :
    LocallyCertified (mentionSome R) t J Γ ↔
      ∀ x ∈ Γ, ∃ n, ∃ σ : Tree ι O Y, σ.Within J n ∧ settlesAt R t σ Γ x := by
  simp only [locallyCertified_mentionSome_iff, Settling.FreeAccess.exists_settlesAt_iff]
  exact forall₂_congr fun x hx => ⟨fun ⟨F, hFJ, h⟩ => ⟨F.card, F, hFJ, le_rfl, h⟩, fun ⟨_, F, hFJ, _, h⟩ => ⟨F, hFJ, h⟩⟩

theorem locallyCertified_of_pointSettleable (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (n : ℕ) (Γ : Set X) (h : PointSettleable R t J n Γ) :
    LocallyCertified (mentionSome R) t J Γ :=
  (locallyCertified_iff_forall_exists_settlesAt R t J Γ).2 fun x hx =>
    let ⟨σ, hw, hs⟩ := h x hx
    ⟨n, σ, hw, hs⟩

theorem locallyCertified_of_settleable (R : X → Y → Prop) (t : ι → X → O) (J : Set ι)
    (n : ℕ) (Γ : Set X) (h : Settleable R t J n Γ) :
    LocallyCertified (mentionSome R) t J Γ :=
  locallyCertified_of_pointSettleable R t J n Γ (settleable_pointSettleable R t J n Γ h)

variable [TopologicalSpace O] [DiscreteTopology O]

theorem exists_settleable_of_isCompact [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ))
    (h : LocallyCertified (mentionSome R) t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ Settleable R t (↑K : Set ι) K.card Γ ∧
      Settleable R t J K.card Γ := by
  obtain ⟨K, hKJ, hK⟩ := (exists_finite_sufficient_iff_locallyCertified (mentionSome_down R) hc).2 h
  have hcell : ∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ K.toList, t i x' = t i x) → R x' y := by
    intro x hx
    obtain ⟨y, hy⟩ := hK x hx
    exact ⟨y, fun x' hx' hag => hy x' ⟨hx', fun i hi => hag i (Finset.mem_toList.2 hi)⟩⟩
  refine ⟨K, hKJ, ?_, ?_⟩
  · rw [← Finset.length_toList]
    exact Settling.FreeAccess.settleable_readAll R t _ K.toList (fun i hi => Finset.mem_toList.1 hi) Γ hcell
  · rw [← Finset.length_toList]
    exact Settling.FreeAccess.settleable_readAll R t J K.toList (fun i hi => hKJ (Finset.mem_toList.1 hi)) Γ hcell

theorem settleable_iff_locallyCertified_of_isCompact [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (J : Set ι) (Γ : Set X) (hc : IsCompact ((fun x (i : J) => t i x) '' Γ)) :
    (∃ n, Settleable R t J n Γ) ↔ LocallyCertified (mentionSome R) t J Γ :=
  ⟨fun ⟨n, h⟩ => locallyCertified_of_settleable R t J n Γ h,
    fun h => let ⟨K, _, _, hK⟩ := exists_settleable_of_isCompact R t J Γ hc h; ⟨K.card, hK⟩⟩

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
  have e : (List.replicate (n + 1) false).set j true = List.replicate (n + 1) «false» :=
    h2.trans h1.symm
  have := congrArg (fun l : List Bool => l[j]?) e
  simp [hj] at this

theorem list_not_pointSettleable (n : ℕ) :
    ¬ PointSettleable lR lT Set.univ n (Set.univ : Set (List Bool)) := by
  intro h
  obtain ⟨σ, hw, hs⟩ := h (List.replicate (n + 1) false) trivial
  obtain ⟨F, -, hF, y, hy⟩ :=
    Settling.FreeAccess.certificate_of_settlesAt_card lR lT Set.univ σ n Set.univ _ hw hs
  exact list_no_small_certificate n F hF ⟨y, hy⟩

theorem locallyCertified_not_pointSettleable :
    LocallyCertified (mentionSome lR) lT Set.univ (Set.univ : Set (List Bool)) ∧
      ∀ n, ¬ PointSettleable lR lT Set.univ n (Set.univ : Set (List Bool)) :=
  ⟨list_locallyCertified, list_not_pointSettleable⟩

end ListExample

end Cascade.Choice.Transversal.Compactness
