import Research.A007.Joint

/-!
# A008: partner equivalence of left sides, hitting profiles, revision and embedding

Research Lean, commission A008 (formalizer-2). Not part of any release.

A *left side* is a relation `L : U → T → Prop` (reading `u`, separator value `t`); a *partner* is
`R : T → V → Prop`; the joint field is the composition `Relation.Comp L R`. Two left sides are
`P`-equivalent when they compose to the same field with every partner in `P`.

1. `pequiv_iff_profileEq`: `P`-equivalence is equality of hitting profiles on `Tests P`;
   profiles on a family and on its union-closure agree (`profileEq_unionClosure_iff`); when the
   union-closure contains every singleton, `P`-equivalence is equality of relations
   (`pequiv_iff_eq_of_singletons`), recovering A007's minimality (`a007_comp_all_eq_iff`).
2. The Bool example (`L1_pequiv_L2_const`, `R0_separates`).
3. Admission-indexed sides: equivalence at `∅` does not survive one withdrawal
   (`withdrawal_breaks_antitone`, `withdrawal_breaks_monotone`); indexed equivalence is pointwise
   profile equality (`iequiv_iff_profileEq`, `jequiv_iff_profileEq`).
4. Embedding: effective tests are preimages (`tests_embed`); a `P`-sufficient report stays
   sufficient after embedding iff every effective test is in the union-closure of `Tests P`
   (`sufficient_after_embedding_iff`); counterexample `embedding_breaks`.
-/

namespace Research.A008.Partner

/-! ## 1. Test sets and hitting profiles -/

section Basic

variable {U T V : Type*}

/-! Relational composition `L ; R` is Mathlib's `Relation.Comp`
(`Relation.Comp L R u v ↔ ∃ t, L u t ∧ R t v`); this file formerly carried
its own copy `comp` (and its own `comp_assoc`, now `Relation.comp_assoc`). -/

/-- `P`-equivalence of left sides: equal composition with every partner in `P`. -/
def PEquiv (P : Set (T → V → Prop)) (L L' : U → T → Prop) : Prop :=
  ∀ R ∈ P, Relation.Comp L R = Relation.Comp L' R

/-- The test sets of a partner class: the fibres `{t | R t v}`, `R ∈ P`, `v : V`. -/
def Tests (P : Set (T → V → Prop)) : Set (Set T) :=
  {S | ∃ R ∈ P, ∃ v, S = {t | R t v}}

/-- The fibre `L(u)` meets `S`. -/
def Hits (L : U → T → Prop) (u : U) (S : Set T) : Prop :=
  ∃ t ∈ S, L u t

/-- Equal hitting profiles on a family `𝒮` of test sets. -/
def ProfileEq (𝒮 : Set (Set T)) (L L' : U → T → Prop) : Prop :=
  ∀ u, ∀ S ∈ 𝒮, Hits L u S ↔ Hits L' u S

/-- Closure of a family under arbitrary unions (the empty union included). -/
def UnionClosure (𝒮 : Set (Set T)) : Set (Set T) :=
  {S | ∃ F ⊆ 𝒮, S = ⋃₀ F}

theorem comp_iff_hits (L : U → T → Prop) (R : T → V → Prop) (u : U) (v : V) :
    Relation.Comp L R u v ↔ Hits L u {t | R t v} :=
  ⟨fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩, fun ⟨t, h2, h1⟩ => ⟨t, h1, h2⟩⟩

/-- **Test-set characterization.** `L ~P L'` iff, for every reading `u` and every test set
`S ∈ Tests P`, the fibres `L(u)` and `L'(u)` both meet `S` or both miss it. -/
theorem pequiv_iff_profileEq (P : Set (T → V → Prop)) (L L' : U → T → Prop) :
    PEquiv P L L' ↔ ProfileEq (Tests P) L L' := by
  constructor
  · rintro h u S ⟨R, hR, v, rfl⟩
    rw [← comp_iff_hits, ← comp_iff_hits, h R hR]
  · intro h R hR
    funext u v
    apply propext
    rw [comp_iff_hits, comp_iff_hits]
    exact h u _ ⟨R, hR, v, rfl⟩

theorem hits_sUnion (L : U → T → Prop) (u : U) (F : Set (Set T)) :
    Hits L u (⋃₀ F) ↔ ∃ S ∈ F, Hits L u S := by
  constructor
  · rintro ⟨t, ⟨S, hS, ht⟩, hL⟩
    exact ⟨S, hS, t, ht, hL⟩
  · rintro ⟨S, hS, t, ht, hL⟩
    exact ⟨t, ⟨S, hS, ht⟩, hL⟩

theorem subset_unionClosure (𝒮 : Set (Set T)) : 𝒮 ⊆ UnionClosure 𝒮 :=
  fun S hS => ⟨{S}, Set.singleton_subset_iff.2 hS, (Set.sUnion_singleton S).symm⟩

/-- Equal profiles on `𝒮` give equal profiles on any family inside the union-closure of `𝒮`. -/
theorem profileEq_of_subset_unionClosure {𝒮 𝒮' : Set (Set T)} (h : 𝒮' ⊆ UnionClosure 𝒮)
    {L L' : U → T → Prop} (hp : ProfileEq 𝒮 L L') : ProfileEq 𝒮' L L' := by
  intro u S hS
  obtain ⟨F, hF, rfl⟩ := h hS
  rw [hits_sUnion, hits_sUnion]
  exact ⟨fun ⟨A, hA, hh⟩ => ⟨A, hA, (hp u A (hF hA)).1 hh⟩,
    fun ⟨A, hA, hh⟩ => ⟨A, hA, (hp u A (hF hA)).2 hh⟩⟩

/-- Profile equality on a family and on its union-closure coincide. -/
theorem profileEq_unionClosure_iff (𝒮 : Set (Set T)) (L L' : U → T → Prop) :
    ProfileEq (UnionClosure 𝒮) L L' ↔ ProfileEq 𝒮 L L' :=
  ⟨fun h u S hS => h u S (subset_unionClosure 𝒮 hS),
    profileEq_of_subset_unionClosure (fun _ h => h)⟩

/-- `P`-equivalence is profile equality on the union-closure of `Tests P`. -/
theorem pequiv_iff_profileEq_unionClosure (P : Set (T → V → Prop)) (L L' : U → T → Prop) :
    PEquiv P L L' ↔ ProfileEq (UnionClosure (Tests P)) L L' :=
  (pequiv_iff_profileEq P L L').trans (profileEq_unionClosure_iff _ L L').symm

/-- **Necessity of the union-closure.** If, for every pair of (reading-constant suffices)
left sides on a nonempty reading type, equal profiles on `𝒮` force equal hits on `S`, then `S`
is a union of members of `𝒮`. Witness for `t ∈ S` outside every `A ∈ 𝒮` with `A ⊆ S`: the fibres
`{t} ∪ Sᶜ` and `Sᶜ`. -/
theorem mem_unionClosure_of_forall [Nonempty U] {𝒮 : Set (Set T)} {S : Set T}
    (h : ∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' → ∀ u, (Hits L u S ↔ Hits L' u S)) :
    S ∈ UnionClosure 𝒮 := by
  refine ⟨{A | A ∈ 𝒮 ∧ A ⊆ S}, fun A hA => hA.1, ?_⟩
  apply Set.Subset.antisymm
  · intro t htS
    by_contra hnot
    obtain ⟨u0⟩ := ‹Nonempty U›
    have key := h (fun _ x => x = t ∨ x ∉ S) (fun _ x => x ∉ S) ?_ u0
    · obtain ⟨x, hxS, hx⟩ := key.1 ⟨t, htS, Or.inl rfl⟩
      exact hx hxS
    · intro u A hA
      constructor
      · rintro ⟨x, hxA, hx | hx⟩
        · have htA : t ∈ A := hx ▸ hxA
          by_contra hno
          apply hnot
          refine ⟨A, ⟨hA, fun y hyA => ?_⟩, htA⟩
          by_contra hyS
          exact hno ⟨y, hyA, hyS⟩
        · exact ⟨x, hxA, hx⟩
      · rintro ⟨x, hxA, hx⟩
        exact ⟨x, hxA, Or.inr hx⟩
  · exact Set.sUnion_subset fun A hA => hA.2

/-- **Profile refinement is union-closure inclusion.** On a nonempty reading type, equal profiles
on `𝒮` force equal profiles on `𝒮'` (for all left sides) iff `𝒮' ⊆ UnionClosure 𝒮`. -/
theorem profileEq_imp_iff_subset_unionClosure [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L L' : U → T → Prop, ProfileEq 𝒮 L L' → ProfileEq 𝒮' L L') ↔ 𝒮' ⊆ UnionClosure 𝒮 :=
  ⟨fun h S hS => mem_unionClosure_of_forall (fun L L' hp u => h L L' hp u S hS),
    fun h _ _ => profileEq_of_subset_unionClosure h⟩

theorem hits_singleton (L : U → T → Prop) (u : U) (t : T) : Hits L u {t} ↔ L u t :=
  ⟨fun ⟨x, hx, h⟩ => (Set.mem_singleton_iff.1 hx) ▸ h, fun h => ⟨t, rfl, h⟩⟩

/-- If the union-closure of `𝒮` contains every singleton, profile equality is equality. -/
theorem profileEq_iff_eq_of_singletons {𝒮 : Set (Set T)}
    (hs : ∀ t, ({t} : Set T) ∈ UnionClosure 𝒮) (L L' : U → T → Prop) :
    ProfileEq 𝒮 L L' ↔ L = L' := by
  constructor
  · intro h
    funext u t
    have := profileEq_of_subset_unionClosure (𝒮' := Set.range (fun t : T => ({t} : Set T)))
      (by rintro _ ⟨t, rfl⟩; exact hs t) h u {t} ⟨t, rfl⟩
    rw [hits_singleton, hits_singleton] at this
    exact propext this
  · rintro rfl u S _
    exact Iff.rfl

/-- **Singleton tests make `P`-equivalence equality of relations.** -/
theorem pequiv_iff_eq_of_singletons (P : Set (T → V → Prop))
    (hs : ∀ t, ({t} : Set T) ∈ UnionClosure (Tests P)) (L L' : U → T → Prop) :
    PEquiv P L L' ↔ L = L' :=
  (pequiv_iff_profileEq P L L').trans (profileEq_iff_eq_of_singletons hs L L')

/-- All partners, `V` nonempty: equivalence is equality (every singleton is a test). -/
theorem pequiv_univ_iff_eq [Nonempty V] (L L' : U → T → Prop) :
    PEquiv (Set.univ : Set (T → V → Prop)) L L' ↔ L = L' :=
  pequiv_iff_eq_of_singletons _
    (fun t => subset_unionClosure _
      ⟨fun t' _ => t' = t, trivial, Classical.arbitrary V, rfl⟩) L L'

end Basic

/-! ### Recovering A007's minimality (`Research.A007.fields_eq_iff_rel_eq_canonical`) -/

section A007Bridge

variable {T U V : Type}

/-- A007's set-of-pairs composition is Mathlib's `Relation.Comp`, read through membership. -/
theorem a007_comp_iff (RL : Set (T × U)) (RR : Set (T × V)) (u : U) (v : V) :
    (u, v) ∈ Research.A007.comp RL RR ↔
      Relation.Comp (fun u t => (t, u) ∈ RL) (fun t v => (t, v) ∈ RR) u v :=
  Iff.rfl

/-- A007's minimality, as a corollary of `pequiv_univ_iff_eq`: two left interface relations give
the same composition with every right relation (`V` nonempty) iff they are equal. Together with
`Research.A007.field_eq_comp` this is `Research.A007.fields_eq_iff_rel_eq_canonical`. -/
theorem a007_comp_all_eq_iff [Nonempty V] (RL RL' : Set (T × U)) :
    (∀ RR : Set (T × V), Research.A007.comp RL RR = Research.A007.comp RL' RR) ↔ RL = RL' := by
  constructor
  · intro h
    have hp : PEquiv (Set.univ : Set (T → V → Prop))
        (fun u t => (t, u) ∈ RL) (fun u t => (t, u) ∈ RL') := by
      intro R _
      funext u v
      apply propext
      have := congrArg (fun S => (u, v) ∈ S) (h {p | R p.1 p.2})
      simp only [eq_iff_iff] at this
      exact this
    have he := (pequiv_univ_iff_eq _ _).1 hp
    ext ⟨t, u⟩
    exact iff_of_eq (congrFun (congrFun he u) t)
  · rintro rfl _
    rfl

end A007Bridge

/-! ## 2. The Bool example -/

section BoolExample

/-- The diagonal left side. -/
def L1 : Bool → Bool → Prop := fun u t => u = t

/-- The anti-diagonal left side. -/
def L2 : Bool → Bool → Prop := fun u t => u = !t

/-- Constant-reading partners: `R t v ↔ v = c` for every separator value `t`. -/
def Pconst : Set (Bool → Bool → Prop) := {R | ∃ c, ∀ t v, R t v ↔ v = c}

/-- The partner isolating `t = false`. -/
def R0 : Bool → Bool → Prop := fun t v => t = false ∧ v = true

/-- Every test of `Pconst` is `∅` or `univ`. -/
theorem tests_Pconst_sub : Tests Pconst ⊆ {∅, Set.univ} := by
  rintro S ⟨R, ⟨c, hc⟩, v, rfl⟩
  by_cases hv : v = c
  · right
    ext t
    simp [hc, hv]
  · left
    ext t
    simp [hc, hv]

/-- (2a) `L1 ~ L2` for the constant partners. -/
theorem L1_pequiv_L2_const : PEquiv Pconst L1 L2 := by
  rintro R ⟨c, hc⟩
  funext u v
  apply propext
  simp only [Relation.Comp, hc, L1, L2]
  constructor
  · rintro ⟨_, -, h⟩
    exact ⟨!u, by simp, h⟩
  · rintro ⟨_, -, h⟩
    exact ⟨u, rfl, h⟩

/-- (2b) `R0` distinguishes them: `(false, true)` is in `L1 ; R0`, not in `L2 ; R0`. -/
theorem R0_separates : Relation.Comp L1 R0 false true ∧ ¬ Relation.Comp L2 R0 false true := by
  refine ⟨⟨false, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨t, h1, h2, -⟩
  subst h2
  simp [L2] at h1

theorem not_pequiv_R0 : ¬ PEquiv ({R0} : Set (Bool → Bool → Prop)) L1 L2 := by
  intro h
  have := congrFun (congrFun (h R0 rfl) false) true
  have hs := R0_separates
  rw [this] at hs
  exact hs.2 hs.1

end BoolExample

/-! ## 3. Revision stability: admission-indexed sides -/

section Indexed

variable {C C' U T V : Type*}

/-- Indexed equivalence (independent withdrawals): left withdrawal `D ∈ 𝒟`, partner withdrawal
`D' ∈ 𝒟'`, partner `R ∈ P`. -/
def IEquiv (𝒟 : Set (Set C)) (𝒟' : Set (Set C')) (P : Set (Set C' → T → V → Prop))
    (L L' : Set C → U → T → Prop) : Prop :=
  ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟', ∀ R ∈ P, Relation.Comp (L D) (R D') = Relation.Comp (L' D) (R D')

/-- The partners `R D'` with `R ∈ P`, `D' ∈ 𝒟'`. -/
def Flat (𝒟' : Set (Set C')) (P : Set (Set C' → T → V → Prop)) : Set (T → V → Prop) :=
  {R' | ∃ R ∈ P, ∃ D' ∈ 𝒟', R' = R D'}

theorem iequiv_iff_pequiv (𝒟 : Set (Set C)) (𝒟' : Set (Set C')) (P : Set (Set C' → T → V → Prop))
    (L L' : Set C → U → T → Prop) :
    IEquiv 𝒟 𝒟' P L L' ↔ ∀ D ∈ 𝒟, PEquiv (Flat 𝒟' P) (L D) (L' D) := by
  constructor
  · rintro h D hD _ ⟨R, hR, D', hD', rfl⟩
    exact h D hD D' hD' R hR
  · intro h D hD D' hD' R hR
    exact h D hD (R D') ⟨R, hR, D', hD', rfl⟩

/-- **Indexed equivalence is pointwise profile equality** (independent withdrawals). -/
theorem iequiv_iff_profileEq (𝒟 : Set (Set C)) (𝒟' : Set (Set C'))
    (P : Set (Set C' → T → V → Prop)) (L L' : Set C → U → T → Prop) :
    IEquiv 𝒟 𝒟' P L L' ↔ ∀ D ∈ 𝒟, ProfileEq (Tests (Flat 𝒟' P)) (L D) (L' D) := by
  rw [iequiv_iff_pequiv]
  exact forall₂_congr fun D _ => pequiv_iff_profileEq _ _ _

/-- Indexed equivalence (one withdrawal `D` applied to both sides, `C' = C`). -/
def JEquiv (𝒟 : Set (Set C)) (P : Set (Set C → T → V → Prop))
    (L L' : Set C → U → T → Prop) : Prop :=
  ∀ D ∈ 𝒟, ∀ R ∈ P, Relation.Comp (L D) (R D) = Relation.Comp (L' D) (R D)

/-- **Joint withdrawal: indexed equivalence is profile equality at each `D` on the tests of the
partners as they stand at `D`.** -/
theorem jequiv_iff_profileEq (𝒟 : Set (Set C)) (P : Set (Set C → T → V → Prop))
    (L L' : Set C → U → T → Prop) :
    JEquiv 𝒟 P L L' ↔ ∀ D ∈ 𝒟, ProfileEq (Tests ((fun R => R D) '' P)) (L D) (L' D) := by
  refine forall₂_congr fun D _ => ?_
  rw [← pequiv_iff_profileEq]
  constructor
  · rintro h _ ⟨R, hR, rfl⟩
    exact h R hR
  · intro h R hR
    exact h (R D) ⟨R, hR, rfl⟩

/-- Antitone witness (withdrawing shrinks): at `∅` both sides relate the one reading to every
separator value; after withdrawing `()` they keep `{true}` and `{false}` respectively. -/
def W1 : Set Unit → Unit → Bool → Prop := fun D _ t => t = true ∨ D = ∅
def W2 : Set Unit → Unit → Bool → Prop := fun D _ t => t = false ∨ D = ∅

/-- Monotone witness (withdrawing enlarges): empty at `∅`, `{true}` / `{false}` afterwards. -/
def M1 : Set Unit → Unit → Bool → Prop := fun D _ t => t = true ∧ D.Nonempty
def M2 : Set Unit → Unit → Bool → Prop := fun D _ t => t = false ∧ D.Nonempty

/-- The singleton partner `{false}` (constant in its own withdrawal set). -/
def Rsing : Set Unit → Bool → Unit → Prop := fun _ t _ => t = false

theorem W_antitone : Antitone W1 ∧ Antitone W2 := by
  constructor <;>
  · intro D D' h u t ht
    rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Set.subset_empty_iff.1 (ht ▸ h))

theorem M_monotone : Monotone M1 ∧ Monotone M2 := by
  constructor <;>
  · intro D D' h u t ht
    exact ⟨ht.1, ht.2.mono h⟩

/-- **Equivalence at `∅` does not survive a withdrawal (antitone sides).** `W1 ∅ = W2 ∅` (so they
are equivalent at `∅` for every partner class), yet after withdrawing `()` the singleton partner
`{false}` separates them. -/
theorem withdrawal_breaks_antitone :
    W1 ∅ = W2 ∅ ∧
    IEquiv {∅} Set.univ ({Rsing} : Set (Set Unit → Bool → Unit → Prop)) W1 W2 ∧
    ¬ IEquiv {{()}} {∅} ({Rsing} : Set (Set Unit → Bool → Unit → Prop)) W1 W2 := by
  have h0 : W1 ∅ = W2 ∅ := by
    funext u t
    simp [W1, W2]
  refine ⟨h0, ?_, ?_⟩
  · rintro D hD D' - R -
    rw [Set.mem_singleton_iff.1 hD, h0]
  · intro h
    have := congrFun (congrFun (h {()} rfl ∅ rfl Rsing rfl) ()) ()
    have h2 : Relation.Comp (W2 {()}) (Rsing ∅) () () := ⟨false, Or.inl rfl, rfl⟩
    rw [← this] at h2
    obtain ⟨t, ht, hR⟩ := h2
    simp only [Rsing] at hR
    subst hR
    simp [W1] at ht

/-- The same failure for monotone sides. -/
theorem withdrawal_breaks_monotone :
    M1 ∅ = M2 ∅ ∧
    IEquiv {∅} Set.univ ({Rsing} : Set (Set Unit → Bool → Unit → Prop)) M1 M2 ∧
    ¬ IEquiv {{()}} {∅} ({Rsing} : Set (Set Unit → Bool → Unit → Prop)) M1 M2 := by
  have h0 : M1 ∅ = M2 ∅ := by
    funext u t
    simp [M1, M2]
  refine ⟨h0, ?_, ?_⟩
  · rintro D hD D' - R -
    rw [Set.mem_singleton_iff.1 hD, h0]
  · intro h
    have := congrFun (congrFun (h {()} rfl ∅ rfl Rsing rfl) ()) ()
    have h2 : Relation.Comp (M2 {()}) (Rsing ∅) () () := ⟨false, ⟨rfl, ⟨(), rfl⟩⟩, rfl⟩
    rw [← this] at h2
    obtain ⟨t, ht, hR⟩ := h2
    simp only [Rsing] at hR
    subst hR
    simp [M1] at ht

end Indexed

/-! ## 4. Embedding stability -/

section Embedding

variable {U T T' V : Type*}

/-- The effective partner class on `T` after embedding through `N`. -/
def Embed (N : T → T' → Prop) (P' : Set (T' → V → Prop)) : Set (T → V → Prop) :=
  {R | ∃ R' ∈ P', R = Relation.Comp N R'}

/-- Preimage of a test set on `T'` under `N`. -/
def Pre (N : T → T' → Prop) (S' : Set T') : Set T := {t | ∃ t' ∈ S', N t t'}

theorem pequiv_embed_iff (N : T → T' → Prop) (P' : Set (T' → V → Prop)) (L L' : U → T → Prop) :
    PEquiv P' (Relation.Comp L N) (Relation.Comp L' N) ↔ PEquiv (Embed N P') L L' := by
  constructor
  · rintro h _ ⟨R', hR', rfl⟩
    rw [← Relation.comp_assoc, ← Relation.comp_assoc, h R' hR']
  · intro h R' hR'
    rw [Relation.comp_assoc, Relation.comp_assoc, h _ ⟨R', hR', rfl⟩]

/-- **The effective tests are the preimages of the downstream tests.** -/
theorem tests_embed (N : T → T' → Prop) (P' : Set (T' → V → Prop)) :
    Tests (Embed N P') = Pre N '' Tests P' := by
  ext S
  constructor
  · rintro ⟨_, ⟨R', hR', rfl⟩, v, rfl⟩
    refine ⟨{t' | R' t' v}, ⟨R', hR', v, rfl⟩, ?_⟩
    ext t
    exact ⟨fun ⟨t', h1, h2⟩ => ⟨t', h2, h1⟩, fun ⟨t', h2, h1⟩ => ⟨t', h1, h2⟩⟩
  · rintro ⟨_, ⟨R', hR', v, rfl⟩, rfl⟩
    refine ⟨Relation.Comp N R', ⟨R', hR', rfl⟩, v, ?_⟩
    ext t
    exact ⟨fun ⟨t', h1, h2⟩ => ⟨t', h2, h1⟩, fun ⟨t', h2, h1⟩ => ⟨t', h1, h2⟩⟩

/-- **Sufficiency survives embedding** when every effective test is a union of `P`-tests. -/
theorem sufficient_after_embedding (P : Set (T → V → Prop)) (N : T → T' → Prop)
    (P' : Set (T' → V → Prop)) (h : ∀ S' ∈ Tests P', Pre N S' ∈ UnionClosure (Tests P))
    {L L' : U → T → Prop} (hp : ProfileEq (Tests P) L L') :
    PEquiv P' (Relation.Comp L N) (Relation.Comp L' N) := by
  rw [pequiv_embed_iff, pequiv_iff_profileEq, tests_embed]
  refine profileEq_of_subset_unionClosure ?_ hp
  rintro _ ⟨S', hS', rfl⟩
  exact h S' hS'

/-- **Sufficiency survives embedding iff every effective test lies in the union-closure of
`Tests P`** (for all left sides on a nonempty reading type). -/
theorem sufficient_after_embedding_iff [Nonempty U] (P : Set (T → V → Prop))
    (N : T → T' → Prop) (P' : Set (T' → V → Prop)) :
    (∀ L L' : U → T → Prop, ProfileEq (Tests P) L L' →
        PEquiv P' (Relation.Comp L N) (Relation.Comp L' N)) ↔
      ∀ S' ∈ Tests P', Pre N S' ∈ UnionClosure (Tests P) := by
  have key : (∀ L L' : U → T → Prop, ProfileEq (Tests P) L L' →
      PEquiv P' (Relation.Comp L N) (Relation.Comp L' N)) ↔
      (∀ L L' : U → T → Prop, ProfileEq (Tests P) L L' →
        ProfileEq (Tests (Embed N P')) L L') := by
    refine forall₂_congr fun L L' => imp_congr_right fun _ => ?_
    rw [pequiv_embed_iff, pequiv_iff_profileEq]
  rw [key, profileEq_imp_iff_subset_unionClosure, tests_embed]
  constructor
  · intro h S' hS'
    exact h ⟨S', hS', rfl⟩
  · rintro h _ ⟨S', hS', rfl⟩
    exact h S' hS'

/-- The middle relation isolating `t = false` on `Bool`. -/
def Nisol : Bool → Bool → Prop := fun t _ => t = false

/-- **Counterexample.** `L1 ~ L2` for `Pconst`, but after embedding through `Nisol` and meeting
`Pconst` downstream they are separated; correspondingly the effective test `Pre Nisol univ =
{false}` is not a union of `Pconst`-tests. -/
theorem embedding_breaks :
    PEquiv Pconst L1 L2 ∧ ¬ PEquiv Pconst (Relation.Comp L1 Nisol) (Relation.Comp L2 Nisol) ∧
      Pre Nisol Set.univ = {false} ∧ ({false} : Set Bool) ∉ UnionClosure (Tests Pconst) := by
  have hsep : ¬ PEquiv Pconst (Relation.Comp L1 Nisol) (Relation.Comp L2 Nisol) := by
    intro h
    have := congrFun (congrFun (h (fun _ v => v = true) ⟨true, fun _ _ => Iff.rfl⟩) false) true
    have h1 : Relation.Comp (Relation.Comp L1 Nisol) (fun _ v => v = true) false true :=
      ⟨true, ⟨false, rfl, rfl⟩, rfl⟩
    rw [this] at h1
    obtain ⟨_, ⟨t, ht, hN⟩, -⟩ := h1
    simp only [Nisol] at hN
    subst hN
    simp [L2] at ht
  refine ⟨L1_pequiv_L2_const, hsep, ?_, ?_⟩
  · ext t
    simp [Pre, Nisol]
  · intro hmem
    apply hsep
    refine sufficient_after_embedding Pconst Nisol Pconst ?_
      ((pequiv_iff_profileEq _ _ _).1 L1_pequiv_L2_const)
    rintro _ ⟨R, ⟨c, hc⟩, v, rfl⟩
    by_cases hv : v = c
    · have : Pre Nisol {t' | R t' v} = {false} := by
        ext t; simp [Pre, Nisol, hc, hv]
      rw [this]; exact hmem
    · have : Pre Nisol {t' | R t' v} = ⋃₀ ∅ := by
        ext t; simp [Pre, Nisol, hc, hv]
      rw [this]; exact ⟨∅, Set.empty_subset _, rfl⟩

/-- Boundary: with `N` the identity relation, effective tests are the downstream tests. -/
theorem pre_eq (S' : Set T) : Pre (fun t t' : T => t = t') S' = S' := by
  ext t
  exact ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨t, h, rfl⟩⟩

end Embedding

end Research.A008.Partner
