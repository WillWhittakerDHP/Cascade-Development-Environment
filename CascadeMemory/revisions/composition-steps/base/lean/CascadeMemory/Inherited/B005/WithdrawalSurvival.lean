import Cascade.Support
import Mathlib.Order.Antichain

/-!
# B005 — withdrawal survival, the hull, transversals, and the withdrawal-future

All statements are in the release's own terms (`Cascade.Support`): `Excludes base prem q X S`,
`IsSupport base prem q X C S` (minimal excluding subsets of `C`), `Essential`, `Relevant`.
"The catalogue establishes the exclusion" is `Excludes base prem q X C`; withdrawing `Y` is `C \ Y`.

* W1 `survival`: a subcatalogue of a finite catalogue excludes iff it contains a support.
* W3 `withdraw_survives_iff`, `withdraw_kills_iff`: withdrawing `Y` kills iff `Y` meets every support.
* W2 `single_withdraw_iff` (corollary of W3): withdrawing `p` keeps iff `p ∉ ⋂₀ supports`;
  `single_withdraw_iff_not_essential`, `essential_iff_mem_sInter`; irrelevant withdrawals change no
  support (`withdraw_irrelevant_supports`, `_relevant`, `_excludes`, `_essential`).
* W4 `Realize`: every antichain is exactly the support family of an exclusion in the release semantics;
  `hull_forgets`: two such with the same essential and relevant premises and the same single-withdrawal
  behaviour, separated by withdrawing `{0,1}`.
* W5 `futureEquiv_iff_supports`: withdrawal-future equivalence of finite catalogues is equality of
  their support families; `supports_coarsest`; the finiteness boundary `future_needs_finite`.
-/

namespace B005.WithdrawalSurvival
open Cascade.Support

section General
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- A support within a subcatalogue is a support within the catalogue that lies inside it. -/
theorem isSupport_sub_iff {C C' S : Set P} (h : C' ⊆ C) :
    IsSupport base prem q X C' S ↔ IsSupport base prem q X C S ∧ S ⊆ C' :=
  ⟨fun hS => ⟨⟨hS.1.trans h, hS.2.1, hS.2.2⟩, hS.1⟩, fun ⟨hS, hSC'⟩ => ⟨hSC', hS.2.1, hS.2.2⟩⟩

/-- **Supports after a withdrawal** (no finiteness): the supports of `C \ Y` are exactly the supports
of `C` disjoint from `Y`. -/
theorem isSupport_withdraw_iff {C Y S : Set P} :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S ∧ Disjoint S Y := by
  rw [isSupport_sub_iff Set.sdiff_subset, Set.subset_sdiff]
  exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1.1, h2⟩⟩

/-- **W1 (survival).**  For a finite catalogue `C`, any subcatalogue `C' ⊆ C` excludes `X` iff it
contains some support of the exclusion within `C`.  (Set-form of the release's
`recorded_iff_support`.) -/
theorem survival [DecidableEq P] (C : Finset P) {C' : Set P} (h : C' ⊆ ↑C) :
    Excludes base prem q X C' ↔ ∃ S, IsSupport base prem q X ↑C S ∧ S ⊆ C' := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset P, (↑F : Set P) = C' :=
    ⟨(C.finite_toSet.subset h).toFinset, (C.finite_toSet.subset h).coe_toFinset⟩
  exact recorded_iff_support C F (Finset.coe_subset.1 h)

/-- A finite catalogue excludes iff it has a support. -/
theorem excludes_iff_exists_support [DecidableEq P] (C : Finset P) :
    Excludes base prem q X ↑C ↔ ∃ S, IsSupport base prem q X ↑C S := by
  rw [survival C subset_rfl]
  exact ⟨fun ⟨S, hS, _⟩ => ⟨S, hS⟩, fun ⟨S, hS⟩ => ⟨S, hS, hS.1⟩⟩

/-- **W3 (survival under withdrawal of a set).**  Withdrawing `Y` from a finite catalogue keeps the
exclusion iff some support avoids `Y`. -/
theorem withdraw_survives_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ ∃ S, IsSupport base prem q X ↑C S ∧ Disjoint S Y := by
  rw [survival C Set.sdiff_subset]
  constructor
  · rintro ⟨S, hS, hSY⟩
    exact ⟨S, hS, Set.disjoint_left.2 fun p hp hpY => (hSY hp).2 hpY⟩
  · rintro ⟨S, hS, hd⟩
    exact ⟨S, hS, fun p hp => ⟨hS.1 hp, Set.disjoint_left.1 hd hp⟩⟩

/-- **W3 (transversals).**  Withdrawing `Y` from a finite catalogue loses the exclusion iff `Y` meets
every support (`Y` is a transversal of the support family).  No hypothesis that `C` excludes is
needed: if it does not, there are no supports and both sides hold. -/
theorem withdraw_kills_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    ¬ Excludes base prem q X (↑C \ Y) ↔
      ∀ S, IsSupport base prem q X ↑C S → (S ∩ Y).Nonempty := by
  rw [withdraw_survives_iff]
  constructor
  · intro h S hS
    by_contra hn
    exact h ⟨S, hS, Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hn)⟩
  · rintro h ⟨S, hS, hd⟩
    obtain ⟨x, hx⟩ := h S hS
    exact Set.disjoint_left.1 hd hx.1 hx.2

/-- **W2 (single withdrawal = the hull's intersection)**, as the singleton case of W3.  Withdrawing one
premise `p` from a finite catalogue keeps the exclusion iff `p` is not in the intersection of all
supports.  (If `C` does not exclude, the intersection is over no sets, i.e. everything, and both sides
are false.) -/
theorem single_withdraw_iff [DecidableEq P] (C : Finset P) (p : P) :
    Excludes base prem q X (↑C \ {p}) ↔ p ∉ ⋂₀ {S | IsSupport base prem q X ↑C S} := by
  rw [withdraw_survives_iff]
  constructor
  · rintro ⟨S, hS, hd⟩ hall
    exact (Set.disjoint_singleton_right.1 hd) (hall S hS)
  · intro h
    rw [Set.mem_sInter] at h
    by_contra hn
    exact h fun S hS => by_contra fun hp => hn ⟨S, hS, Set.disjoint_singleton_right.2 hp⟩

/-- **W2 (with the release's `Essential`)**, no finiteness: when `C` excludes, withdrawing `p` keeps the
exclusion iff `p` is not essential. -/
theorem single_withdraw_iff_not_essential {C : Set P} (hx : Excludes base prem q X C) (p : P) :
    Excludes base prem q X (C \ {p}) ↔ ¬ Essential base prem q X C p := by
  constructor
  · rintro h ⟨-, -, h'⟩; exact h' h
  · intro h
    by_contra h'
    by_cases hp : p ∈ C
    · exact h ⟨hp, hx, h'⟩
    · exact h' (by rwa [Set.sdiff_singleton_eq_self hp])

/-- **Essential = in the intersection of all supports**, finite catalogue that excludes (the
intersection form of the release's `essential_iff_forall_support`). -/
theorem essential_iff_mem_sInter [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C)
    (p : P) : Essential base prem q X ↑C p ↔ p ∈ ⋂₀ {S | IsSupport base prem q X ↑C S} := by
  rw [← not_iff_not, ← single_withdraw_iff_not_essential hx, single_withdraw_iff]

/-- **W2 (irrelevant withdrawal).**  Withdrawing any set `Y` of irrelevant premises changes no support
(no finiteness needed). -/
theorem withdraw_irrelevant_supports {C Y : Set P}
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) (S : Set P) :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S := by
  rw [isSupport_withdraw_iff]
  refine ⟨fun h => h.1, fun hS => ⟨hS, Set.disjoint_left.2 fun p hp hpY => hY p hpY ⟨S, hS, hp⟩⟩⟩

/-- … hence changes no relevant premise. -/
theorem withdraw_irrelevant_relevant {C Y : Set P}
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) (r : P) :
    Relevant base prem q X (C \ Y) r ↔ Relevant base prem q X C r := by
  simp only [Relevant, withdraw_irrelevant_supports hY]

/-- … and, in a finite catalogue, keeps the verdict. -/
theorem withdraw_irrelevant_excludes [DecidableEq P] (C : Finset P) {Y : Set P}
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X ↑C p) :
    Excludes base prem q X (↑C \ Y) ↔ Excludes base prem q X ↑C := by
  refine ⟨fun h => h.mono Set.sdiff_subset, fun h => ?_⟩
  obtain ⟨S, hS⟩ := (excludes_iff_exists_support C).1 h
  exact (withdraw_survives_iff C Y).2
    ⟨S, hS, Set.disjoint_left.2 fun p hp hpY => hY p hpY ⟨S, hS, hp⟩⟩

/-- … and keeps every premise's essentiality (finite catalogue, finite withdrawal). -/
theorem withdraw_irrelevant_essential [DecidableEq P] (C Y : Finset P)
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X ↑C p) (r : P) :
    Essential base prem q X ↑(C \ Y) r ↔ Essential base prem q X ↑C r := by
  have hYs : ∀ p ∈ (↑Y : Set P), ¬ Relevant base prem q X ↑C p := hY
  have hcoe : (↑(C \ Y) : Set P) = ↑C \ ↑Y := Finset.coe_sdiff C Y
  have hsInter : ⋂₀ {S | IsSupport base prem q X ↑(C \ Y) S} =
      ⋂₀ {S | IsSupport base prem q X ↑C S} := by
    rw [hcoe]; simp only [withdraw_irrelevant_supports hYs]
  have hexcl : Excludes base prem q X ↑(C \ Y) ↔ Excludes base prem q X ↑C := by
    rw [hcoe]; exact withdraw_irrelevant_excludes C hYs
  unfold Essential
  rw [single_withdraw_iff, single_withdraw_iff, hsInter, not_not, hexcl]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(Finset.mem_sdiff.1 h1).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finset.mem_sdiff.2 ⟨h1, fun hrY => ?_⟩, h2, h3⟩
    obtain ⟨S, hS⟩ := (excludes_iff_exists_support C).1 h2
    exact hY r hrY ⟨S, hS, Set.mem_sInter.1 h3 S hS⟩

/-! ## W5 — the withdrawal-future -/

variable (base prem q X) in
/-- **Withdrawal-future equivalence** of two catalogues: every withdrawal leaves them agreeing on
whether the exclusion holds. -/
def FutureEquiv (C₁ C₂ : Set P) : Prop :=
  ∀ Y : Set P, Excludes base prem q X (C₁ \ Y) ↔ Excludes base prem q X (C₂ \ Y)

/-- One half of W5, **with no finiteness**: future-equivalent catalogues have the same supports. -/
theorem FutureEquiv.supports {C₁ C₂ : Set P} (h : FutureEquiv base prem q X C₁ C₂) (S : Set P) :
    IsSupport base prem q X C₁ S → IsSupport base prem q X C₂ S := by
  intro hS
  set Y : Set P := (C₁ ∪ C₂) \ S
  have h1 : Excludes base prem q X (C₁ \ Y) :=
    hS.2.1.mono fun x hx => ⟨hS.1 hx, fun hy => hy.2 hx⟩
  have h2 := (h Y).1 h1
  have hT : C₂ \ Y ⊆ S := fun x hx => by
    by_contra hxS; exact hx.2 ⟨Or.inr hx.1, hxS⟩
  have hnot : ¬ (C₂ \ Y ⊂ S) := fun hlt => hS.2.2 _ hlt h2
  have heq : C₂ \ Y = S := by
    by_contra hne; exact hnot (Set.ssubset_iff_subset_ne.2 ⟨hT, hne⟩)
  refine ⟨fun x hx => ?_, hS.2.1, hS.2.2⟩
  rw [← heq] at hx; exact hx.1

/-- **W5.**  Two finite catalogues are withdrawal-future equivalent iff they have the same supports. -/
theorem futureEquiv_iff_supports [DecidableEq P] (C₁ C₂ : Finset P) :
    FutureEquiv base prem q X ↑C₁ ↑C₂ ↔
      ∀ S, IsSupport base prem q X ↑C₁ S ↔ IsSupport base prem q X ↑C₂ S := by
  constructor
  · intro h S
    exact ⟨h.supports S, FutureEquiv.supports (fun Y => (h Y).symm) S⟩
  · intro h Y
    rw [withdraw_survives_iff C₁ Y, withdraw_survives_iff C₂ Y]
    exact exists_congr fun S => by rw [h S]

/-- **W5, relative to a catalogue `C`**: for subcatalogues `C₁, C₂ ⊆ C`, future equivalence is equality
of the families of supports *of `C`* contained in each. -/
theorem futureEquiv_iff_restricted_supports [DecidableEq P] (C C₁ C₂ : Finset P)
    (h₁ : C₁ ⊆ C) (h₂ : C₂ ⊆ C) :
    FutureEquiv base prem q X ↑C₁ ↑C₂ ↔
      {S | IsSupport base prem q X ↑C S ∧ S ⊆ ↑C₁} = {S | IsSupport base prem q X ↑C S ∧ S ⊆ ↑C₂} := by
  rw [futureEquiv_iff_supports, Set.ext_iff]
  simp only [Set.mem_ofPred_eq, ← isSupport_sub_iff (Finset.coe_subset.2 h₁),
    ← isSupport_sub_iff (Finset.coe_subset.2 h₂)]

/-- **W5 (coarsest).**  Any description `D` of the subcatalogues of a finite `C` that is
withdrawal-stable (equal descriptions stay equal after any withdrawal) and answers the verdict (equal
descriptions agree on exclusion) is at least as fine as the support family: equal descriptions have
equal supports.  The support family itself has both properties (`isSupport_withdraw_iff`,
`excludes_iff_exists_support`). -/
theorem supports_coarsest [DecidableEq P] {β : Type} (C : Finset P) (D : Set P → β)
    (hstable : ∀ C₁ C₂ : Set P, C₁ ⊆ ↑C → C₂ ⊆ ↑C → D C₁ = D C₂ → ∀ Y, D (C₁ \ Y) = D (C₂ \ Y))
    (hans : ∀ C₁ C₂ : Set P, C₁ ⊆ ↑C → C₂ ⊆ ↑C → D C₁ = D C₂ →
      (Excludes base prem q X C₁ ↔ Excludes base prem q X C₂))
    {C₁ C₂ : Set P} (h₁ : C₁ ⊆ ↑C) (h₂ : C₂ ⊆ ↑C) (hD : D C₁ = D C₂) (S : Set P) :
    IsSupport base prem q X C₁ S ↔ IsSupport base prem q X C₂ S := by
  have hF : FutureEquiv base prem q X C₁ C₂ := fun Y =>
    hans _ _ (Set.sdiff_subset.trans h₁) (Set.sdiff_subset.trans h₂) (hstable _ _ h₁ h₂ hD Y)
  exact ⟨hF.supports S, FutureEquiv.supports (fun Y => (hF Y).symm) S⟩

end General

/-- **W5 needs finiteness** (converse direction): over the release's infinite countermodel, the whole
catalogue `ℕ` and the empty catalogue have the same (empty) support family, but are not
future-equivalent — `ℕ` excludes and `∅` does not. -/
theorem future_needs_finite :
    (∀ S, IsSupport Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) S ↔
        IsSupport Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) S) ∧
      ¬ FutureEquiv Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) ∅ := by
  have hnot : ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) := fun h => by
    obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff ∅).1 h 0; exact hn
  refine ⟨fun S => ⟨fun h => absurd h (Infinite.no_support S), fun h => ?_⟩, fun h => ?_⟩
  · exfalso
    have : S = ∅ := Set.subset_empty_iff.1 h.1
    subst this; exact hnot h.2.1
  · have := (h ∅).1 (by rw [Set.sdiff_empty]; exact Infinite.catalogue_excludes)
    rw [Set.sdiff_empty] at this; exact hnot this

/-! ## W4 — realizing antichains, and the hull forgets -/

namespace Realize
variable {P : Type}

/-- Situations are sets of premises held; premise `p` holds at `m` iff `p ∈ m`. -/
def prem : P → Set P → Prop := fun p m => p ∈ m
/-- The question: is the situation in `U`? (answers in `Prop`) -/
def q (U : Set (Set P)) : Set P → Prop := fun m => m ∈ U
/-- The excluded answer: `False`. -/
def X : Set Prop := {False}
/-- The upward closure of a family. -/
def up (𝒜 : Set (Set P)) : Set (Set P) := {T | ∃ A ∈ 𝒜, A ⊆ T}

/-- In the universal model, a premise set excludes iff it lies in the upward closure. -/
theorem excludes_iff (𝒜 : Set (Set P)) (S : Set P) :
    Excludes Set.univ prem (q (up 𝒜)) X S ↔ S ∈ up 𝒜 := by
  constructor
  · intro h
    by_contra hS
    exact h S ⟨trivial, fun p hp => hp⟩ (Set.mem_singleton_iff.2 (eq_false hS))
  · rintro ⟨A, hA, hAS⟩ m hm hX
    have hm' : m ∈ up 𝒜 := ⟨A, hA, hAS.trans fun p hp => hm.2 p hp⟩
    have hX' : (m ∈ up 𝒜) = False := Set.mem_singleton_iff.1 hX
    exact cast hX' hm'

/-- **Every antichain is exactly the support family** of an exclusion in the release's semantics
(catalogue: all premises). -/
theorem isSupport_iff {𝒜 : Set (Set P)} (h𝒜 : IsAntichain (· ⊆ ·) 𝒜) (S : Set P) :
    IsSupport Set.univ prem (q (up 𝒜)) X Set.univ S ↔ S ∈ 𝒜 := by
  constructor
  · rintro ⟨-, hx, hmin⟩
    obtain ⟨A, hA, hAS⟩ := (excludes_iff 𝒜 S).1 hx
    by_cases e : A = S
    · exact e ▸ hA
    · exact absurd ((excludes_iff 𝒜 A).2 ⟨A, hA, subset_rfl⟩)
        (hmin A (Set.ssubset_iff_subset_ne.2 ⟨hAS, e⟩))
  · intro hS
    refine ⟨Set.subset_univ _, (excludes_iff 𝒜 S).2 ⟨S, hS, subset_rfl⟩, fun T hT hxT => ?_⟩
    obtain ⟨A, hA, hAT⟩ := (excludes_iff 𝒜 T).1 hxT
    have hne : A ≠ S := by
      rintro rfl; exact hT.2 hAT
    exact h𝒜 hA hS hne (hAT.trans hT.1)

/-- `{{0,1},{2,3}}` -/
def 𝒜₁ : Set (Set (Fin 4)) := {{0, 1}, {2, 3}}
/-- `{{0,2},{1,3}}` -/
def 𝒜₂ : Set (Set (Fin 4)) := {{0, 2}, {1, 3}}

theorem antichain₁ : IsAntichain (· ⊆ ·) 𝒜₁ := by
  intro a ha b hb hne hsub
  simp only [𝒜₁, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hne rfl
  · have := hsub (show (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) by simp); simp at this
  · have := hsub (show (2 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) by simp); simp at this
  · exact hne rfl

theorem antichain₂ : IsAntichain (· ⊆ ·) 𝒜₂ := by
  intro a ha b hb hne hsub
  simp only [𝒜₂, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hne rfl
  · have := hsub (show (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) by simp); simp at this
  · have := hsub (show (1 : Fin 4) ∈ ({1, 3} : Set (Fin 4)) by simp); simp at this
  · exact hne rfl

/-- Shorthands for the two exclusions. -/
abbrev Ex₁ (S : Set (Fin 4)) : Prop := Excludes Set.univ prem (q (up 𝒜₁)) X S
abbrev Ex₂ (S : Set (Fin 4)) : Prop := Excludes Set.univ prem (q (up 𝒜₂)) X S

theorem supports₁ (S : Set (Fin 4)) :
    IsSupport Set.univ prem (q (up 𝒜₁)) X Set.univ S ↔ S = {0, 1} ∨ S = {2, 3} := by
  rw [isSupport_iff antichain₁]; simp [𝒜₁]

theorem supports₂ (S : Set (Fin 4)) :
    IsSupport Set.univ prem (q (up 𝒜₂)) X Set.univ S ↔ S = {0, 2} ∨ S = {1, 3} := by
  rw [isSupport_iff antichain₂]; simp [𝒜₂]

theorem single₁ (p : Fin 4) : Ex₁ (Set.univ \ {p}) := by
  refine (excludes_iff _ _).2 ?_
  fin_cases p
  · exact ⟨{2, 3}, by simp [𝒜₁], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{2, 3}, by simp [𝒜₁], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{0, 1}, by simp [𝒜₁], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{0, 1}, by simp [𝒜₁], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩

theorem single₂ (p : Fin 4) : Ex₂ (Set.univ \ {p}) := by
  refine (excludes_iff _ _).2 ?_
  fin_cases p
  · exact ⟨{1, 3}, by simp [𝒜₂], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{0, 2}, by simp [𝒜₂], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{1, 3}, by simp [𝒜₂], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩
  · exact ⟨{0, 2}, by simp [𝒜₂], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩

theorem relevant₁ (p : Fin 4) : Relevant Set.univ prem (q (up 𝒜₁)) X Set.univ p := by
  fin_cases p
  · exact ⟨{0, 1}, (supports₁ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{0, 1}, (supports₁ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{2, 3}, (supports₁ _).2 (Or.inr rfl), by simp⟩
  · exact ⟨{2, 3}, (supports₁ _).2 (Or.inr rfl), by simp⟩

theorem relevant₂ (p : Fin 4) : Relevant Set.univ prem (q (up 𝒜₂)) X Set.univ p := by
  fin_cases p
  · exact ⟨{0, 2}, (supports₂ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{1, 3}, (supports₂ _).2 (Or.inr rfl), by simp⟩
  · exact ⟨{0, 2}, (supports₂ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{1, 3}, (supports₂ _).2 (Or.inr rfl), by simp⟩

theorem withdraw01_keeps₁ : Ex₁ (Set.univ \ {0, 1}) := by
  refine (excludes_iff _ _).2 ?_
  exact ⟨{2, 3}, by simp [𝒜₁], by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> decide⟩

theorem withdraw01_kills₂ : ¬ Ex₂ (Set.univ \ {0, 1}) := by
  intro h
  obtain ⟨A, hA, hAs⟩ := (excludes_iff _ _).1 h
  simp only [𝒜₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · have := hAs (show (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) by simp); simp at this
  · have := hAs (show (1 : Fin 4) ∈ ({1, 3} : Set (Fin 4)) by simp); simp at this

/-- **W4 (the hull forgets).**  Two exclusions over the same four premises, with support families
`{{0,1},{2,3}}` and `{{0,2},{1,3}}`: both catalogues exclude; no premise is essential in either; every
premise is relevant in both; every single withdrawal keeps both; withdrawing `{0,1}` keeps the first
and loses the second. -/
theorem hull_forgets :
    Ex₁ Set.univ ∧ Ex₂ Set.univ ∧
    (∀ p, ¬ Essential Set.univ prem (q (up 𝒜₁)) X Set.univ p ∧
          ¬ Essential Set.univ prem (q (up 𝒜₂)) X Set.univ p) ∧
    (∀ p, Relevant Set.univ prem (q (up 𝒜₁)) X Set.univ p ∧
          Relevant Set.univ prem (q (up 𝒜₂)) X Set.univ p) ∧
    (∀ p : Fin 4, Ex₁ (Set.univ \ {p}) ∧ Ex₂ (Set.univ \ {p})) ∧
    Ex₁ (Set.univ \ {0, 1}) ∧ ¬ Ex₂ (Set.univ \ {0, 1}) := by
  refine ⟨(single₁ 0).mono Set.sdiff_subset, (single₂ 0).mono Set.sdiff_subset,
    fun p => ⟨fun h => h.2.2 (single₁ p), fun h => h.2.2 (single₂ p)⟩,
    fun p => ⟨relevant₁ p, relevant₂ p⟩, fun p => ⟨single₁ p, single₂ p⟩,
    withdraw01_keeps₁, withdraw01_kills₂⟩

/-- The essential premises (none) and the relevant premises (all) coincide in the two exclusions. -/
theorem essential_relevant_coincide (p : Fin 4) :
    (Essential Set.univ prem (q (up 𝒜₁)) X Set.univ p ↔
        Essential Set.univ prem (q (up 𝒜₂)) X Set.univ p) ∧
    (Relevant Set.univ prem (q (up 𝒜₁)) X Set.univ p ↔
        Relevant Set.univ prem (q (up 𝒜₂)) X Set.univ p) :=
  ⟨iff_of_false (hull_forgets.2.2.1 p).1 (hull_forgets.2.2.1 p).2,
    iff_of_true (relevant₁ p) (relevant₂ p)⟩

end Realize

end B005.WithdrawalSurvival
