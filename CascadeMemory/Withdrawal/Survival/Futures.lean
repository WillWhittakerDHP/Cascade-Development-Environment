import Cascade.Support
import Mathlib.Order.Antichain
import CascadeMemory.Withdrawal.Exclusion
import CascadeMemory.Withdrawal.Generated

/-!
# Supports of a catalogue and its future under withdrawals

The catalogue `C` establishes the exclusion of `X` when `Excludes base prem q X C`; withdrawing `Y` leaves `C \ Y`.  On
a complete catalogue, finite ones among them, the exclusion survives iff some support avoids `Y`
(`Cascade.Withdrawal.exclusion_survives_iff`).

* **One premise.**  When `C` excludes, withdrawing `p` keeps the exclusion iff `p` is not essential
  (`single_withdraw_iff_not_essential`).  On a complete catalogue this says that `p` is not in the intersection of all
  supports (`Cascade.Withdrawal.single_dies_iff`; if `C` does not exclude there is no support, the intersection is
  everything, and both sides are false).
* **Irrelevant premises.**  Withdrawing premises that lie in no support changes no support and no relevant premise,
  whatever the catalogue (`withdraw_irrelevant_supports`, `withdraw_irrelevant_relevant`).  That the exclusion and the
  essential premises stay needs completeness (`IrrelevantPremises`).
* **The future.**  That every withdrawal leaves `C₁` and `C₂` agreeing on whether the exclusion holds is
  `Cascade.Withdrawal.SameFuture` at the family `Excluding base prem q X` (`sameFuture_iff_sdiff`).  For complete
  catalogues it is equality of the support families (`sameFuture_iff_supports`; completeness cannot be dropped,
  `future_needs_minComplete`).  Every description of the subcatalogues that is stable under withdrawal and answers the
  exclusion is at least as fine as the support family: equal descriptions have equal supports (`supports_coarsest`).
* **Which support families occur.**  Every antichain is the support family of an exclusion, that of the family
  `Cascade.Withdrawal.Generated 𝒜` it generates (`Realize.isSupport_iff`).  Two exclusions can have
  the same essential premises, the same relevant premises and the same behaviour under every single withdrawal, and
  differ after withdrawing two premises (`Realize.hull_forgets`).
-/

namespace Cascade.Withdrawal.Survival
open Cascade.Support
open Withdrawal (Excluding Generated MinComplete SameFuture isSupport_sdiff_iff isUpperSet_excluding
  minComplete_of_finite sameFuture_iff_grounds_eq sameFuture_iff_sdiff)

section General
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

theorem isSupport_sub_iff {C C' S : Set P} (h : C' ⊆ C) :
    IsSupport base prem q X C' S ↔ IsSupport base prem q X C S ∧ S ⊆ C' :=
  ⟨fun hS => ⟨⟨hS.1.trans h, hS.2.1, hS.2.2⟩, hS.1⟩, fun ⟨hS, hSC'⟩ => ⟨hSC', hS.2.1, hS.2.2⟩⟩

theorem single_withdraw_iff_not_essential {C : Set P} (hx : Excludes base prem q X C) (p : P) :
    Excludes base prem q X (C \ {p}) ↔ ¬ Essential base prem q X C p := by
  constructor
  · rintro h ⟨-, -, h'⟩; exact h' h
  · intro h
    by_contra h'
    by_cases hp : p ∈ C
    · exact h ⟨hp, hx, h'⟩
    · exact h' (by rwa [Set.sdiff_singleton_eq_self hp])

theorem withdraw_irrelevant_supports {C Y : Set P}
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) (S : Set P) :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S := by
  rw [isSupport_sdiff_iff]
  refine ⟨fun h => h.1, fun hS => ⟨hS, Set.disjoint_left.2 fun p hp hpY => hY p hpY ⟨S, hS, hp⟩⟩⟩

theorem withdraw_irrelevant_relevant {C Y : Set P}
    (hY : ∀ p ∈ Y, ¬ Relevant base prem q X C p) (r : P) :
    Relevant base prem q X (C \ Y) r ↔ Relevant base prem q X C r := by
  simp only [Relevant, withdraw_irrelevant_supports hY]

/-! ## The future -/

theorem sameFuture_iff_supports {C₁ C₂ : Set P} (h₁ : MinComplete (Excluding base prem q X) C₁)
    (h₂ : MinComplete (Excluding base prem q X) C₂) :
    SameFuture (Excluding base prem q X) C₁ C₂ ↔
      ∀ S, IsSupport base prem q X C₁ S ↔ IsSupport base prem q X C₂ S :=
  (sameFuture_iff_grounds_eq isUpperSet_excluding h₁ h₂).trans Set.ext_iff

/-- `sameFuture_iff_supports` for finite catalogues, with the withdrawals written out. -/
example (C₁ C₂ : Finset P) :
    (∀ Y : Set P, Excludes base prem q X (↑C₁ \ Y) ↔ Excludes base prem q X (↑C₂ \ Y)) ↔
      ∀ S, IsSupport base prem q X ↑C₁ S ↔ IsSupport base prem q X ↑C₂ S :=
  sameFuture_iff_sdiff.symm.trans (sameFuture_iff_supports (minComplete_of_finite _ C₁.finite_toSet)
    (minComplete_of_finite _ C₂.finite_toSet))

theorem sameFuture_iff_restricted_supports {C C₁ C₂ : Set P} (hc : MinComplete (Excluding base prem q X) C)
    (h₁ : C₁ ⊆ C) (h₂ : C₂ ⊆ C) :
    SameFuture (Excluding base prem q X) C₁ C₂ ↔
      {S | IsSupport base prem q X C S ∧ S ⊆ C₁} = {S | IsSupport base prem q X C S ∧ S ⊆ C₂} := by
  rw [sameFuture_iff_supports (hc.mono h₁) (hc.mono h₂), Set.ext_iff]
  simp only [Set.mem_ofPred_eq, ← isSupport_sub_iff h₁, ← isSupport_sub_iff h₂]

theorem supports_coarsest {β : Type} (C : Set P) (D : Set P → β)
    (hstable : ∀ C₁ C₂ : Set P, C₁ ⊆ C → C₂ ⊆ C → D C₁ = D C₂ → ∀ Y, D (C₁ \ Y) = D (C₂ \ Y))
    (hans : ∀ C₁ C₂ : Set P, C₁ ⊆ C → C₂ ⊆ C → D C₁ = D C₂ →
      (Excludes base prem q X C₁ ↔ Excludes base prem q X C₂))
    {C₁ C₂ : Set P} (h₁ : C₁ ⊆ C) (h₂ : C₂ ⊆ C) (hD : D C₁ = D C₂) (S : Set P) :
    IsSupport base prem q X C₁ S ↔ IsSupport base prem q X C₂ S := by
  have hF : SameFuture (Excluding base prem q X) C₁ C₂ := sameFuture_iff_sdiff.2 fun Y =>
    hans _ _ (Set.sdiff_subset.trans h₁) (Set.sdiff_subset.trans h₂) (hstable _ _ h₁ h₂ hD Y)
  exact Set.ext_iff.1 hF.grounds_eq S

end General

theorem future_needs_minComplete :
    (∀ S, IsSupport Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) S ↔
        IsSupport Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) S) ∧
      ¬ SameFuture (Excluding Set.univ Infinite.prem Infinite.q Set.univ) (Set.univ : Set ℕ) ∅ := by
  have hnot : ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) := fun h => by
    obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff ∅).1 h 0; exact hn
  refine ⟨fun S => ⟨fun h => absurd h (Infinite.no_support S), fun h => ?_⟩, fun h => ?_⟩
  · exfalso
    have : S = ∅ := Set.subset_empty_iff.1 h.1
    subst this; exact hnot h.2.1
  · exact hnot (h.mem_iff.1 Infinite.catalogue_excludes)

/-! ## Realizing antichains, and what the hull forgets -/

namespace Realize
variable {P : Type}

/-- Situations are sets of premises held; premise `p` holds at `m` iff `p ∈ m`. -/
def prem : P → Set P → Prop := fun p m => p ∈ m
/-- The question: is the situation in `U`? (answers in `Prop`) -/
def q (U : Set (Set P)) : Set P → Prop := fun m => m ∈ U
/-- The excluded answer: `False`. -/
def X : Set Prop := {False}

theorem excludes_iff (𝒜 : Set (Set P)) (S : Set P) :
    Excludes Set.univ prem (q (Generated 𝒜)) X S ↔ S ∈ Generated 𝒜 := by
  constructor
  · intro h
    by_contra hS
    exact h S ⟨trivial, fun p hp => hp⟩ (Set.mem_singleton_iff.2 (eq_false hS))
  · rintro ⟨A, hA, hAS⟩ m hm hX
    have hm' : m ∈ Generated 𝒜 := ⟨A, hA, hAS.trans fun p hp => hm.2 p hp⟩
    have hX' : (m ∈ Generated 𝒜) = False := Set.mem_singleton_iff.1 hX
    exact cast hX' hm'

theorem isSupport_iff {𝒜 : Set (Set P)} (h𝒜 : IsAntichain (· ⊆ ·) 𝒜) (S : Set P) :
    IsSupport Set.univ prem (q (Generated 𝒜)) X Set.univ S ↔ S ∈ 𝒜 := by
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

/-- The exclusions with support families `𝒜₁` and `𝒜₂`. -/
abbrev Ex₁ (S : Set (Fin 4)) : Prop := Excludes Set.univ prem (q (Generated 𝒜₁)) X S
abbrev Ex₂ (S : Set (Fin 4)) : Prop := Excludes Set.univ prem (q (Generated 𝒜₂)) X S

theorem supports₁ (S : Set (Fin 4)) :
    IsSupport Set.univ prem (q (Generated 𝒜₁)) X Set.univ S ↔ S = {0, 1} ∨ S = {2, 3} := by
  rw [isSupport_iff antichain₁]; simp [𝒜₁]

theorem supports₂ (S : Set (Fin 4)) :
    IsSupport Set.univ prem (q (Generated 𝒜₂)) X Set.univ S ↔ S = {0, 2} ∨ S = {1, 3} := by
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

theorem relevant₁ (p : Fin 4) : Relevant Set.univ prem (q (Generated 𝒜₁)) X Set.univ p := by
  fin_cases p
  · exact ⟨{0, 1}, (supports₁ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{0, 1}, (supports₁ _).2 (Or.inl rfl), by simp⟩
  · exact ⟨{2, 3}, (supports₁ _).2 (Or.inr rfl), by simp⟩
  · exact ⟨{2, 3}, (supports₁ _).2 (Or.inr rfl), by simp⟩

theorem relevant₂ (p : Fin 4) : Relevant Set.univ prem (q (Generated 𝒜₂)) X Set.univ p := by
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

theorem hull_forgets :
    Ex₁ Set.univ ∧ Ex₂ Set.univ ∧
    (∀ p, ¬ Essential Set.univ prem (q (Generated 𝒜₁)) X Set.univ p ∧
          ¬ Essential Set.univ prem (q (Generated 𝒜₂)) X Set.univ p) ∧
    (∀ p, Relevant Set.univ prem (q (Generated 𝒜₁)) X Set.univ p ∧
          Relevant Set.univ prem (q (Generated 𝒜₂)) X Set.univ p) ∧
    (∀ p : Fin 4, Ex₁ (Set.univ \ {p}) ∧ Ex₂ (Set.univ \ {p})) ∧
    Ex₁ (Set.univ \ {0, 1}) ∧ ¬ Ex₂ (Set.univ \ {0, 1}) := by
  refine ⟨(single₁ 0).mono Set.sdiff_subset, (single₂ 0).mono Set.sdiff_subset,
    fun p => ⟨fun h => h.2.2 (single₁ p), fun h => h.2.2 (single₂ p)⟩,
    fun p => ⟨relevant₁ p, relevant₂ p⟩, fun p => ⟨single₁ p, single₂ p⟩,
    withdraw01_keeps₁, withdraw01_kills₂⟩

end Realize

end Cascade.Withdrawal.Survival
