import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import Cascade.Observation
import CascadeMemory.JointIdentification.Trials.OneVersusTwo
import Mathlib.Data.Set.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Push

/-!
# Kinds of attribution: derivability, free combination and laws that couple

Three relations between two attributions on the cases of a family:

* `FreeOf`: two cases of the family agree on one attribution and differ on the other, that is, the one does not
  resolve the other (`freeOf_iff_not_resolves`).
* `FreelyCombinable`: every pair of separately possible values is jointly admitted.
* `SchematicallyFree`: no single function reads one off the other on every family of a class.

1. Free combination of two underdetermined attributions makes each free of the other (`free_of_combinable`,
   `mutually_free_of_combinable`).  The converse fails: under the law that denotation implies existence the two are each
   free of the other and not freely combinable (`designation_existence_coupled`), and existence is derivable where the
   description denotes (`existence_derivable_where_denotes`).
2. Restricting a family keeps derivability (`resolves_antitone`) and can create it, as in
   that example.  For a nonempty type of values, schematic freedom over a class is freedom on its union
   (`schematicallyFree_iff_freeOf_sUnion`).
3. The joint image of two attributions does not determine direct adjacency (`jointImage_direct_eq_mediated` in
   `DerivationLimits.lean`).
4. For identity among three handles, two label vectors can give the same identification (`labels_not_faithful`), and a
   merge of classes need not be an update of one pair flag (`merge_not_single_flag`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.DegreesOfFreedom

open Cascade.Answer Cascade.Family Cascade.Sufficiency
open Cascade.Observation (Resolves resolves_iff_factor)

section Derivability
variable {M K L : Type}

/-! `k` is *derivable* from `l` on `Γ` when `Resolves Γ l k`.  For an inhabited `K` this says that one function reads
`k` off `l` on every admitted case (`Cascade.Observation.resolves_iff_factor`). -/

/-- `k` is **free of** `l` on `Γ`: two admitted cases agree on `l` and differ on `k`. -/
def FreeOf (Γ : Set M) (k : M → K) (l : M → L) : Prop := ∃ m ∈ Γ, ∃ m' ∈ Γ, l m = l m' ∧ k m ≠ k m'

theorem freeOf_iff_not_resolves {Γ : Set M} {k : M → K} {l : M → L} :
    FreeOf Γ k l ↔ ¬ Resolves Γ l k := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩ h
    exact hne (h m hm m' hm' e)
  · intro h
    by_contra hn
    exact h fun m hm m' hm' e => by_contra fun hne => hn ⟨m, hm, m', hm', e, hne⟩

theorem resolves_antitone {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {k : M → K} {l : M → L} :
    Resolves Γ l k → Resolves Γ' l k := fun hr m hm m' hm' e => hr m (h hm) m' (h hm') e

/-- `k` is derivable from `l` **where** `w` holds. -/
def DerivableWhere (Γ : Set M) (w : M → Prop) (k : M → K) (l : M → L) : Prop := Resolves (restrict Γ w) l k

end Derivability

/-! ## Free combination -/

section Combination
variable {M K L : Type}

open JointIdentification.Trials (jointImage jointImage_subset_prod)

/-! The jointly admitted pairs of values are `jointImage Γ k l`; each is a pair of marginal values
(`jointImage_subset_prod`). -/

/-- Every pair of separately possible values is jointly admitted. -/
def FreelyCombinable (Γ : Set M) (k : M → K) (l : M → L) : Prop := Field Γ k ×ˢ Field Γ l ⊆ jointImage Γ k l

theorem freelyCombinable_iff (Γ : Set M) (k : M → K) (l : M → L) :
    FreelyCombinable Γ k l ↔ jointImage Γ k l = Field Γ k ×ˢ Field Γ l :=
  ⟨fun h => Set.Subset.antisymm (jointImage_subset_prod Γ k l) h, fun h => by unfold FreelyCombinable; rw [h]⟩

theorem free_of_combinable {Γ : Set M} {k : M → K} {l : M → L} (h : FreelyCombinable Γ k l)
    (hk : Field.Underdetermined Γ k) : FreeOf Γ k l := by
  obtain ⟨m₁, h₁, m₂, h₂, hne⟩ := hk
  obtain ⟨m', hm', e⟩ := h (show (k m₂, l m₁) ∈ Field Γ k ×ˢ Field Γ l from ⟨⟨m₂, h₂, rfl⟩, ⟨m₁, h₁, rfl⟩⟩)
  simp only [Prod.mk.injEq] at e
  exact ⟨m₁, h₁, m', hm', e.2.symm, fun h' => hne (h'.trans e.1)⟩

theorem freelyCombinable_symm {Γ : Set M} {k : M → K} {l : M → L} (h : FreelyCombinable Γ k l) :
    FreelyCombinable Γ l k := by
  rintro ⟨b, a⟩ ⟨hb, ha⟩
  obtain ⟨m, hm, e⟩ := h (show (a, b) ∈ Field Γ k ×ˢ Field Γ l from ⟨ha, hb⟩)
  simp only [Prod.mk.injEq] at e
  exact ⟨m, hm, by show (l m, k m) = (b, a); rw [e.1, e.2]⟩

theorem mutually_free_of_combinable {Γ : Set M} {k : M → K} {l : M → L} (h : FreelyCombinable Γ k l)
    (hk : Field.Underdetermined Γ k) (hl : Field.Underdetermined Γ l) : FreeOf Γ k l ∧ FreeOf Γ l k :=
  ⟨free_of_combinable h hk, free_of_combinable (freelyCombinable_symm h) hl⟩

end Combination

/-! ## Designation and existence

A case records whether a candidate bearer exists and whether a description denotes it.  The law is that of the
reference language: denotation implies existence. -/

section Coupled

/-- A case: existence of the candidate, and whether the description denotes it. -/
abbrev DE := Bool × Bool

/-- The cases in which denotation implies existence, as in the reference language. -/
def denotesImpliesExists : Set DE := {p | p.2 = true → p.1 = true}

theorem designation_existence_coupled :
    FreeOf denotesImpliesExists Prod.fst Prod.snd ∧ FreeOf denotesImpliesExists Prod.snd Prod.fst ∧
      ¬ FreelyCombinable denotesImpliesExists Prod.fst Prod.snd := by
  have h1 : ((true, false) : DE) ∈ denotesImpliesExists := fun h => Bool.noConfusion h
  have h2 : ((false, false) : DE) ∈ denotesImpliesExists := fun h => Bool.noConfusion h
  have h3 : ((true, true) : DE) ∈ denotesImpliesExists := fun _ => rfl
  refine ⟨⟨(true, false), h1, (false, false), h2, rfl, by decide⟩,
    ⟨(true, true), h3, (true, false), h1, rfl, by decide⟩, fun h => ?_⟩
  obtain ⟨m, hm, e⟩ := h (show ((false, true) : Bool × Bool) ∈
      Field denotesImpliesExists Prod.fst ×ˢ Field denotesImpliesExists Prod.snd from
    ⟨⟨(false, false), h2, rfl⟩, ⟨(true, true), h3, rfl⟩⟩)
  have h1 : m.1 = «false» := congrArg Prod.fst e
  have h2 : m.2 = «true» := congrArg Prod.snd e
  exact absurd (hm h2) (by rw [h1]; decide)

theorem existence_derivable_where_denotes :
    DerivableWhere denotesImpliesExists (fun p => p.2 = true) Prod.fst Prod.snd :=
  fun _ hm _ hm' _ => (hm.1 hm.2).trans (hm'.1 hm'.2).symm

end Coupled

/-! ## Freedom over a class of families -/

section Schematic
variable {M K L : Type}

/-- No single function reads `k` off `l` on every family of the class. -/
def SchematicallyFree (𝒞 : Set (Set M)) (k : M → K) (l : M → L) : Prop :=
  ∀ f : L → K, ∃ Γ ∈ 𝒞, ¬ SuffOn Γ k l f

theorem schematicallyFree_iff_freeOf_sUnion [Nonempty K] (𝒞 : Set (Set M)) (k : M → K) (l : M → L) :
    SchematicallyFree 𝒞 k l ↔ FreeOf (⋃₀ 𝒞) k l := by
  rw [freeOf_iff_not_resolves, resolves_iff_factor]
  constructor
  · rintro h ⟨f, hf⟩
    obtain ⟨Γ, hΓ, hn⟩ := h f
    exact hn (suffOn_mono (Set.subset_sUnion_of_mem hΓ) hf)
  · intro h f
    by_contra hn
    have hall : ∀ Γ ∈ 𝒞, SuffOn Γ k l f := fun Γ hΓ => by_contra fun hs => hn ⟨Γ, hΓ, hs⟩
    exact h ⟨f, fun m ⟨Γ, hΓ, hm⟩ => hall Γ hΓ m hm⟩

end Schematic

/-! ## Encodings and operations: identity among three handles

An identity attribution among handles `0, 1, 2` is an equivalence relation.  *Labels* send each handle to a token;
*pair flags* record, for each ordered pair, whether the two handles are identified.  *Merge* identifies the classes of
two handles. -/

section Identity

/-- A pair-flag presentation of a relation among three handles. -/
abbrev Flags := Fin 3 → Fin 3 → Bool

/-- The identity reading of a label vector. -/
def ofLabels (ℓ : Fin 3 → Fin 3) : Flags := fun i j => decide (ℓ i = ℓ j)

theorem labels_not_faithful : ∃ ℓ ℓ' : Fin 3 → Fin 3, ℓ ≠ ℓ' ∧ ofLabels ℓ = ofLabels ℓ' :=
  ⟨![0, 0, 1], ![1, 1, 0], by decide, by decide⟩

/-- Merge of the classes of `a` and `b` in an equivalence (presented by flags). -/
def merge (R : Flags) (a b : Fin 3) : Flags :=
  fun i j => R i j || (R i a && R b j) || (R i b && R a j)

/-- Set one flag (and its mirror, to keep symmetry). -/
def setFlag (R : Flags) (a b : Fin 3) (v : Bool) : Flags :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then v else R i j

/-- `0 ~ 1`, `2` alone. -/
def R01 : Flags := ofLabels ![0, 0, 1]

theorem merge_not_single_flag : ∀ a b : Fin 3, ∀ v : Bool, setFlag R01 a b v ≠ merge R01 0 2 := by
  decide

theorem merge_R01 : merge R01 0 2 = ofLabels ![0, 0, 0] := by decide

end Identity

end Cascade.Reference.Kinds.DegreesOfFreedom
