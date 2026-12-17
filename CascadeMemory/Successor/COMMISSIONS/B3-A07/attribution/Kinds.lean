import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import Cascade.Observation
import Research.JointIdentification.OneTrialTwoTrial
import Mathlib.Data.Set.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Push

/-!
# Kinds of attribution: derivability, free combination and laws that couple

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

Will's hypothesis: existence, identity and organization are attributed to a common proposed bearer as
*irreducible degrees of freedom with different logical structures that cannot be derived from one another*.
This module separates three claims that the hypothesis is easily confused with, and proves how they relate.

* **Non-derivability on a family** (`FreeOf`).  No function reads one attribution off another on the admitted
  cases.  This is the preparation's `FreeBeyond`, re-proved here on N-r2 (`freeOf_iff_not_resolves`).
* **Free combination** (`FreelyCombinable`).  Every pair of separately possible values is jointly admitted:
  the joint image is the product of the marginal fields.
* **Schematic non-derivability** (`SchematicallyFree`).  No *single* derivation works across a whole class of
  families — the class fixed by the kinds' own laws rather than by the evidence of one inquiry.

Results.

1. Free combination with nontrivial marginals gives mutual non-derivability (`free_of_combinable`,
   `mutually_free_of_combinable`).  The converse fails: denotation-implies-existence couples a designation and
   an existence attribution that are nonetheless mutually non-derivable (`designation_existence_coupled`).  So
   different types do not prove independent selectability, and a coupling law does not refute
   non-derivability.  The law is recovered exactly as the joint image (`joint_eq_law`).
2. Non-derivability on a family is **not intrinsic**: accepted evidence can make one kind derivable from
   another (`resolves_antitone`, `evidence_creates_derivability`).  Read as a claim about the bearer, Will's
   "cannot be derived" must be schematic.  Schematic freedom over a class is exactly non-derivability on the
   union of the class (`schematicallyFree_iff_freeOf_sUnion`); it survives every restriction of the evidence
   inside the class because it never depended on one inquiry.  *Revised after criticism:* over the class of
   evidence restrictions it is freedom on the law family itself (`Critic.schematic_restrictions_iff`), and it
   does not register logical structure (`Critic.same_structure_schematically_free`).  It reads only the
   "cannot be derived" half of Will's hypothesis; `Critic.no_distributive_encoding` reads the "different logical
   structure" half.
3. **Encoding is cheap; operations are not.**  Every pair of kinds is represented by product coordinates with a
   law (`joint_represents`), so field information alone never decides irreducibility.  What can decide it,
   relative to a stated class of encodings, is whether the kind's own operations act as the encoding's
   operations.  For identity among three handles: per-handle labels are not faithful to identity
   (`labels_not_faithful`); the faithful pair-flag encoding is not closed under single-flag updates for
   *merge* (`merge_not_single_flag`).  *Revised after criticism:* merge is the lattice join with a one-pair
   identification (`Critic.merge_eq_join_pair`), so this non-locality is the transitivity law.  The stronger,
   class-relative statement is the critic's: no faithful encoding into a distributive lattice carries merge and
   common refinement.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family Cascade.Sufficiency
open Cascade.Observation (Resolves resolves_iff_factor)

section Derivability
variable {M K L : Type}

/-! `k` is **derivable** from `l` on `Γ`: one function reads `k` off `l` on every admitted case,
`∃ f : L → K, SuffOn Γ k l f`.  For an inhabited `K` this is the release's `Resolves Γ l k`
(`Cascade.Observation.resolves_iff_factor`), and `Resolves Γ l k` is the definition used here; the two
differ only when `K` is empty, where there is no admitted case at all and `Resolves` holds. -/

/-- `k` is **free of** `l` on `Γ`: two admitted cases agree on `l` and differ on `k`. -/
def FreeOf (Γ : Set M) (k : M → K) (l : M → L) : Prop := ∃ m ∈ Γ, ∃ m' ∈ Γ, l m = l m' ∧ k m ≠ k m'

/-- **Transfer to N-r2 of the preparation's `freeBeyond_iff_not_suffOn`.**  Freedom is exactly
non-derivability. -/
theorem freeOf_iff_not_resolves {Γ : Set M} {k : M → K} {l : M → L} :
    FreeOf Γ k l ↔ ¬ Resolves Γ l k := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩ h
    exact hne (h m hm m' hm' e)
  · intro h
    by_contra hn
    exact h fun m hm m' hm' e => by_contra fun hne => hn ⟨m, hm, m', hm', e, hne⟩

/-- Derivability is antitone in the family: **accepted evidence can only create derivations.** -/
theorem resolves_antitone {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {k : M → K} {l : M → L} :
    Resolves Γ l k → Resolves Γ' l k := fun hr m hm m' hm' e => hr m (h hm) m' (h hm') e

/-- Freedom is monotone: a wider family keeps every witness of freedom. -/
theorem freeOf_mono {Γ Γ' : Set M} (h : Γ ⊆ Γ') {k : M → K} {l : M → L} :
    FreeOf Γ k l → FreeOf Γ' k l := fun ⟨m, hm, m', hm', e, hne⟩ => ⟨m, h hm, m', h hm', e, hne⟩

/-- `k` is derivable from `l` **where** `w` holds. -/
def DerivableWhere (Γ : Set M) (w : M → Prop) (k : M → K) (l : M → L) : Prop := Resolves (restrict Γ w) l k

end Derivability

/-! ## Free combination -/

section Combination
variable {M K L : Type}

open JointIdentification.Trials (jointImage jointImage_subset_prod)

/-! The jointly admitted pairs of values are the joint image `jointImage Γ k l`
(`JointIdentification.Trials.jointImage`).  Every joint value is a pair of marginal values:
`jointImage_subset_prod Γ k l : jointImage Γ k l ⊆ Field Γ k ×ˢ Field Γ l`. -/

/-- **Freely combinable**: every pair of separately possible values is jointly admitted. -/
def FreelyCombinable (Γ : Set M) (k : M → K) (l : M → L) : Prop := Field Γ k ×ˢ Field Γ l ⊆ jointImage Γ k l

theorem freelyCombinable_iff (Γ : Set M) (k : M → K) (l : M → L) :
    FreelyCombinable Γ k l ↔ jointImage Γ k l = Field Γ k ×ˢ Field Γ l :=
  ⟨fun h => Set.Subset.antisymm (jointImage_subset_prod Γ k l) h, fun h => by unfold FreelyCombinable; rw [h]⟩

/-- **Free combination gives freedom.**  If `k` is underdetermined and the pairs combine freely, `k` is free
of `l`. -/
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

/-- Mutual freedom of two underdetermined, freely combinable attributions. -/
theorem mutually_free_of_combinable {Γ : Set M} {k : M → K} {l : M → L} (h : FreelyCombinable Γ k l)
    (hk : Field.Underdetermined Γ k) (hl : Field.Underdetermined Γ l) : FreeOf Γ k l ∧ FreeOf Γ l k :=
  ⟨free_of_combinable h hk, free_of_combinable (freelyCombinable_symm h) hl⟩

/-- **The law is recovered as the joint image.**  On the family of all value pairs satisfying a law, the
jointly admitted pairs are exactly the lawful pairs: a law connecting kinds is substantive structure, not a
failure of their types to differ. -/
theorem joint_eq_law (law : K → L → Prop) :
    jointImage {p : K × L | law p.1 p.2} Prod.fst Prod.snd = {p | law p.1 p.2} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨a', b'⟩, hm, e⟩
    simp only [Prod.mk.injEq] at e
    rw [← e.1, ← e.2]; exact hm
  · intro h; exact ⟨(a, b), h, rfl⟩

/-- **Encoding is cheap.**  Any two attributions are represented faithfully, on every question that reads only
them, by two coordinates of a product restricted by their joint law. -/
theorem joint_represents (Γ : Set M) (k : M → K) (l : M → L) {A : Type} (q : K × L → A) :
    Field Γ (fun m => q (k m, l m)) = Field (jointImage Γ k l) q :=
  Field.comp Γ (fun m => (k m, l m)) q

end Combination

/-! ## Designation and existence: different, mutually free and coupled

One candidate bearer.  A case records whether a description designates it (`ref`) and whether it exists
(`ex`).  The law is N-r2's *denotation implies existence*. -/

section Coupled

/-- A case: existence of the candidate, and whether the description denotes it. -/
abbrev DE := Bool × Bool

/-- N-r2's admissibility law for this fragment. -/
def denotesImpliesExists : Set DE := {p | p.2 = true → p.1 = true}

/-- **Different, mutually non-derivable and coupled.**  On the law-admitted family existence is not derivable
from denotation, denotation is not derivable from existence, and the pair is not freely combinable. -/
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
  have h1 : m.1 = false := congrArg Prod.fst e
  have h2 : m.2 = true := congrArg Prod.snd e
  exact absurd (hm h2) (by rw [h1]; decide)

/-- **One-way derivability where the description denotes.**  On the denoting cases existence is read off
denotation (it is constantly true): a coupling law is a partial derivation. -/
theorem existence_derivable_where_denotes :
    DerivableWhere denotesImpliesExists (fun p => p.2 = true) Prod.fst Prod.snd :=
  fun _ hm _ hm' _ => (hm.1 hm.2).trans (hm'.1 hm'.2).symm

end Coupled

/-! ## Freedom is relative to evidence; schematic freedom is not -/

section Schematic
variable {M K L : Type}

/-- **Accepted evidence creates a derivation.**  On the coupled family, accepting "the candidate exists" (or
any evidence fixing existence) makes existence derivable from denotation, without changing what the two
kinds mean. -/
theorem evidence_creates_derivability :
    ¬ Resolves denotesImpliesExists Prod.snd Prod.fst ∧
      Resolves (restrict denotesImpliesExists fun p => p.1 = true) Prod.snd Prod.fst := by
  refine ⟨(freeOf_iff_not_resolves).1 designation_existence_coupled.1,
    fun m hm m' hm' _ => hm.2.trans hm'.2.symm⟩

/-- **Schematically free** over a class of families: no single derivation works on every family of the class. -/
def SchematicallyFree (𝒞 : Set (Set M)) (k : M → K) (l : M → L) : Prop :=
  ∀ f : L → K, ∃ Γ ∈ 𝒞, ¬ SuffOn Γ k l f

/-- **Schematic freedom is freedom on the union of the class.** -/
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

/-- Schematic freedom is unaffected by restricting one member of the class: it survives the evidence of a
particular inquiry as long as the class keeps a witnessing family. -/
theorem schematicallyFree_of_member [Nonempty K] {𝒞 : Set (Set M)} {Γ : Set M} (hΓ : Γ ∈ 𝒞) {k : M → K}
    {l : M → L} (h : FreeOf Γ k l) : SchematicallyFree 𝒞 k l :=
  (schematicallyFree_iff_freeOf_sUnion 𝒞 k l).2 (freeOf_mono (Set.subset_sUnion_of_mem hΓ) h)

/-- The coupled designation–existence pair is schematically free over the class of all evidence
restrictions of its law-family, although particular members make existence derivable. -/
theorem coupled_schematically_free :
    SchematicallyFree {Γ | ∃ e : DE → Prop, Γ = restrict denotesImpliesExists e} Prod.fst Prod.snd ∧
      ∃ Γ ∈ {Γ | ∃ e : DE → Prop, Γ = restrict denotesImpliesExists e}, Resolves Γ Prod.snd Prod.fst := by
  have hmem : denotesImpliesExists ∈ {Γ | ∃ e : DE → Prop, Γ = restrict denotesImpliesExists e} :=
    ⟨fun _ => True, by ext m; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
  exact ⟨schematicallyFree_of_member hmem designation_existence_coupled.1,
    restrict denotesImpliesExists (fun p => p.1 = true), ⟨fun p => p.1 = true, rfl⟩,
    evidence_creates_derivability.2⟩

end Schematic

/-! ## Encodings and operations: identity among three handles

An identity attribution among handles `0, 1, 2` is an equivalence relation.  Two encodings are compared.
*Labels* send each handle to a token; *pair flags* record, for each ordered pair, whether the two handles
are identified.  The kind's characteristic operation is **merge**: identify the classes of two handles. -/

section Identity

/-- A pair-flag presentation of a relation among three handles. -/
abbrev Flags := Fin 3 → Fin 3 → Bool

/-- The identity reading of a label vector. -/
def ofLabels (ℓ : Fin 3 → Fin 3) : Flags := fun i j => decide (ℓ i = ℓ j)

/-- **Labels are not faithful to identity.**  Two label vectors give the same identification of handles:
labels carry which token, a surplus that identity does not supply. -/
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

/-- **Merge is not a single-flag update** on the faithful pair-flag encoding: merging `0` with `2` in
`{0,1}{2}` changes the flags of two unordered pairs, so no update of one unordered pair realizes it. -/
theorem merge_not_single_flag : ∀ a b : Fin 3, ∀ v : Bool, setFlag R01 a b v ≠ merge R01 0 2 := by
  decide

/-- The merge does produce the full identification. -/
theorem merge_R01 : merge R01 0 2 = ofLabels ![0, 0, 0] := by decide

end Identity

end CascadeResearch.A07
