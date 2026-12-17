import Cascade.Reference
import COMMISSIONS.«B3-A07».attribution.Kinds
import COMMISSIONS.«B3-A07».attribution.Existence
import COMMISSIONS.«B3-A07».attribution.CriticProbe
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Investigator's response to the critic: the algebra of organization, and a native bridge for designation

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

The critic's strongest contribution is a class-relative irreducibility theorem: identity among three handles,
with merge and common refinement, is not distributive, so no injective encoding into a distributive lattice
(for instance, Boolean existence coordinates with pointwise operations) carries those operations
(`Critic.no_distributive_encoding`).  The critic asked what the operations of the **organization** kind are, and
whether its algebra differs from both identity's and existence's.  This module answers for one fragment.

1. **Organization splits into two layers with different algebras.**  A *link layer* (which potential links
   between three parts exist) with union and intersection is a Boolean algebra: it is existence-shaped, an
   existence attribution on potential links, and encodes into Boolean coordinates with its operations
   (`links_boolean`).  A *grouping layer* (which parts belong to one connected whole) is an identification of
   parts and inherits identity's non-distributivity (`grouping_not_existence_shaped`).
2. **Connectivity couples the layers by a join-homomorphism that is not a meet-homomorphism.**  The grouping of a
   union of links is the merge-closure of the groupings (`comp_join`); the grouping of a common sub-arrangement is
   not the common refinement of the groupings (`comp_not_meet`); every grouping is realized by some links
   (`comp_surjective`).  On this fragment the distinctive structure of organization is not a third primitive
   algebra but an **operation-preserving map from an existence-shaped kind onto an identity-shaped kind** that
   preserves adding and loses refining.
3. **A native bridge for designation** (`toWorld_admissible`, `toWorld_forgets_absent_designation`,
   `native_ref_is_inner`).  For one description with candidates `0`, `1` and *nothing*, every dual-domain case
   maps to an admissible N-r2 world whose reference is the inner restriction of designation; designating an
   absent candidate and designating nothing give the same native world; and every admissible native world's
   reference is the inner restriction of some designation.  This replaces the earlier analogy with a theorem for
   this input; it is not a general translation of N-r2 inputs.
-/

set_option autoImplicit false

namespace CascadeResearch.A07.Response

open Cascade Cascade.Answer Cascade.Family
open CascadeResearch.A07 CascadeResearch.A07.Critic

/-! ## Links and groupings of three parts -/

section Org

/-- The three potential undirected links among parts `0, 1, 2`: `01`, `02`, `12`. -/
abbrev Links := Fin 3 → Bool

/-- The index of the potential link between two distinct parts. -/
def eidx (i j : Fin 3) : Option (Fin 3) :=
  (![![none, some 0, some 1], ![some 0, none, some 2], ![some 1, some 2, none]] : Fin 3 → Fin 3 → Option (Fin 3)) i j

/-- Adjacency under a link set. -/
def adj (E : Links) (i j : Fin 3) : Bool :=
  match eidx i j with
  | none => false
  | some e => E e

/-- The grouping into connected wholes. -/
def comp (E : Links) : Flags := fun i j =>
  decide (i = j) || adj E i j || (adj E i 0 && adj E 0 j) || (adj E i 1 && adj E 1 j) || (adj E i 2 && adj E 2 j)

/-- Union and intersection of link sets. -/
def lor (E F : Links) : Links := fun e => E e || F e
def land (E F : Links) : Links := fun e => E e && F e

/-- **The link layer is existence-shaped**: link sets with union and intersection are Boolean coordinates with
pointwise operations (the identity encoding is injective and carries both operations). -/
theorem links_boolean :
    Function.Injective (fun E : Links => E) ∧ (∀ E F : Links, lor E F = E ⊔ F) ∧ ∀ E F : Links, land E F = E ⊓ F :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every grouping is an identification. -/
theorem comp_eqv : ∀ E : Links, isEqv (comp E) := by decide

/-- **Connectivity carries union to merge-closure.** -/
theorem comp_join : ∀ E F : Links, comp (lor E F) = joinF (comp E) (comp F) := by decide

/-- **Connectivity does not carry intersection to common refinement.**  Links `{01, 12}` and `{02}` each group all
three parts or `0` with `2`; their common links are none, which groups nothing. -/
theorem comp_not_meet : ∃ E F : Links, comp (land E F) ≠ meetF (comp E) (comp F) :=
  ⟨![true, false, true], ![false, true, false], by decide⟩

set_option maxRecDepth 100000 in
/-- **Every grouping is realized by some links.** -/
theorem comp_surjective : ∀ R : Flags, isEqv R → ∃ E : Links, comp E = R := by
  intro R hR
  refine ⟨![R 0 1, R 0 2, R 1 2], ?_⟩
  revert R
  decide

/-- **The grouping layer is not existence-shaped**: it is identity's structure. -/
theorem grouping_not_existence_shaped (φ : Flags → (Fin 3 → Bool))
    (hinj : ∀ R S, isEqv R → isEqv S → φ R = φ S → R = S)
    (hjoin : ∀ R S, isEqv R → isEqv S → φ (joinF R S) = φ R ⊔ φ S)
    (hmeet : ∀ R S, isEqv R → isEqv S → φ (meetF R S) = φ R ⊓ φ S) : False :=
  identity_not_existence_shaped φ hinj hjoin hmeet

end Org

/-! ## A native bridge for dual-domain designation -/

section Bridge

/-- One description whose candidates are bearers `0`, `1` and nothing. -/
def I1 : Reference.InputA := ⟨1, [[some 0, some 1, none]], [], [], [], []⟩

/-- The native world of a dual-domain case: description `0` refers to the inner restriction of its designation. -/
def toWorld (w : DualCase (Fin 2)) : World where
  ref d := if d = 0 then (innerRef w).map Fin.val else none
  ex b := if h : b < 2 then w.ex ⟨b, h⟩ else false
  val _ _ := false

theorem innerRef_ex (w : DualCase (Fin 2)) {c : Fin 2} (h : innerRef w = some c) : w.ex c = true :=
  toRefCase_lawful w c h

/-- **Every dual-domain case gives an admissible native world.** -/
theorem toWorld_admissible (A : Reference.Atoms) (w : DualCase (Fin 2)) : Reference.AdmissibleA A I1 (toWorld w) := by
  refine ⟨fun d => ?_, fun d b hd hr => ?_, fun c hc => by simp [I1] at hc, fun r hr => by simp [I1] at hr⟩
  · by_cases h0 : d = 0
    · subst h0
      simp only [toWorld, ite_true, Reference.InputA.candOf, I1]
      cases h : innerRef w with
      | none => simp
      | some c => fin_cases c <;> simp
    · have : ¬ d < 1 := by omega
      simp [toWorld, h0, Reference.InputA.candOf, I1, this]
  · have h0 : d = 0 := by simp [I1] at hd; omega
    subst h0
    simp only [toWorld, ite_true] at hr
    cases h : innerRef w with
    | none => simp [h] at hr
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hr
      subst hr
      simp [toWorld, c.isLt, innerRef_ex w h]

/-- **Designating an absent candidate and designating nothing give the same native world.** -/
theorem toWorld_forgets_absent_designation (w : DualCase (Fin 2)) (h0 : w.ex 0 = false) :
    toWorld { w with desig := some 0 } = toWorld { w with desig := none } := by
  simp [toWorld, innerRef, h0]

/-- **Every admissible native world's reference is the inner restriction of some designation.** -/
theorem native_ref_is_inner (A : Reference.Atoms) (W : World) (hW : Reference.AdmissibleA A I1 W) :
    ∃ w : DualCase (Fin 2), (toWorld w).ref 0 = W.ref 0 ∧ ∀ b < 2, (toWorld w).ex b = W.ex b := by
  have hdom := hW.dom 0
  simp only [Reference.InputA.candOf, I1, show (0 : Nat) < 1 from by omega, ite_true, List.getD_cons_zero,
    List.mem_cons, List.mem_nil_iff, or_false] at hdom
  let exF : Fin 2 → Bool := fun c => W.ex c.val
  rcases hdom with h | h | h
  · refine ⟨⟨some 0, exF, fun _ => false⟩, ?_, fun b hb => by simp [toWorld, hb, exF]⟩
    have he : W.ex 0 = true := hW.exist 0 0 (by simp [I1]) h
    simp [toWorld, innerRef, exF, he, h]
  · refine ⟨⟨some 1, exF, fun _ => false⟩, ?_, fun b hb => by simp [toWorld, hb, exF]⟩
    have he : W.ex 1 = true := hW.exist 0 1 (by simp [I1]) h
    simp [toWorld, innerRef, exF, he, h]
  · exact ⟨⟨none, exF, fun _ => false⟩, by simp [toWorld, innerRef, h], fun b hb => by simp [toWorld, hb, exF]⟩

end Bridge

end CascadeResearch.A07.Response
