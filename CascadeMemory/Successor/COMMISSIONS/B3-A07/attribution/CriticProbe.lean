import Cascade.Answer.Field
import Cascade.Family
import COMMISSIONS.«B3-A07».attribution.Kinds
import COMMISSIONS.«B3-A07».attribution.Existence
import COMMISSIONS.«B3-A07».attribution.Presentations
import COMMISSIONS.«B3-A07».attribution.Change
import Mathlib.Order.Lattice
import Mathlib.Order.Basic

/-!
# B3-A07 critic probe

**Independent critic's module on locked N-r2.**  Nothing here is adopted.  It does not edit the investigator's
modules; it imports them and tests four of their interpretive conclusions.

1. **Supply *is* a family operation after Book I's expansion** (`supply_as_restriction`,
   `vp_supply_is_restriction`).  Pair each case with the meanings in play (Book I §4.4 `expand`) and ask the one
   question "the answer under the paired meaning".  Then the unsupplied and the supplied fields are the fields of
   that single question on two restrictions (Book I §4.1) of one family.  `Reconstruction.supply_not_family_operation`
   holds only because it fixes the old question; it is a variant of Book I's own
   `Cascade.Supply.meaning_change_not_restriction` (§8.1).
2. **The supply/accept non-commutation is an as-made versus re-read distinction**
   (`supply_accept_commute_expanded`, `fibre_reread`, `fibre_asMade`).  On the expanded family supplying and
   accepting are both restrictions and commute (`Cascade.Family.restrict_comm`).  What fails to commute in
   `Presentations.supply_accept_noncommute` is whether the report's content is frozen under the meaning in force
   when it was accepted or re-read under the supplied meaning.
3. **Schematic freedom over evidence restrictions is freedom on the law family** (`schematic_restrictions_iff`);
   it does not separate attributions of the *same* logical structure (`same_structure_schematically_free`).  A
   structural criterion is offered instead: **the identity kind with merge and common refinement is not
   distributive, so no injective encoding into any distributive lattice — in particular into Boolean existence
   coordinates `Fin 3 → Bool` — carries those operations** (`no_distributive_encoding`,
   `identity_not_existence_shaped`).  The merge "locality" obstruction is the join of a lattice with a closure law,
   not a coordinate pathology (`merge_eq_join_pair`).
4. **The planned-absent discrepancy rests on a supplied designation** (`planned_open_designation`).  With the plan
   entry's designatum open between the two planned candidates, conformance is underdetermined although the
   absence of candidate 0 stays determined.
5. **Formed presents are Book I §4.4's time-like expansion** (`formed_eq_expand`), so `Change.field_formed` is the
   trace law already stated in Book I's remark to §4.4.
-/

set_option autoImplicit false

namespace CascadeResearch.A07.Critic

open Cascade.Answer Cascade.Family
open CascadeResearch.A07

/-! ## 1–2. Supply of meaning on an expanded family -/

section Supply
variable {P : Pres} {A : Type}

/-- Cases paired with every meaning in play: Book I's expansion with a constant interpretation set. -/
def Ex (Γ : Set P.Case) (Ms : Set (IQ P A)) : Set (P.Case × IQ P A) := expand Γ fun _ => Ms

/-- The single question: the answer under the paired meaning. -/
def Q (p : P.Case × IQ P A) : Status A := p.2.eval p.1

/-- **Supply is restriction on the expanded family.** -/
theorem supply_as_restriction (Γ : Set P.Case) (Ms : Set (IQ P A)) {μ : IQ P A} (hμ : μ ∈ Ms) :
    Field (restrict (Ex Γ Ms) fun p => p.2 = μ) Q = Field Γ μ.eval := by
  ext s
  constructor
  · rintro ⟨⟨x, ν⟩, ⟨⟨hx, -⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, μ), ⟨⟨hx, hμ⟩, rfl⟩, rfl⟩

/-- The report "the answer is `a`", conditional policy, **re-read** under the paired meaning. -/
def reread (a : A) (p : P.Case × IQ P A) : Prop := Q p = .value a ∨ Q p = .uninterpreted

/-- The same report with its content **frozen** under the meaning `q₀` in force when it was accepted. -/
def asMade (q₀ : IQ P A) (a : A) (p : P.Case × IQ P A) : Prop :=
  q₀.eval p.1 = .value a ∨ q₀.eval p.1 = .uninterpreted

/-- The cases left at meaning `μ`. -/
def fibreAt (S : Set (P.Case × IQ P A)) (μ : IQ P A) : Set P.Case := Prod.fst '' restrict S fun p => p.2 = μ

/-- **Supplying and accepting commute on the expanded family**: both are restrictions. -/
theorem supply_accept_commute_expanded (Γ : Set P.Case) (Ms : Set (IQ P A)) (μ : IQ P A) (a : A) :
    restrict (restrict (Ex Γ Ms) fun p => p.2 = μ) (reread a) =
      restrict (restrict (Ex Γ Ms) (reread a)) fun p => p.2 = μ :=
  restrict_comm _ _ _

/-- Re-read acceptance, read at meaning `μ`, is the investigator's acceptance under `μ`. -/
theorem fibre_reread (Γ : Set P.Case) (Ms : Set (IQ P A)) {μ : IQ P A} (hμ : μ ∈ Ms) (a : A) :
    fibreAt (restrict (Ex Γ Ms) (reread a)) μ = acceptIf Γ μ a := by
  ext x
  constructor
  · rintro ⟨⟨y, ν⟩, ⟨⟨⟨hy, -⟩, hr⟩, rfl⟩, rfl⟩
    exact ⟨hy, hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨(x, μ), ⟨⟨⟨hx, hμ⟩, hr⟩, rfl⟩, rfl⟩

/-- As-made acceptance, read at any later meaning `μ`, keeps the cases accepted under `q₀`. -/
theorem fibre_asMade (Γ : Set P.Case) (Ms : Set (IQ P A)) {μ : IQ P A} (hμ : μ ∈ Ms) (q₀ : IQ P A) (a : A) :
    fibreAt (restrict (Ex Γ Ms) (asMade q₀ a)) μ = acceptIf Γ q₀ a := by
  ext x
  constructor
  · rintro ⟨⟨y, ν⟩, ⟨⟨⟨hy, -⟩, hr⟩, rfl⟩, rfl⟩
    exact ⟨hy, hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨(x, μ), ⟨⟨⟨hx, hμ⟩, hr⟩, rfl⟩, rfl⟩

/-- **The valve/plate instance.**  One family, one question: the unsupplied and supplied fields are the fields of
two restrictions; and the investigator's non-commuting pair is (as-made, re-read) at the supplied meaning. -/
theorem vp_supply_is_restriction :
    let sup := isOpen.supply VP.plate plateMeaning
    let E := Ex vpFamily {isOpen, sup}
    Field (restrict E fun p => p.2 = isOpen) Q = Field vpFamily isOpen.eval ∧
      Field (restrict E fun p => p.2 = sup) Q = Field vpFamily sup.eval ∧
      plateCase ∈ fibreAt (restrict E (asMade isOpen true)) sup ∧
      plateCase ∉ fibreAt (restrict E (reread true)) sup := by
  intro sup E
  have h0 : isOpen ∈ ({isOpen, sup} : Set (IQ vpPres Bool)) := Or.inl rfl
  have h1 : sup ∈ ({isOpen, sup} : Set (IQ vpPres Bool)) := Or.inr rfl
  refine ⟨supply_as_restriction _ _ h0, supply_as_restriction _ _ h1, ?_, ?_⟩
  · rw [fibre_asMade _ _ h1]; exact supply_accept_noncommute.1
  · rw [fibre_reread _ _ h1]; exact supply_accept_noncommute.2

end Supply

/-! ## 3a. Schematic freedom over evidence restrictions -/

section Schematic
variable {M K L : Type}

theorem sUnion_restrictions (Γ : Set M) : ⋃₀ {Γ' | ∃ e : M → Prop, Γ' = restrict Γ e} = Γ := by
  ext m
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hm⟩; exact hm.1
  · intro hm; exact ⟨Γ, ⟨fun _ => True, by ext; simp [restrict]⟩, hm⟩

/-- **Schematic freedom over the evidence restrictions of a family is freedom on that family.** -/
theorem schematic_restrictions_iff [Nonempty K] (Γ : Set M) (k : M → K) (l : M → L) :
    SchematicallyFree {Γ' | ∃ e : M → Prop, Γ' = restrict Γ e} k l ↔ FreeOf Γ k l := by
  rw [schematicallyFree_iff_freeOf_sUnion, sUnion_restrictions]

/-- **Non-derivability does not see logical structure**: two Boolean coordinates of one Boolean product are
schematically free of each other over the same class. -/
theorem same_structure_schematically_free :
    SchematicallyFree {Γ' | ∃ e : Bool × Bool → Prop, Γ' = restrict Set.univ e} Prod.fst Prod.snd ∧
      SchematicallyFree {Γ' | ∃ e : Bool × Bool → Prop, Γ' = restrict Set.univ e} Prod.snd Prod.fst := by
  constructor
  · rw [schematic_restrictions_iff]
    exact ⟨(true, false), trivial, (false, false), trivial, rfl, by decide⟩
  · rw [schematic_restrictions_iff]
    exact ⟨(false, true), trivial, (false, false), trivial, rfl, by decide⟩

end Schematic

/-! ## 3b. The identity kind is not distributive -/

section Lattice

/-- Common refinement of two identifications. -/
def meetF (R S : Flags) : Flags := fun i j => R i j && S i j

/-- The union of two relations. -/
def unionF (R S : Flags) : Flags := fun i j => R i j || S i j

/-- Merge-closure of two identifications on three handles: one composition step suffices. -/
def joinF (R S : Flags) : Flags := fun i j =>
  unionF R S i j || (unionF R S i 0 && unionF R S 0 j) || (unionF R S i 1 && unionF R S 1 j) ||
    (unionF R S i 2 && unionF R S 2 j)

/-- An identification (equivalence relation) of the three handles, as a decidable check. -/
def isEqv (R : Flags) : Prop :=
  (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true)

instance (R : Flags) : Decidable (isEqv R) := by unfold isEqv; infer_instance

/-- Three pairwise-crossing identifications and the discrete one. -/
def ia : Flags := ofLabels ![0, 0, 1]
def ib : Flags := ofLabels ![0, 1, 0]
def ic : Flags := ofLabels ![1, 0, 0]
def ibot : Flags := ofLabels ![0, 1, 2]

theorem crossing_facts :
    meetF ia (joinF ib ic) = ia ∧ joinF (meetF ia ib) (meetF ia ic) = ibot ∧ ia ≠ ibot := by decide

theorem crossing_eqv :
    isEqv ia ∧ isEqv ib ∧ isEqv ic ∧ isEqv (joinF ib ic) ∧ isEqv (meetF ia ib) ∧ isEqv (meetF ia ic) ∧
      isEqv (meetF ia (joinF ib ic)) ∧ isEqv (joinF (meetF ia ib) (meetF ia ic)) := by
  decide

/-- **No distributive encoding of identity with its operations.**  No map of identifications into a
distributive lattice is injective on identifications and carries merge-closure to `⊔` and common refinement to
`⊓`.  The class excluded is exactly: encodings whose kind-operations are lattice operations of a distributive
codomain (every Boolean coordinate system with pointwise operations is one). -/
theorem no_distributive_encoding {D : Type} [DistribLattice D] (φ : Flags → D)
    (hinj : ∀ R S, isEqv R → isEqv S → φ R = φ S → R = S)
    (hjoin : ∀ R S, isEqv R → isEqv S → φ (joinF R S) = φ R ⊔ φ S)
    (hmeet : ∀ R S, isEqv R → isEqv S → φ (meetF R S) = φ R ⊓ φ S) : False := by
  obtain ⟨ea, eb, ec, ebc, eab, eac, e1, e2⟩ := crossing_eqv
  obtain ⟨f1, f2, f3⟩ := crossing_facts
  have key : φ (meetF ia (joinF ib ic)) = φ (joinF (meetF ia ib) (meetF ia ic)) := by
    rw [hmeet _ _ ea ebc, hjoin _ _ eb ec, hjoin _ _ eab eac, hmeet _ _ ea eb, hmeet _ _ ea ec, inf_sup_left]
  have := hinj _ _ e1 e2 key
  rw [f1, f2] at this
  exact f3 this

/-- **Identity among three handles is not existence-shaped**: Boolean existence attributions of three
candidates, with pointwise operations, cannot encode identifications so that merge and refinement act as their
operations. -/
theorem identity_not_existence_shaped (φ : Flags → (Fin 3 → Bool))
    (hinj : ∀ R S, isEqv R → isEqv S → φ R = φ S → R = S)
    (hjoin : ∀ R S, isEqv R → isEqv S → φ (joinF R S) = φ R ⊔ φ S)
    (hmeet : ∀ R S, isEqv R → isEqv S → φ (meetF R S) = φ R ⊓ φ S) : False :=
  no_distributive_encoding φ hinj hjoin hmeet

/-- The identification of exactly the pair `a, b`. -/
def pairF (a b : Fin 3) : Flags := fun i j => decide (i = j) || (decide (i = a) && decide (j = b)) ||
  (decide (i = b) && decide (j = a))

set_option maxRecDepth 100000 in
/-- **Merge is the lattice join with a one-pair identification**: a single-flag update followed by the
transitivity law's closure.  Its non-locality on pair flags is the closure law, not a separate obstruction. -/
theorem merge_eq_join_pair : ∀ R : Flags, isEqv R → ∀ a b : Fin 3, merge R a b = joinF R (pairF a b) := by
  decide

/-- The investigator's instance. -/
theorem merge_R01_eq_join_pair (a b : Fin 3) : merge R01 a b = joinF R01 (pairF a b) :=
  merge_eq_join_pair R01 (by decide) a b

end Lattice

/-! ## 4. The planned-absent discrepancy needs a supplied designation -/

section Planned

/-- Both planned candidates were called for; the site observation establishes only that candidate `0` is
absent; which candidate the plan entry designates is open. -/
def plannedOpen : Set (DualCase Cand) :=
  {w | (w.desig = some 0 ∨ w.desig = some 1) ∧ w.called 0 = true ∧ w.called 1 = true ∧ w.ex 0 = false}

/-- **Conformance becomes open; absence of `0` stays determined.** -/
theorem planned_open_designation :
    Field.Underdetermined plannedOpen conforms ∧ Field.Determined plannedOpen (fun w => w.ex 0) false := by
  let w0 : DualCase Cand := ⟨some 0, fun _ => false, fun _ => true⟩
  let w1 : DualCase Cand := ⟨some 1, fun c => decide (c = 1), fun _ => true⟩
  have h0 : w0 ∈ plannedOpen := ⟨Or.inl rfl, rfl, rfl, rfl⟩
  have h1 : w1 ∈ plannedOpen := ⟨Or.inr rfl, rfl, rfl, rfl⟩
  refine ⟨⟨w0, h0, w1, h1, by decide⟩, ⟨⟨w0, h0⟩, fun w hw => hw.2.2.2⟩⟩

end Planned

/-! ## 5. Formed presents are an expansion -/

section Formed
variable {C U : Type}

/-- **Formed presents are Book I's expansion by the supplied responses.** -/
theorem formed_eq_expand (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Formed Adm Resp u = expand Adm fun c => {c' | Resp c u c'} := rfl

/-- Hence `Change.formed_fst` is Book I's `fst_image_expand`. -/
theorem formed_fst_from_book (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Prod.fst '' Formed Adm Resp u = {c | c ∈ Adm ∧ HasSucc Resp u c} := by
  rw [formed_eq_expand, fst_image_expand]; rfl

end Formed

end CascadeResearch.A07.Critic
