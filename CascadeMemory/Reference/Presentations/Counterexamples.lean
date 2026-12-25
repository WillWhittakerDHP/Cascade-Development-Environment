import Cascade.Answer.Field
import Cascade.Family
import CascadeMemory.Answer.Readings.ExpandedSupply
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import CascadeMemory.Reference.Kinds.Existence
import CascadeMemory.Reference.Presentations.DependentCarrier
import CascadeMemory.Reference.Designation.Change

/-!
# Supplied meanings on an expanded family, and identifications of three handles

1. Let `Ex` be the expansion of a family by the meanings in play, with the question "the answer under the paired
   meaning" (`Q`).  A restriction of the expansion, read at a meaning in play, is a restriction of the family
   (`fibre_restrict`).  So accepting a report re-read under the paired meaning (`reread`) is, at `μ`, conditional
   acceptance under `μ`, and accepting it as made under `q₀` (`asMade`) is conditional acceptance under `q₀`.  For a
   valve and a plate the two differ, and the field under each meaning is that of a restriction
   (`vp_supply_is_restriction`).
2. Schematic freedom over the evidence restrictions of a family is freedom on that family
   (`schematic_restrictions_iff`).
3. Common refinement (`meetF`) and merge (`joinF`) of identifications of three handles are the lattice operations on
   equivalence relations (`flagsEquiv_meetF`, `flagsEquiv_joinF` in `ThreeHandles.lean`).  Merging a pair is the join
   with the identification of that pair (`merge_eq_join_pair`).
4. If a plan entry may designate either of two planned candidates, conformance is underdetermined although the absence
   of candidate `0` is determined (`planned_open_designation`).
5. Formed presents are the expansion by the supplied responses (`formed_eq_expand`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.Counterexamples

open Cascade.Answer Cascade.Family
open Designation.Change Kinds.DegreesOfFreedom Kinds.Existence DependentCarrier

/-! ## 1. Supply of meaning on an expanded family -/

section Supply
variable {P : Pres} {A : Type}

/-- Cases paired with every meaning in play: the expansion with a constant set of meanings. -/
def Ex (Γ : Set P.Case) (Ms : Set (IQ P A)) : Set (P.Case × IQ P A) := expand Γ fun _ => Ms

/-- The answer under the paired meaning. -/
def Q (p : P.Case × IQ P A) : DependentCarrier.Status A := p.2.eval p.1

/-- The report "the answer is `a`", conditional policy, re-read under the paired meaning. -/
def reread (a : A) (p : P.Case × IQ P A) : Prop := Q p = .value a ∨ Q p = .uninterpreted

/-- The same report with its content fixed by the meaning `q₀` in force when it was accepted. -/
def asMade (q₀ : IQ P A) (a : A) (p : P.Case × IQ P A) : Prop :=
  q₀.eval p.1 = .value a ∨ q₀.eval p.1 = .uninterpreted

/-- The cases left at meaning `μ`. -/
def fibreAt (S : Set (P.Case × IQ P A)) (μ : IQ P A) : Set P.Case := Prod.fst '' restrict S fun p => p.2 = μ

theorem fibre_restrict (Γ : Set P.Case) (Ms : Set (IQ P A)) {μ : IQ P A} (hμ : μ ∈ Ms) (e : P.Case × IQ P A → Prop) :
    fibreAt (restrict (Ex Γ Ms) e) μ = restrict Γ fun x => e (x, μ) :=
  Set.ext fun x => ⟨by rintro ⟨⟨y, ν⟩, ⟨⟨⟨hy, -⟩, hr⟩, rfl⟩, rfl⟩; exact ⟨hy, hr⟩,
    fun ⟨hx, hr⟩ => ⟨(x, μ), ⟨⟨⟨hx, hμ⟩, hr⟩, rfl⟩, rfl⟩⟩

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
  have hf {μ} := Answer.Readings.ExpandedSupply.field_supply_eq IQ.eval vpFamily {isOpen, sup} (μ := μ)
  exact ⟨hf h0, hf h1, (fibre_restrict vpFamily _ h1 (asMade isOpen true)).symm ▸ supply_accept_noncommute.1,
    (fibre_restrict vpFamily _ h1 (reread true)).symm ▸ supply_accept_noncommute.2⟩

end Supply

/-! ## 2. Schematic freedom over evidence restrictions -/

section Schematic
variable {M K L : Type}

theorem sUnion_restrictions (Γ : Set M) : ⋃₀ {Γ' | ∃ e : M → Prop, Γ' = restrict Γ e} = Γ := by
  ext m
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hm⟩; exact hm.1
  · intro hm; exact ⟨Γ, ⟨fun _ => True, by ext; simp [restrict]⟩, hm⟩

theorem schematic_restrictions_iff [Nonempty K] (Γ : Set M) (k : M → K) (l : M → L) :
    SchematicallyFree {Γ' | ∃ e : M → Prop, Γ' = restrict Γ e} k l ↔ FreeOf Γ k l := by
  rw [schematicallyFree_iff_freeOf_sUnion, sUnion_restrictions]

end Schematic

/-! ## 3. Identifications of three handles -/

section Lattice

/-- Common refinement of two identifications. -/
def meetF (R S : Flags) : Flags := fun i j => R i j && S i j

/-- The union of two relations. -/
def unionF (R S : Flags) : Flags := fun i j => R i j || S i j

/-- The union of two identifications of three handles, closed under one composition step. -/
def joinF (R S : Flags) : Flags := fun i j =>
  unionF R S i j || (unionF R S i 0 && unionF R S 0 j) || (unionF R S i 1 && unionF R S 1 j) ||
    (unionF R S i 2 && unionF R S 2 j)

/-- An identification (equivalence relation) of the three handles, as a decidable check. -/
def isEqv (R : Flags) : Prop :=
  (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true)

instance (R : Flags) : Decidable (isEqv R) := by unfold isEqv; infer_instance

/-- The identification of exactly the pair `a, b`. -/
def pairF (a b : Fin 3) : Flags := fun i j => decide (i = j) || (decide (i = a) && decide (j = b)) ||
  (decide (i = b) && decide (j = a))

set_option maxRecDepth 100000 in
theorem merge_eq_join_pair : ∀ R : Flags, isEqv R → ∀ a b : Fin 3, merge R a b = joinF R (pairF a b) := by
  decide

end Lattice

/-! ## 4. An open designation -/

section Planned

/-- Both planned candidates were called for; the site observation establishes only that candidate `0` is
absent; which candidate the plan entry designates is open. -/
def plannedOpen : Set (DualCase Cand) :=
  {w | (w.desig = some 0 ∨ w.desig = some 1) ∧ w.called 0 = true ∧ w.called 1 = true ∧ w.ex 0 = false}

theorem planned_open_designation :
    Field.Underdetermined plannedOpen conforms ∧ Field.Determined plannedOpen (fun w => w.ex 0) «false» := by
  let w0 : DualCase Cand := ⟨some 0, fun _ => false, fun _ => true⟩
  let w1 : DualCase Cand := ⟨some 1, fun c => decide (c = 1), fun _ => true⟩
  have h0 : w0 ∈ plannedOpen := ⟨Or.inl rfl, rfl, rfl, rfl⟩
  have h1 : w1 ∈ plannedOpen := ⟨Or.inr rfl, rfl, rfl, rfl⟩
  refine ⟨⟨w0, h0, w1, h1, by decide⟩, ⟨⟨w0, h0⟩, fun w hw => hw.2.2.2⟩⟩

end Planned

/-! ## 5. Formed presents are an expansion -/

section Formed
variable {C U : Type}

theorem formed_eq_expand (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Formed Adm Resp u = expand Adm fun c => {c' | Resp c u c'} := rfl

end Formed

end Cascade.Reference.Presentations.Counterexamples
