import Cascade.Supply
import Cascade.Answer.Readings

/-!
# Supplying a meaning as a restriction of an expanded family

Pair each case with every meaning in play (`Ex`) and ask for the answer under the paired meaning (`Q`).  Meanings are
functions `M → B` here.

* `field_supply_eq`: the field under a supplied meaning is the field of a restriction of the expansion, for meanings
  of any type with an evaluation map, functions with `id` among them.
* `expanded_field_union`: the field of the whole expansion is the union of the supplied fields, so it can be
  underdetermined although every supplied meaning determines the answer (`Cascade.Supply.missing_not_union`).
* `old_fibre_not_restriction`: in the expansion, the supplied field is not a field of any
  restriction of the old meaning's fibre, whenever it is not contained in the old field
  (`Cascade.Supply.meaning_change_not_restriction` has such a pair).
* A reading space is the same data as an expansion with a premise and a question (`exp_ofExpansion`,
  `ofExpansion_exp`).  Its relative readings are the sections of the expansion over the stratum
  (`relative_iff_section`), a relative reading's field is that of the expansion cut to its graph (`field_eq_section`),
  and the possible answers are the field of the whole expansion (`possible_eq_expanded`).  A reading that is not
  relative can have a field that no relative reading has (`selfFaithful_unsound`).
* One meaning selected for all members is a family-fixed reading, the case of a constant graph.  That these selections
  all give one field does not make the space invariant (`global_restrictions_agree_not_invariant`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.ExpandedSupply
open Cascade.Answer Cascade.Family

/-! ## A reading space as an expansion -/

section Readings
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- A reading space as a family: expand the stratum by the contract, then accept the
constraints. -/
def exp (S : Space X Sig A) : Set (X × Sig) :=
  restrict (expand {x | S.base x} fun x => {σ | S.within x σ}) fun p => S.cons p.1 p.2

/-- The answer on the expansion. -/
def ansE (S : Space X Sig A) (p : X × Sig) : A := S.ans p.1 p.2

/-- A base family, a member-dependent interpretation set, a premise on
the expansion and a question on it, as a reading space. -/
def ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    Space X Sig A where
  base := fun x => x ∈ Γ
  within := fun x σ => σ ∈ I x
  cons := fun x σ => c (x, σ)
  ans := fun x σ => q (x, σ)

theorem exp_ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    exp (ofExpansion Γ I c q) = restrict (expand Γ I) c ∧
      ansE (ofExpansion Γ I c q) = q := ⟨rfl, rfl⟩

theorem ofExpansion_exp (S : Space X Sig A) :
    ofExpansion {x | S.base x} (fun x => {σ | S.within x σ}) (fun p => S.cons p.1 p.2) (ansE S) = S :=
  rfl

theorem relative_iff_section (S : Space X Sig A) (M : X → Sig) :
    S.Relative M ↔ ∀ x, S.base x → (x, M x) ∈ expand {x | S.base x} fun x => {σ | S.within x σ} :=
  ⟨fun h x hb => ⟨hb, h x hb⟩, fun h x hb => (h x hb).2⟩

theorem field_eq_section (S : Space X Sig A) {M : X → Sig} (hM : S.Relative M) :
    S.field M = Field (restrict (exp S) fun p => p.2 = M p.1) (ansE S) := by
  ext a
  rw [Space.field_mem_iff]
  constructor
  · rintro ⟨x, hb, hc, rfl⟩
    exact ⟨(x, M x), ⟨⟨⟨hb, hM x hb⟩, hc⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨x, σ⟩, ⟨⟨⟨hb, -⟩, hc⟩, h⟩, rfl⟩
    simp only at h hb hc
    subst h
    exact ⟨x, hb, hc, rfl⟩

theorem possible_eq_expanded (S : Space X Sig A) :
    {a | S.Possible a} = Field (exp S) (ansE S) := by
  ext a
  constructor
  · rintro ⟨x, hb, σ, hw, hc, rfl⟩
    exact ⟨(x, σ), ⟨⟨hb, hw⟩, hc⟩, rfl⟩
  · rintro ⟨⟨x, σ⟩, ⟨⟨hb, hw⟩, hc⟩, rfl⟩
    exact ⟨x, hb, σ, hw, hc, rfl⟩

theorem global_restrictions_agree_not_invariant :
    (∀ σ σ' : Bool, Field (restrict (exp exDiffer) fun p => p.2 = σ) (ansE exDiffer) =
      Field (restrict (exp exDiffer) fun p => p.2 = σ') (ansE exDiffer)) ∧
    ¬ exDiffer.Invariant := by
  refine ⟨fun σ σ' => ?_, fixedInvariant_not_invariant.2⟩
  rw [← field_eq_section exDiffer (M := fun _ => σ) fun _ _ => trivial,
    ← field_eq_section exDiffer (M := fun _ => σ') fun _ _ => trivial]
  exact fixedInvariant_not_invariant.1 σ σ' (fun _ _ => trivial) (fun _ _ => trivial)

end Readings
/-! ## Supplied meanings -/

section Supply
variable {M B : Type}

/-- Each case paired with each meaning in play. -/
def Ex (Γ : Set M) (Ms : Set (M → B)) : Set (M × (M → B)) := expand Γ fun _ => Ms
/-- The answer under the paired meaning. -/
def Q (p : M × (M → B)) : B := p.2 p.1

theorem field_supply_eq {N : Type} (ev : N → M → B) (Γ : Set M) (Ms : Set N) {μ : N} (hμ : μ ∈ Ms) :
    Field (restrict (expand Γ fun _ => Ms) fun p => p.2 = μ) (fun p => ev p.2 p.1) = Field Γ (ev μ) := by
  let S : Space M N B := ofExpansion Γ (fun _ => Ms) (fun _ => True) fun p => ev p.2 p.1
  have h := field_eq_section S (M := fun _ => μ) fun _ _ => hμ
  ext b
  have hb := congrArg (b ∈ ·) h
  simpa [S, Space.field_mem_iff, exp, ansE, ofExpansion, restrict, Field] using hb.symm

theorem expanded_field_union (Γ : Set M) (Ms : Set (M → B)) :
    Field (Ex Γ Ms) Q = {b | ∃ μ ∈ Ms, b ∈ Field Γ μ} := by
  ext b
  constructor
  · rintro ⟨⟨x, μ⟩, ⟨hx, hμ⟩, rfl⟩
    exact ⟨μ, hμ, x, hx, rfl⟩
  · rintro ⟨μ, hμ, x, hx, rfl⟩
    exact ⟨(x, μ), ⟨hx, hμ⟩, rfl⟩

theorem old_fibre_not_restriction (Γ : Set M) (Ms : Set (M → B)) {q₁ q₂ : M → B}
    (h₁ : q₁ ∈ Ms) (h₂ : q₂ ∈ Ms) (hn : ¬ Field Γ q₂ ⊆ Field Γ q₁)
    (e : M × (M → B) → Prop) :
    Field (restrict (restrict (Ex Γ Ms) fun p => p.2 = q₁) e) Q ≠
      Field (restrict (Ex Γ Ms) fun p => p.2 = q₂) Q := by
  intro h
  apply hn
  have a : Field (restrict (Ex Γ Ms) fun p => p.2 = q₂) Q = _ := field_supply_eq id Γ Ms h₂
  have b : Field (restrict (Ex Γ Ms) fun p => p.2 = q₁) Q = _ := field_supply_eq id Γ Ms h₁
  exact (a.symm.trans h.symm).trans_subset ((restrict_field_sub _ _ _).trans b.subset)

end Supply

end Cascade.Answer.Readings.ExpandedSupply
