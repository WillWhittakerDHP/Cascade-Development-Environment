import Cascade.Supply
import Cascade.Answer.Readings

/-!
# RR-91, A2: B3-A07 expanded supply and Book I §8.1

Retrospective adjudication.  Nothing here is adopted or published.

B3-A07's `Critic.Ex Γ Ms = expand Γ (fun _ => Ms)` and `Critic.Q p = p.2.eval p.1` are stated over
the commission's `Pres`/`IQ` types (commit `889866c9…`, not importable here).  Only `IQ.eval` enters
`supply_as_restriction`, so we restate it with meanings as plain functions `M → B`; A07's theorem is
the same proof with `μ.eval` in place of `μ`.

* `supply_as_restriction'` — A07's theorem in this generality; proved from Book I's `restrict` and
  `expand` alone.
* `expanded_field_union` — the field of the whole expansion is the union of the supplied fields:
  §8.1's "union of its possible meanings" (`Cascade.Supply.missing_not_union`).
* `old_fibre_not_restriction` — in the expansion, the supplied field is still not a field of any
  restriction of the old meaning's fibre whenever `meaning_change_not_restriction`'s situation holds;
  `book_witness_embedded` instantiates it at the adopted witness.
* Further conjecture: `exp`, `ofExpansion`, `exp_ofExpansion`, `ofExpansion_exp`,
  `relative_iff_section`, `field_eq_section`, `possible_eq_expanded`, `fixed_eq_global` and
  `global_restrictions_agree_not_invariant`.
-/

set_option autoImplicit false

namespace RR91.A2
open Cascade.Answer Cascade.Family

section Supply
variable {M B : Type}

/-- A07's expanded family, meanings as functions. -/
def Ex (Γ : Set M) (Ms : Set (M → B)) : Set (M × (M → B)) := expand Γ fun _ => Ms
/-- A07's single question: the answer under the paired meaning. -/
def Q (p : M × (M → B)) : B := p.2 p.1

/-- **A07's `supply_as_restriction`, for meanings as functions.** -/
theorem supply_as_restriction' (Γ : Set M) (Ms : Set (M → B)) {μ : M → B} (hμ : μ ∈ Ms) :
    Field (restrict (Ex Γ Ms) fun p => p.2 = μ) Q = Field Γ μ := by
  ext s
  constructor
  · rintro ⟨⟨x, ν⟩, ⟨⟨hx, -⟩, h⟩, rfl⟩
    simp only at h
    subst h
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, μ), ⟨⟨hx, hμ⟩, rfl⟩, rfl⟩

/-- **The whole expanded field is the union of the supplied fields.** -/
theorem expanded_field_union (Γ : Set M) (Ms : Set (M → B)) :
    Field (Ex Γ Ms) Q = {b | ∃ μ ∈ Ms, b ∈ Field Γ μ} := by
  ext b
  constructor
  · rintro ⟨⟨x, μ⟩, ⟨hx, hμ⟩, rfl⟩
    exact ⟨μ, hμ, x, hx, rfl⟩
  · rintro ⟨μ, hμ, x, hx, rfl⟩
    exact ⟨(x, μ), ⟨hx, hμ⟩, rfl⟩

/-- Every supplied field is a subfield of the expanded field: the sense in which A07 makes supply a
restriction (relative to the union, not to the old meaning). -/
theorem supplied_sub_expanded (Γ : Set M) (Ms : Set (M → B)) {μ : M → B} (hμ : μ ∈ Ms) :
    Field Γ μ ⊆ Field (Ex Γ Ms) Q := by
  rw [← supply_as_restriction' Γ Ms hμ]
  exact restrict_field_sub _ _ _

/-- **In the expansion, meaning change is still not a restriction of the old meaning's fibre.**
If `Field Γ q₂ ⊄ Field Γ q₁` (the adopted §8.1 situation), no restriction of the `q₁`-fibre of the
expansion has the supplied field. -/
theorem old_fibre_not_restriction (Γ : Set M) (Ms : Set (M → B)) {q₁ q₂ : M → B}
    (h₁ : q₁ ∈ Ms) (h₂ : q₂ ∈ Ms) (hn : ¬ Field Γ q₂ ⊆ Field Γ q₁)
    (e : M × (M → B) → Prop) :
    Field (restrict (restrict (Ex Γ Ms) fun p => p.2 = q₁) e) Q ≠
      Field (restrict (Ex Γ Ms) fun p => p.2 = q₂) Q := by
  intro h
  apply hn
  rw [← supply_as_restriction' Γ Ms h₂, ← h, ← supply_as_restriction' Γ Ms h₁]
  exact restrict_field_sub _ _ _

/-- The adopted witness of `Cascade.Supply.meaning_change_not_restriction`, carried into the
expansion: both meanings are restrictions of one family, and neither restricts the other. -/
theorem book_witness_embedded :
    let q₁ : Unit → Bool := fun _ => true
    let q₂ : Unit → Bool := fun _ => false
    let E := Ex (Set.univ : Set Unit) {q₁, q₂}
    Field (restrict E fun p => p.2 = q₂) Q = {false} ∧
      Field (restrict E fun p => p.2 = q₁) Q = {true} ∧
      Field E Q = {true, false} ∧
      ∀ e, Field (restrict (restrict E fun p => p.2 = q₁) e) Q ≠
        Field (restrict E fun p => p.2 = q₂) Q := by
  intro q₁ q₂ E
  have h1 : q₁ ∈ ({q₁, q₂} : Set (Unit → Bool)) := Or.inl rfl
  have h2 : q₂ ∈ ({q₁, q₂} : Set (Unit → Bool)) := Or.inr rfl
  have f1 : Field (Set.univ : Set Unit) q₁ = {true} := by
    ext b; simp [Field, q₁]
  have f2 : Field (Set.univ : Set Unit) q₂ = {false} := by
    ext b; simp [Field, q₂]
  refine ⟨by rw [supply_as_restriction' _ _ h2, f2], by rw [supply_as_restriction' _ _ h1, f1], ?_, ?_⟩
  · rw [expanded_field_union]
    ext b
    constructor
    · rintro ⟨μ, hμ, hb⟩
      rcases hμ with rfl | rfl
      · rw [f1] at hb; rw [hb]; exact Or.inl rfl
      · rw [f2] at hb; rw [hb]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨q₁, h1, by rw [f1]; rfl⟩
      · exact ⟨q₂, h2, by rw [f2]; rfl⟩
  · intro e
    refine old_fibre_not_restriction _ _ h1 h2 ?_ e
    rw [f1, f2]
    intro h
    have := h rfl
    simp at this

end Supply

/-! ## Further conjecture: a reading space as an expansion -/

section Readings
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- A reading space presented in Book I terms: expand the stratum by the contract, then accept the
constraints. -/
def exp (S : Space X Sig A) : Set (X × Sig) :=
  restrict (expand {x | S.base x} fun x => {σ | S.within x σ}) fun p => S.cons p.1 p.2

/-- The answer on the expansion. -/
def ansE (S : Space X Sig A) (p : X × Sig) : A := S.ans p.1 p.2

/-- Conversely, Book I data — a base family, a member-dependent interpretation set, a premise on
the expansion and a question on it — is a reading space. -/
def ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    Space X Sig A where
  base := fun x => x ∈ Γ
  within := fun x σ => σ ∈ I x
  cons := fun x σ => c (x, σ)
  ans := fun x σ => q (x, σ)

/-- The two presentations are inverse (one direction). -/
theorem exp_ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    exp (ofExpansion Γ I c q) = restrict (expand Γ I) c ∧
      ansE (ofExpansion Γ I c q) = q := ⟨rfl, rfl⟩

/-- The two presentations are inverse (other direction). -/
theorem ofExpansion_exp (S : Space X Sig A) :
    ofExpansion {x | S.base x} (fun x => {σ | S.within x σ}) (fun p => S.cons p.1 p.2) (ansE S) = S :=
  rfl

/-- **Relative readings are exactly the sections of the expansion over the stratum.** -/
theorem relative_iff_section (S : Space X Sig A) (M : X → Sig) :
    S.Relative M ↔ ∀ x, S.base x → (x, M x) ∈ expand {x | S.base x} fun x => {σ | S.within x σ} :=
  ⟨fun h x hb => ⟨hb, h x hb⟩, fun h x hb => (h x hb).2⟩

/-- **A relative reading's field is the field of the expansion cut to its graph.**  Relativity is
needed: a non-relative reading's field may use members where it leaves the contract
(`selfFaithful_unsound`), and the expansion never contains those. -/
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

/-- **The possible answers are the field of the whole expansion** — the "union of possible
meanings" of §8.1. -/
theorem possible_eq_expanded (S : Space X Sig A) :
    {a | S.Possible a} = Field (exp S) (ansE S) := by
  ext a
  constructor
  · rintro ⟨x, hb, σ, hw, hc, rfl⟩
    exact ⟨(x, σ), ⟨⟨hb, hw⟩, hc⟩, rfl⟩
  · rintro ⟨⟨x, σ⟩, ⟨⟨hb, hw⟩, hc⟩, rfl⟩
    exact ⟨x, hb, σ, hw, hc, rfl⟩

/-- **A07-style supply (one meaning selected globally) is a family-fixed reading.** -/
theorem fixed_eq_global (S : Space X Sig A) {σ : Sig} (hσ : S.Fixed σ) :
    S.field (fun _ => σ) = Field (restrict (exp S) fun p => p.2 = σ) (ansE S) :=
  field_eq_section S (M := fun _ => σ) hσ

/-- **Obstruction to the literal conjecture.**  On the adopted `exDiffer`, every A07-style global
selection gives one field, while completion-relative readings (sections) do not. -/
theorem global_restrictions_agree_not_invariant :
    (∀ σ σ' : Bool, Field (restrict (exp exDiffer) fun p => p.2 = σ) (ansE exDiffer) =
      Field (restrict (exp exDiffer) fun p => p.2 = σ') (ansE exDiffer)) ∧
    ¬ exDiffer.Invariant := by
  refine ⟨fun σ σ' => ?_, fixedInvariant_not_invariant.2⟩
  rw [← fixed_eq_global exDiffer (fun _ _ => trivial), ← fixed_eq_global exDiffer (fun _ _ => trivial)]
  exact fixedInvariant_not_invariant.1 σ σ' (fun _ _ => trivial) (fun _ _ => trivial)

end Readings
end RR91.A2
