import CascadeMemory.Withdrawal.Partners.BoundaryEdits

/-!
# Interfaces for given partners and constraints

When there is at least one answer, an interface is adequate exactly when the composition, with `none` for the
inadmissible pairs, factors through it (`adequate_iff_run`).  Adequacy is amalgamation over the interface, factoring of
the question through it, and that parts with one interface value have partners together (`adequate_iff_amalg`); the last
does not follow from the others (`amalg_not_adequate`).

Against the partners in a class `P`, the field depends on the evidence only through its image exactly when parts with
one interface value have the same answers against each partner as a whole (`field_class_iff`).  This does not make them
agree against its points (`class_needs_less`).

When the constraint may vary too, two evidence sets have the same fields exactly when they meet the same tests that the
partners cut under each constraint (`field_eq_iff_same`).  By `Cascade.FutureTests.Calculus.same_imp_iff`, a saved
family of tests suffices for all evidence exactly when it covers these.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

open Assembly (PreSurgery Amalg)
open FutureTests.Calculus (Same)

section Adequacy

variable {X Y A T : Type*} {Γ : X → Y → Prop} {q : X → Y → A} {τ : X → T}

open Classical in
theorem adequate_iff_run [Nonempty A] :
    Adequate Γ q τ ↔ ∃ run : T → Y → Option A, ∀ x y, run (τ x) y = if Γ x y then some (q x y) else none := by
  constructor
  · rintro ⟨C, g, hC, hg⟩
    refine ⟨fun t y => if C t y then some (g t y) else none, fun x y => ?_⟩
    by_cases h : Γ x y
    · simp [h, (hC x y).1 h, hg x y h]
    · simp [h, mt (hC x y).2 h]
  · rintro ⟨run, h⟩
    refine ⟨fun t y => (run t y).isSome, fun t y => (run t y).getD (Classical.arbitrary A),
      fun x y => ?_, fun x y hΓ => ?_⟩
    · by_cases hΓ : Γ x y <;> simp [h, hΓ]
    · simp [h, hΓ]

theorem field_class_iff (P : Set (Set Y)) :
    (∀ E E', τ '' E = τ '' E' → ∀ R ∈ P, field Γ q E R = field Γ q E' R) ↔
      ∀ x x', τ x = τ x' → ∀ R ∈ P, field Γ q {x} R = field Γ q {x'} R := by
  constructor
  · exact fun h x x' e => h {x} {x'} (by simp [e])
  · intro h
    have key : ∀ E E', τ '' E = τ '' E' → ∀ R ∈ P, field Γ q E R ⊆ field Γ q E' R := by
      rintro E E' e R hR a ⟨x, hx, hy⟩
      obtain ⟨x', hx', e'⟩ : τ x ∈ τ '' E' := e ▸ ⟨x, hx, rfl⟩
      obtain ⟨_, rfl, hy'⟩ : a ∈ field Γ q {x'} R := h x x' e'.symm R hR ▸ ⟨x, rfl, hy⟩
      exact ⟨_, hx', hy'⟩
    exact fun E E' e R hR => (key E E' e R hR).antisymm (key E' E e.symm R hR)

theorem class_needs_less :
    let Γ : Bool → Bool → Prop := fun _ _ => True
    field Γ xor {false} Set.univ = field Γ xor {true} Set.univ ∧
      ∀ y, field Γ xor {false} {y} ≠ field Γ xor {true} {y} := by
  simp [field, Set.ext_iff]

/-- The answers against the partners in `P` under each constraint in `𝒢`, as tests on the left parts. -/
def fieldTests (𝒢 : Set (X → Y → Prop)) (q : X → Y → A) (P : Set (Set Y)) : Set (Set X) :=
  {S | ∃ Γ ∈ 𝒢, ∃ R ∈ P, ∃ a, S = Test Γ q R a}

theorem field_eq_iff_same (𝒢 : Set (X → Y → Prop)) (q : X → Y → A) (P : Set (Set Y)) (E E' : Set X) :
    (∀ Γ ∈ 𝒢, ∀ R ∈ P, field Γ q E R = field Γ q E' R) ↔ Same (fieldTests 𝒢 q P) E E' := by
  constructor
  · rintro h _ ⟨Γ, hΓ, R, hR, a, rfl⟩
    exact Set.ext_iff.1 (h Γ hΓ R hR) a
  · exact fun h Γ hΓ R hR => Set.ext fun a => h _ ⟨Γ, hΓ, R, hR, a, rfl⟩

end Adequacy

section Amalgamation

variable {X Y A T : Type}

/-- The admissible pairs, cut at the interface: the right part of `(x, y)` is `y` with the interface value of `x`. -/
def cutAt (Γ : X → Y → Prop) (τ : X → T) : PreSurgery {p : X × Y | Γ p.1 p.2} X (T × Y) T where
  ins := Prod.fst
  out p := (τ p.1, p.2)
  ι := τ
  κ := Prod.fst
  compat _ _ := rfl

theorem adequate_iff_amalg {Γ : X → Y → Prop} {q : X → Y → A} {τ : X → T} :
    Adequate Γ q τ ↔ Amalg (cutAt Γ τ) ∧ (∃ g : T → Y → A, ∀ x y, Γ x y → q x y = g (τ x) y) ∧
      ∀ x x', τ x = τ x' → (∃ y, Γ x y) → ∃ y, Γ x' y := by
  constructor
  · rintro ⟨C, g, hC, hg⟩
    refine ⟨?_, ⟨g, hg⟩, fun x x' e ⟨y, h⟩ => ⟨y, (hC x' y).2 (e ▸ (hC x y).1 h)⟩⟩
    rintro ⟨x, y⟩ - ⟨x', y'⟩ h' (e : τ x = τ x')
    exact ⟨(x, y'), (hC x y').2 (e ▸ (hC x' y').1 h'), rfl, congrArg (·, y') e⟩
  · rintro ⟨h, ⟨g, hg⟩, hp⟩
    refine ⟨fun t y => ∃ x, τ x = t ∧ Γ x y, g, fun x y => ⟨fun h => ⟨x, rfl, h⟩, ?_⟩, hg⟩
    rintro ⟨x', e, h'⟩
    obtain ⟨y₀, h₀⟩ := hp x' x e ⟨y, h'⟩
    obtain ⟨⟨_, _⟩, hm, rfl, e'⟩ := h (x, y₀) h₀ (x', y) h' e.symm
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e'
    exact hm

theorem amalg_not_adequate :
    let Γ : Bool → Unit → Prop := fun x _ => x = true
    Amalg (cutAt Γ fun _ => ()) ∧ ¬ Adequate Γ (fun _ _ => ()) fun _ => () := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_, _⟩ rfl ⟨_, _⟩ rfl _
    exact ⟨_, rfl, rfl, rfl⟩
  · simpa using ((adequate_iff.1 h) true false rfl).1 ()

end Amalgamation

end Cascade.Withdrawal.Partners
