import Mathlib

/-!
# Joint defeating changes and positive certificates are edges and transversals of one hypergraph

Card eba3qr2p (B3-A08).  `OnlyOn`, `JointButFor` and `MinimalCause` are copied verbatim from
`B3A08.Contribution` (lab/rr15-a08 6507490, Contribution.lean, sha256 a6ccfc62…).  Fix `x ∈ Γ ∩ C`; for
`y ∈ Γ \ C` the difference set is `Δ x y = {i | x i ≠ y i}`.

* `jointButFor_iff`: `S` is a joint but-for set at `x` iff it contains some `Δ x y`.
* `minimalCause_iff`: minimal joint but-for sets are exactly the inclusion-minimal difference sets.
* `certifies_iff`: an observation set `T` certifies `C` at `x` (every admitted configuration with `x`'s
  `T`-reading is accepted) iff `T` meets every difference set.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.DifferenceHypergraph

variable {ι : Type} {X : ι → Type}

def OnlyOn (S : Set ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ∉ S → x j = x' j

def JointButFor (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyOn S x x' ∧ x' ∉ C

def MinimalCause (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  JointButFor Γ C S x ∧ ∀ S', S' ⊂ S → ¬ JointButFor Γ C S' x

/-- The difference set. -/
def Δ (x y : ∀ i, X i) : Set ι := {i | x i ≠ y i}

theorem onlyOn_iff (S : Set ι) (x y : ∀ i, X i) : OnlyOn S x y ↔ Δ x y ⊆ S := by
  constructor
  · intro h i hi; by_contra hn; exact hi (h i hn)
  · intro h j hj; by_contra hn; exact hj (h hn)

theorem jointButFor_iff {Γ C : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ Γ ∩ C) (S : Set ι) :
    JointButFor Γ C S x ↔ ∃ y ∈ Γ, y ∉ C ∧ Δ x y ⊆ S := by
  constructor
  · rintro ⟨-, -, y, hy, hS, hyC⟩; exact ⟨y, hy, hyC, (onlyOn_iff _ _ _).1 hS⟩
  · rintro ⟨y, hy, hyC, hS⟩; exact ⟨hx.1, hx.2, y, hy, (onlyOn_iff _ _ _).2 hS, hyC⟩

/-- **Minimal joint but-for sets are the inclusion-minimal difference sets.** -/
theorem minimalCause_iff {Γ C : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ Γ ∩ C) (S : Set ι) :
    MinimalCause Γ C S x ↔
      (∃ y ∈ Γ, y ∉ C ∧ Δ x y = S) ∧ ∀ y ∈ Γ, y ∉ C → ¬ Δ x y ⊂ S := by
  constructor
  · rintro ⟨hj, hmin⟩
    obtain ⟨y, hy, hyC, hS⟩ := (jointButFor_iff hx S).1 hj
    refine ⟨⟨y, hy, hyC, ?_⟩, fun y' hy' hy'C hss => hmin _ hss ((jointButFor_iff hx _).2
      ⟨y', hy', hy'C, le_rfl⟩)⟩
    by_contra hne
    exact hmin _ (lt_of_le_of_ne hS hne) ((jointButFor_iff hx _).2 ⟨y, hy, hyC, le_rfl⟩)
  · rintro ⟨⟨y, hy, hyC, hS⟩, hmin⟩
    refine ⟨(jointButFor_iff hx S).2 ⟨y, hy, hyC, hS.le⟩, fun S' hS' hj => ?_⟩
    obtain ⟨y', hy', hy'C, hsub⟩ := (jointButFor_iff hx S').1 hj
    exact hmin y' hy' hy'C (lt_of_le_of_lt hsub hS')

/-- `T` certifies `C` at `x`: every admitted configuration with the same readings on `T` is accepted. -/
def Certifies (Γ C : Set (∀ i, X i)) (T : Set ι) (x : ∀ i, X i) : Prop :=
  ∀ y ∈ Γ, (∀ i ∈ T, y i = x i) → y ∈ C

/-- **Positive certificates are transversals of the difference sets.** -/
theorem certifies_iff (Γ C : Set (∀ i, X i)) (T : Set ι) (x : ∀ i, X i) :
    Certifies Γ C T x ↔ ∀ y ∈ Γ, y ∉ C → (Δ x y ∩ T).Nonempty := by
  constructor
  · intro h y hy hyC
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    apply hyC (h y hy fun i hi => ?_)
    by_contra hne
    have : i ∈ Δ x y ∩ T := ⟨fun e => hne e.symm, hi⟩
    rw [hn] at this
    exact this
  · intro h y hy hyT
    by_contra hyC
    obtain ⟨i, hi, hiT⟩ := h y hy hyC
    exact hi (hyT i hiT).symm

end RR18.DifferenceHypergraph
