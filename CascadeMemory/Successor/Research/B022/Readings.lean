import Mathlib.Data.Set.Insert

/-!
# Pooling admitted readings: what the form of a conclusion decides

Evidence under an open reading (correspondence, anchoring, interpretation) is a family of slices
`J r`, one per admitted reading `r ∈ A`.  A per-case conclusion holds of the pooled evidence iff it
holds of every slice; a pairwise conclusion holds of the pool iff it holds across every *pair* of
slices (so pooling loses the correlation that pairs cases within one reading); a nonemptiness
conclusion does not pass from the pool to the slices.  Violation of a fixed permitted set combines a
per-case part with a nonemptiness part.
-/

namespace CascadeResearch.Wholes

variable {R S : Type}

/-- The pooled evidence. -/
def pool (A : Set R) (J : R → Set S) : Set S := {x | ∃ r ∈ A, x ∈ J r}

theorem unary_pool_iff (A : Set R) (J : R → Set S) (φ : S → Prop) :
    (∀ x ∈ pool A J, φ x) ↔ ∀ r ∈ A, ∀ x ∈ J r, φ x := by
  constructor
  · intro h r hr x hx; exact h x ⟨r, hr, hx⟩
  · rintro h x ⟨r, hr, hx⟩; exact h r hr x hx

theorem pairwise_pool_iff (A : Set R) (J : R → Set S) (ψ : S → S → Prop) :
    (∀ x ∈ pool A J, ∀ y ∈ pool A J, ψ x y) ↔
      ∀ r ∈ A, ∀ t ∈ A, ∀ x ∈ J r, ∀ y ∈ J t, ψ x y := by
  constructor
  · intro h r hr t ht x hx y hy; exact h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩
  · rintro h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩; exact h r hr t ht x hx y hy

/-- A violation of the permitted set `C`: nonempty evidence, none of it permitted. -/
def Violates (J C : Set S) : Prop := J.Nonempty ∧ ∀ x ∈ J, x ∉ C

/-- **Robust violation for a fixed permitted set.** Every admitted reading yields a violation iff
every admitted slice is nonempty and the pooled evidence avoids `C`. -/
theorem robust_violation_iff (A : Set R) (J : R → Set S) (C : Set S) :
    (∀ r ∈ A, Violates (J r) C) ↔ (∀ r ∈ A, (J r).Nonempty) ∧ ∀ x ∈ pool A J, x ∉ C := by
  rw [unary_pool_iff]
  constructor
  · intro h; exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  · rintro ⟨h1, h2⟩ r hr; exact ⟨h1 r hr, h2 r hr⟩

theorem pool_violates_of_robust {A : Set R} {J : R → Set S} {C : Set S} (hA : A.Nonempty)
    (h : ∀ r ∈ A, Violates (J r) C) : Violates (pool A J) C := by
  obtain ⟨r, hr⟩ := hA
  obtain ⟨x, hx⟩ := (h r hr).1
  exact ⟨⟨x, r, hr, hx⟩, ((robust_violation_iff A J C).1 h).2⟩

/-- The pool's violation passes to every nonempty admitted slice. -/
theorem slice_violates_of_pool {A : Set R} {J : R → Set S} {C : Set S}
    (h : Violates (pool A J) C) {r : R} (hr : r ∈ A) (hne : (J r).Nonempty) :
    Violates (J r) C :=
  ⟨hne, fun x hx => h.2 x ⟨r, hr, hx⟩⟩

/-- An admitted reading under which the evidence is empty blocks robustness although the pool
violates. -/
theorem empty_slice_blocks :
    let J : Bool → Set Bool := fun r => if r then {true} else ∅
    Violates (pool Set.univ J) {false} ∧ ¬ ∀ r ∈ (Set.univ : Set Bool), Violates (J r) {false} := by
  intro J
  refine ⟨⟨⟨true, true, trivial, rfl⟩, ?_⟩, fun h => ?_⟩
  · rintro x ⟨r, -, hx⟩
    cases r
    · exact absurd hx (Set.notMem_empty x)
    · rw [Set.mem_singleton_iff.1 hx]; simp
  · obtain ⟨x, hx⟩ := (h false trivial).1
    exact absurd hx (Set.notMem_empty x)

/-- When the permitted set varies with the reading, robustness is not a property of the pool:
the same evidence violates under one reading and conforms under another. -/
theorem varying_permitted_not_pooled :
    let J : Bool → Set Bool := fun _ => {true}
    let C : Bool → Set Bool := fun r => if r then {false} else {true}
    Violates (J true) (C true) ∧ ¬ Violates (J false) (C false) := by
  intro J C
  refine ⟨⟨⟨true, rfl⟩, fun x hx => ?_⟩, fun h => ?_⟩
  · rw [Set.mem_singleton_iff.1 hx]; simp [C]
  · exact h.2 true rfl (by simp [C, Set.mem_singleton_iff])

end CascadeResearch.Wholes
