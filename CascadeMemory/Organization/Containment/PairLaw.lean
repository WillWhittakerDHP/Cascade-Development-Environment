import CascadeMemory.Organization.Containment.Union

/-!
# Union containment under the pair-identity law, and co-occurrence of answers

* `PairLaw F`: two distinct members shared by two wholes identify them.
* With inherited membership (fibres faithful to the order), a name lying strictly below another has
  at most one member (`subsingleton_of_law`), so if it is not a least name the order decides whether a union covers it
  (`law_cover`): the gap between possible and forced closes at such names. For a least name it can stay open
  (`Counterexamples.LeastGap`).
* The four-name order `C < P` (A, B isolated): `C ⊆ A ∪ B` is possible and not forced without the
  law, excluded with it, and the law is still satisfiable faithfully.
* Co-occurrence: in the same order, `A ⊆ C ∪ B` is possible and `A ⊆ P ∪ B` is not forced, but the first entails the
  second over all faithful realizations (`phi_entails_psi`), and not conversely (`psi_not_entails_phi`).
-/

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

/-- Pair-identity law: two distinct members shared by two wholes identify the wholes. -/
def PairLaw {U : Type u} (F : G → Set U) : Prop :=
  ∀ (g h : G) (a b : U), a ≠ b → a ∈ F g → b ∈ F g → a ∈ F h → b ∈ F h → g = h

theorem subsingleton_of_law {U : Type u} {F : G → Set U} (hF : Faithful F) (hL : PairLaw F)
    {g p : G} (hgp : g ≤ p) (hne : g ≠ p) : (F g).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hsub := (hF g p).1 hgp
  exact hne (hL g p a b hab ha hb (hsub ha) (hsub hb))

theorem law_cover {U : Type u} {F : G → Set U} (hF : Faithful F) (hL : PairLaw F)
    {g p : G} (hgp : g ≤ p) (hne : g ≠ p) {R : Set G} (hcov : F g ⊆ unionF F R) :
    (∃ r ∈ R, g ≤ r) ∨ ∀ h, g ≤ h := by
  by_cases hem : (F g).Nonempty
  · obtain ⟨a, ha⟩ := hem
    obtain ⟨r, hr, har⟩ := mem_unionF.1 (hcov ha)
    left
    refine ⟨r, hr, (hF g r).2 ?_⟩
    intro b hb
    rw [subsingleton_of_law hF hL hgp hne hb ha]
    exact har
  · right
    intro h
    refine (hF g h).2 ?_
    intro x hx
    exact absurd ⟨x, hx⟩ hem

/-! ## The four-name order -/

inductive Examples.FourNames | A | B | C | P
  deriving DecidableEq

namespace Examples.FourNames

instance : Fintype FourNames := ⟨{A, B, C, P}, by intro x; cases x <;> simp⟩

def le' : FourNames → FourNames → Bool
  | C, P => true
  | x, y => decide (x = y)

instance : PartialOrder FourNames where
  le x y := le' x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance : DecidableRel (α := FourNames) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le' x y = true))

theorem le_iff (x y : FourNames) : x ≤ y ↔ le' x y = «true» := Iff.rfl

theorem C_lt_P : C ≤ P ∧ C ≠ P := ⟨rfl, by decide⟩

theorem cover_possible :
    ∃ (U : Type) (F : FourNames → Set U), Faithful F ∧ unionF F {C} ⊆ unionF F {A, B} := by
  rw [possible_iff]
  intro v hv
  have hA : A ≤ v := hv (by simp)
  have hB : B ≤ v := hv (by simp)
  cases v <;> simp_all [le_iff, le']

theorem cover_not_forced :
    ¬ ∀ (U : Type) (F : FourNames → Set U), Faithful F → unionF F {C} ⊆ unionF F {A, B} := by
  rw [forced_iff]
  intro h
  obtain ⟨r, hr, hcr⟩ := h C (by simp)
  simp at hr
  rcases hr with rfl | rfl <;> exact absurd hcr (by decide)

theorem cover_excluded_by_law (U : Type) (F : FourNames → Set U) (hF : Faithful F) (hL : PairLaw F) :
    ¬ unionF F {C} ⊆ unionF F {A, B} := by
  intro h
  have hcov : F C ⊆ unionF F {A, B} := fun x hx => h (mem_unionF.2 ⟨C, rfl, hx⟩)
  rcases law_cover hF hL C_lt_P.1 C_lt_P.2 hcov with ⟨r, hr, hcr⟩ | hbot
  · simp at hr
    rcases hr with rfl | rfl <;> exact absurd hcr (by decide)
  · exact absurd (hbot A) (by decide)

/-- A lawful faithful realization: `C` a singleton inside `P`, `A`, `B` disjoint from `P` and each other. -/
def lawFib : FourNames → Finset (Fin 4)
  | A => {0}
  | B => {1}
  | C => {2}
  | P => {2, 3}

theorem lawFib_faithful : Faithful (fun g => (lawFib g : Set (Fin 4))) := by
  intro g h
  rw [Finset.coe_subset, le_iff]
  revert g h
  decide

theorem lawFib_law : PairLaw (fun g => (lawFib g : Set (Fin 4))) := by
  intro g h a b
  simp only [Finset.mem_coe]
  revert g h a b
  decide

/-! ## Co-occurrence of two inclusions -/

theorem phi_possible :
    ∃ (U : Type) (F : FourNames → Set U), Faithful F ∧ unionF F {A} ⊆ unionF F {C, B} := by
  rw [possible_iff]
  intro v hv
  have hC : C ≤ v := hv (by simp)
  have hB : B ≤ v := hv (by simp)
  cases v <;> simp_all [le_iff, le']

theorem psi_not_forced :
    ¬ ∀ (U : Type) (F : FourNames → Set U), Faithful F → unionF F {A} ⊆ unionF F {P, B} := by
  rw [forced_iff]
  intro h
  obtain ⟨r, hr, har⟩ := h A (by simp)
  simp at hr
  rcases hr with rfl | rfl <;> exact absurd har (by decide)

theorem phi_entails_psi (U : Type) (F : FourNames → Set U) (hF : Faithful F)
    (hφ : unionF F {A} ⊆ unionF F {C, B}) : unionF F {A} ⊆ unionF F {P, B} := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := mem_unionF.1 (hφ hx)
  simp at hg
  rcases hg with rfl | rfl
  · exact mem_unionF.2 ⟨P, by simp, (hF C P).1 C_lt_P.1 hxg⟩
  · exact mem_unionF.2 ⟨B, by simp, hxg⟩

end Examples.FourNames

end Cascade.Organization.Containment
