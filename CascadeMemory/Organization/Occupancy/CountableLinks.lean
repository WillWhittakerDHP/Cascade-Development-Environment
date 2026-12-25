import CascadeMemory.Inquiry.DisturbingTests.CountableCourses
import CascadeMemory.Organization.Occupancy.LosingLinks

/-!
# Infinitely many tests of an unknown organization

With finitely many states there are only countably many organizations with links in effect in them, beside a bearer.  So
for any set of tests, also an infinite one, and a thing that may go anywhere, a downward-closed issue is settled
lastingly by some strategy for each organization exactly when one infinite sequence of tests settles it lastingly for
every organization from some stage on (`lasting_course_iff`).  With finitely many tests and bearers one list does it for
all (`lasting_fixed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.LosingLinks

open FinHigraph Inquiry.DisturbingTests.AdaptivePlans Inquiry.DisturbingTests.AdaptivePlans.Model
open _root_.Inquiry.Resolution (Issue)

variable {I ε : Type}

instance {n : ℕ} : Countable (FinHigraph n) :=
  Function.Injective.countable (f := fun H : FinHigraph n => (H.sub, H.comp, H.edge)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
instance : Countable Org :=
  Function.Injective.countable (f := fun O : Org => (⟨O.n, O.H, O.μ⟩ : Σ n, FinHigraph n × (Fin n → List ℕ))) fun ⟨_,
    _, _⟩ ⟨_, _, _⟩ h => by
    cases h; rfl
instance {I : Type} [Finite I] : Countable (Links I) :=
  Function.Injective.countable (f := fun l : Links I =>
    (⟨l.org, l.on⟩ : Σ O : Org, I → Set (Fin O.n × Fin O.n))) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem lasting_course_iff [Finite I] [Nonempty ε] (M : Model (Links I × ℕ) ε Prop)
    {F : Set (Links I × ℕ)} (hF : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    {J : Issue (Links I × ℕ)} (hJ : ∀ s t : Set _, t ⊆ s → s ∈ J → t ∈ J) :
    (∀ x ∈ F, ∃ t, M.presentCell F t x ∈ lasting M.effect J) ↔ ∃ s : ℕ → ε, ∀ x ∈ F, ∃ k, ∀ m ≥ k,
      M.presentCell F (preset (List.ofFn fun i : Fin m => s i)) x ∈ lasting M.effect J :=
  exists_course_iff (Set.to_countable F) hF (lasting_down hJ) preserved_lasting

end Cascade.Organization.Occupancy.LosingLinks
