import Mathlib.Data.Set.Image
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Common
import Research.WindowGluing

/-!
# The least local-conjunction superset is the greatest family with the same local projections

Copy of `Research/Organized/LocalHull.lean` at exp:3b4f40628651b0b8d5038f1ba2b40792215af987
(card am6vc59s), unchanged except the import line (`import Mathlib` replaced by narrow imports, as
the umbrella module is not built on this foundation).  Imported only by the B056 bridge
`Research/DutyAssignment/Bridges.lean`.

Card bb76fpct (B3-A08).  Complete assignments `x : ∀ i, X i`; windows `u j : Set ι` indexed by any type
`J` (overlapping, noncovering, any number).  `H D = {x | ∀ j, ∃ d ∈ D, x and d agree on u j}`.

* `subset_hull`, `proj_hull`: `D ⊆ H D` and the projection of `H D` to each window equals that of `D`.
* `hull_greatest`: every family whose window projections lie inside those of `D` lies in `H D`.
* `hull_localConj`, `hull_least`: `H D` is a conjunction of window-local predicates, and every such
  conjunction containing `D` contains `H D`.
* `relLocal_iff`: `C` has a window-local conjunctive presentation on `Γ` iff `Γ ∩ H (C ∩ Γ) = C ∩ Γ`.
* `Example.*`: on `{0,1}³` with `D = {x₀ = x₂}` and windows `{0,1}`, `{1,2}`, `H D` is everything.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.LocalHull

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Agreement on a set of coordinates. -/
def AgreeOn (s : Set ι) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i


/-- The hull. -/
def H (D : Set (∀ i, X i)) : Set (∀ i, X i) := {x | ∀ j, ∃ d ∈ D, AgreeOn (u j) x d}

/-- A predicate reads only the window `s`. -/
def ReadsOnly (s : Set ι) (P : (∀ i, X i) → Prop) : Prop := ∀ x y, AgreeOn s x y → (P x ↔ P y)

/-- A conjunction of window-local predicates. -/
def LocalConj (E : Set (∀ i, X i)) : Prop :=
  ∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x, x ∈ E ↔ ∀ j, P j x

theorem proj_eq_iff (s : Set ι) (x y : ∀ i, X i) : Research.WindowGluing.res s x = Research.WindowGluing.res s y ↔ AgreeOn s x y := by
  constructor
  · intro h i hi; exact congrFun h ⟨i, hi⟩
  · intro h; funext i; exact h i i.2

theorem subset_hull (D : Set (∀ i, X i)) : D ⊆ H u D := fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

/-- **Same window projections.** -/
theorem proj_hull (D : Set (∀ i, X i)) (j : J) : Research.WindowGluing.res (u j) '' H u D = Research.WindowGluing.res (u j) '' D := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, hxd⟩ := hx j
    exact ⟨d, hd, ((proj_eq_iff _ _ _).2 hxd).symm⟩
  · exact Set.image_mono (subset_hull u D)

/-- **Greatest**: any family with window projections inside those of `D` lies in `H D`. -/
theorem hull_greatest (D E : Set (∀ i, X i)) (hE : ∀ j, Research.WindowGluing.res (u j) '' E ⊆ Research.WindowGluing.res (u j) '' D) :
    E ⊆ H u D := by
  intro x hx j
  obtain ⟨d, hd, e⟩ := hE j ⟨x, hx, rfl⟩
  exact ⟨d, hd, (proj_eq_iff _ _ _).1 e.symm⟩

theorem hull_localConj (D : Set (∀ i, X i)) : LocalConj u (H u D) := by
  refine ⟨fun j x => ∃ d ∈ D, AgreeOn (u j) x d, ?_, fun x => Iff.rfl⟩
  intro j x y hxy
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).symm.trans (h i hi)⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).trans (h i hi)⟩

/-- **Least**: every window-local conjunction containing `D` contains `H D`. -/
theorem hull_least (D E : Set (∀ i, X i)) (hE : LocalConj u E) (hDE : D ⊆ E) : H u D ⊆ E := by
  obtain ⟨P, hP, hEq⟩ := hE
  intro x hx
  refine (hEq x).2 fun j => ?_
  obtain ⟨d, hd, hxd⟩ := hx j
  exact (hP j x d hxd).2 ((hEq d).1 (hDE hd) j)

/-- **Relative presentation test.** -/
theorem relLocal_iff (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Γ ∩ H u (C ∩ Γ) = C ∩ Γ := by
  constructor
  · rintro ⟨P, hP, hC⟩
    apply Set.Subset.antisymm
    · rintro x ⟨hxΓ, hx⟩
      refine ⟨(hC x hxΓ).2 fun j => ?_, hxΓ⟩
      obtain ⟨d, ⟨hdC, hdΓ⟩, hxd⟩ := hx j
      exact (hP j x d hxd).2 ((hC d hdΓ).1 hdC j)
    · rintro x ⟨hxC, hxΓ⟩
      exact ⟨hxΓ, subset_hull u _ ⟨hxC, hxΓ⟩⟩
  · intro h
    obtain ⟨P, hP, hEq⟩ := hull_localConj u (C ∩ Γ)
    refine ⟨P, hP, fun x hxΓ => ⟨fun hxC => (hEq x).1 (subset_hull u _ ⟨hxC, hxΓ⟩), fun hx => ?_⟩⟩
    have : x ∈ Γ ∩ H u (C ∩ Γ) := ⟨hxΓ, (hEq x).2 hx⟩
    rw [h] at this
    exact this.1

namespace Example

abbrev Cfg := Fin 3 → Bool

def D : Set Cfg := {x | x 0 = x 2}

def win : Bool → Set (Fin 3)
  | false => {0, 1}
  | true => {1, 2}

/-- **The hull is the whole cube**, though `D` is not. -/
theorem hull_univ : H win D = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  intro j
  cases j
  · refine ⟨![x 0, x 1, x 0], rfl, ?_⟩
    intro i hi
    simp only [win, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨![x 2, x 1, x 2], rfl, ?_⟩
    intro i hi
    simp only [win, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

theorem D_ne_univ : D ≠ Set.univ := by
  intro h
  have : (![true, false, false] : Cfg) ∈ D := h ▸ Set.mem_univ _
  simp [D] at this

/-- The window projections of `D` and of the whole cube coincide: the local data have a joint
realization (`D`) but do not determine it. -/
theorem same_projections (j : Bool) : Research.WindowGluing.res (win j) '' D = Research.WindowGluing.res (win j) '' (Set.univ : Set Cfg) := by
  rw [← hull_univ, proj_hull]

end Example

end RR18.LocalHull
