import Mathlib.Data.Set.Image
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Common
import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# The least local-conjunction superset is the greatest family with the same local projections

Complete assignments `x : ∀ i, X i`; windows `u j : Set ι` indexed by any type
`J` (overlapping, noncovering, any number).  `H D = {x | ∀ j, ∃ d ∈ D, x and d agree on u j}`.

* `subset_hull`, `proj_hull`: `D ⊆ H D` and the projection of `H D` to each window equals that of `D`.
* `hull_greatest`: every family whose window projections lie inside those of `D` lies in `H D`.
* `hull_localConj`, `hull_least`: `H D` is a conjunction of window-local predicates, and every such
  conjunction containing `D` contains `H D`.
* `hull_mono`, `hull_idem`: with `subset_hull`, `H` is a closure operator.  More or larger windows give a smaller hull
  (`hull_anti`), and `H D = D` if some window is everything (`hull_eq_of_univ`).
* `field_hull_eq`: a question that reads only one window has the same answers over `H D` as over `D`.
* `relLocal_iff`: `C` has a window-local conjunctive presentation on `Γ` iff `Γ ∩ H (C ∩ Γ) = C ∩ Γ`.
* `Examples.OverlappingWindows.*`: on `{0,1}³` with `D = {x₀ = x₂}` and windows `{0,1}`, `{1,2}`, `H D` is everything
  and `D` is not, though by `proj_hull` they have the same window projections.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Agreement on a set of coordinates. -/
def AgreeOn (s : Set ι) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i


/-- The local hull: every window of `x` agrees with some member of `D`. -/
def H (D : Set (∀ i, X i)) : Set (∀ i, X i) := {x | ∀ j, ∃ d ∈ D, AgreeOn (u j) x d}

/-- A predicate reads only the window `s`. -/
def ReadsOnly (s : Set ι) (P : (∀ i, X i) → Prop) : Prop := ∀ x y, AgreeOn s x y → (P x ↔ P y)

/-- A conjunction of window-local predicates. -/
def LocalConj (E : Set (∀ i, X i)) : Prop :=
  ∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x, x ∈ E ↔ ∀ j, P j x

theorem proj_eq_iff (s : Set ι) (x y : ∀ i, X i) :
    Glue.Windows.JoinDependency.res s x = Glue.Windows.JoinDependency.res s y ↔ AgreeOn s x y :=
  Glue.Windows.JoinDependency.res_eq_iff

theorem subset_hull (D : Set (∀ i, X i)) : D ⊆ H u D := fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

theorem proj_hull (D : Set (∀ i, X i)) (j : J) :
    Glue.Windows.JoinDependency.res (u j) '' H u D = Glue.Windows.JoinDependency.res (u j) '' D := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, hxd⟩ := hx j
    exact ⟨d, hd, ((proj_eq_iff _ _ _).2 hxd).symm⟩
  · exact Set.image_mono (subset_hull u D)

theorem hull_greatest (D E : Set (∀ i, X i))
    (hE : ∀ j, Glue.Windows.JoinDependency.res (u j) '' E ⊆ Glue.Windows.JoinDependency.res (u j) '' D) :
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

theorem hull_least (D E : Set (∀ i, X i)) (hE : LocalConj u E) (hDE : D ⊆ E) : H u D ⊆ E := by
  obtain ⟨P, hP, hEq⟩ := hE
  intro x hx
  refine (hEq x).2 fun j => ?_
  obtain ⟨d, hd, hxd⟩ := hx j
  exact (hP j x d hxd).2 ((hEq d).1 (hDE hd) j)

theorem hull_mono {D E : Set (∀ i, X i)} (h : D ⊆ E) : H u D ⊆ H u E :=
  hull_least u D _ (hull_localConj u E) (h.trans (subset_hull u E))

theorem hull_idem (D : Set (∀ i, X i)) : H u (H u D) = H u D :=
  (hull_least u _ _ (hull_localConj u D) subset_rfl).antisymm (subset_hull u _)

theorem hull_anti {J' : Type} {u : J → Set ι} {u' : J' → Set ι} (h : ∀ j, ∃ k, u j ⊆ u' k) (D : Set (∀ i, X i)) :
    H u' D ⊆ H u D := fun _ hx j =>
  let ⟨k, hk⟩ := h j; (hx k).imp fun _ h => ⟨h.1, fun i hi => h.2 i (hk hi)⟩

theorem hull_eq_of_univ {u : J → Set ι} {j : J} (h : u j = Set.univ) (D : Set (∀ i, X i)) : H u D = D :=
  Set.Subset.antisymm (fun x hx => let ⟨_, hd, e⟩ := hx j; (funext fun i => e i (h ▸ trivial) : x = _) ▸ hd)
    (subset_hull u D)

theorem field_hull_eq {A : Type} (j : J) (D : Set (∀ i, X i)) {q : (∀ i, X i) → A}
    (hq : ∀ x y, AgreeOn (u j) x y → q x = q y) : Answer.Field (H u D) q = Answer.Field D q := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (subset_hull u D))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, e⟩ := hx j
  exact ⟨d, hd, (hq x d e).symm⟩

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

namespace Examples.OverlappingWindows

abbrev Cfg := Fin 3 → Bool

def D : Set Cfg := {x | x 0 = x 2}

def win : Bool → Set (Fin 3)
  | false => {0, 1}
  | true => {1, 2}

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

end Examples.OverlappingWindows

end Cascade.Form.Splits.LocalHull
