import CascadeMemory.Form.Glue.Attachment

/-!
# Modes: Boolean readings "as intended for this state of the whole"

A whole criterion is a set `Cr` of complete conditions.  A *mode reading* supplies, for each whole
mode `m` and part `p`, a Boolean reading of `p`'s value ("as intended for `m`").  It *represents*
`Cr` when a condition is accepted exactly if, for some mode, every part reads as intended.

* Every criterion has a representation, with the accepted conditions themselves as modes (`represents_points`).
* A representation by modes is exactly a cover of `Cr` by boxes (products of per-part sets), one per mode
  (`represents_iff_boxes`).
* One mode suffices exactly for a box (`represents_unit_iff`), and a box is exactly a criterion that equals the
  canonical bearer-level candidate of the family it induces on single parts (`box_iff_closed`).
* The criterion that two parts have the same value in a set `X` needs a distinct mode for every element of `X`
  (`matched_modes_injective`), although each part takes every value in it (`matched_projection`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.BooleanReadings

open Form.Glue.Attachment
open Form.Glue.Windows.JoinDependency (res_eq_iff)

variable {P : Type} {V : P → Type}

/-- Per-mode, per-part Boolean readings: "part `p`, with value `v`, is as intended for mode `m`". -/
abbrev Reading (Mode : Type) (V : P → Type) := Mode → ∀ p, V p → Prop

/-- The readings represent the whole criterion: a condition is accepted iff some mode, shared by all
parts, accepts each part's value.  A condition may have several such modes. -/
def Represents {Mode : Type} (R : Reading Mode V) (Cr : Set (∀ p, V p)) : Prop :=
  ∀ g, g ∈ Cr ↔ ∃ m, ∀ p, R m p (g p)

/-- The box of conditions reading as intended for `m`. -/
def box {Mode : Type} (R : Reading Mode V) (m : Mode) : Set (∀ p, V p) :=
  Set.pi Set.univ fun p => {v | R m p v}

theorem represents_points (Cr : Set (∀ p, V p)) :
    Represents (Mode := Cr) (fun m p v => v = m.1 p) Cr := by
  intro g
  constructor
  · intro hg; exact ⟨⟨g, hg⟩, fun _ => rfl⟩
  · rintro ⟨m, hm⟩
    have : g = m.1 := funext hm
    exact this ▸ m.2

theorem represents_iff_boxes {Mode : Type} (R : Reading Mode V) (Cr : Set (∀ p, V p)) :
    Represents R Cr ↔ Cr = ⋃ m, box R m := by
  constructor
  · intro h; ext g; rw [h g]; simp [box]
  · intro h g; rw [h]; simp [box]

/-- A box criterion. -/
def IsBox (Cr : Set (∀ p, V p)) : Prop := ∃ A : ∀ p, Set (V p), Cr = Set.pi Set.univ A

theorem represents_unit_iff (Cr : Set (∀ p, V p)) :
    (∃ R : Reading Unit V, Represents R Cr) ↔ IsBox Cr := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun p => {v | R () p v}, ?_⟩
    rw [(represents_iff_boxes R Cr).1 hR]; ext g; simp [box]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  · rintro ⟨A, rfl⟩
    exact ⟨fun _ p v => v ∈ A p, fun g => by simp⟩

/-- The single-part organizations. -/
def singles (P : Type) : Set (Set P) := Set.range fun p : P => ({p} : Set P)

theorem box_iff_closed (Cr : Set (∀ p, V p)) :
    IsBox Cr ↔ Cr = canon (singles P) (familyOf Cr) := by
  constructor
  · rintro ⟨A, hA⟩
    apply Set.Subset.antisymm
    · exact fun g hg => mem_canon.2 fun U _ => ⟨g, hg, rfl⟩
    · intro g hg
      rw [hA]
      intro p _
      obtain ⟨g', hg', he⟩ := mem_canon.1 hg {p} ⟨p, rfl⟩
      have hp : g' p = g p := (res_eq_iff.1 he) p rfl
      rw [hA] at hg'
      exact hp ▸ hg' p trivial
  · intro h
    refine ⟨fun p => {v | ∃ g ∈ Cr, g p = v}, ?_⟩
    apply Set.Subset.antisymm
    · intro g hg p _; exact ⟨g, hg, rfl⟩
    · intro g hg
      rw [h, mem_canon]
      rintro U ⟨p, rfl⟩
      obtain ⟨g', hg', he⟩ := hg p trivial
      refine ⟨g', hg', ?_⟩
      rw [res_eq_iff]; intro q hq
      rw [Set.mem_singleton_iff] at hq; subst hq; exact he

/-! ## Matched criteria -/

/-- Two parts (indexed by `Bool`) "in the same setting", over a common value set `X`. -/
def matched (X : Type) : Set (Bool → X) := {g | g false = g true}

theorem matched_modes_injective {X Mode : Type} (R : Reading Mode (fun _ : Bool => X))
    (hR : Represents R (matched X)) : ∃ φ : X → Mode, Function.Injective φ := by
  have hx : ∀ x : X, ∃ m, ∀ p, R m p x := by
    intro x
    obtain ⟨m, hm⟩ := (hR fun _ => x).1 rfl
    exact ⟨m, hm⟩
  choose φ hφ using hx
  refine ⟨φ, fun x y hxy => ?_⟩
  have hmix : (fun b : Bool => if b then y else x) ∈ matched X := by
    rw [hR]
    refine ⟨φ x, fun b => ?_⟩
    cases b
    · simpa using hφ x false
    · simpa [hxy] using hφ y true
  simpa [matched] using hmix

theorem matched_projection (X : Type) (p : Bool) : (fun g => g p) '' matched X = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨fun _ => x, rfl, rfl⟩

end Cascade.Organization.Views.BooleanReadings
