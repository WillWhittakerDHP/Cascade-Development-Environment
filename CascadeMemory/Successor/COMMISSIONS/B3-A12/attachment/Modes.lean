import COMMISSIONS.«B3-A12».attachment.Attachment

/-!
# B3-A12 · Modes — Boolean readings "as intended for this state of the whole"

Nothing here is adopted.  Imports B3-A12's `Attachment` (and through it Mathlib and N-r2).

Will proposed reading each part's heterogeneous value through one Boolean question — "is this part
in the condition intended for this state of the whole?" — so that we need not say on/off of one part
and maintained/unmaintained of another.  This module asks exactly what that reduction costs.

A whole criterion is a set `Cr` of complete conditions.  A *mode reading* supplies, for each whole
mode `m` and part `p`, a Boolean reading of `p`'s value ("as intended for `m`").  It *represents*
`Cr` when a condition is accepted exactly if, for some mode, every part reads as intended.

## What is proved

* **The reduction always exists** (`represents_points`): take the accepted conditions themselves as
  modes.  Heterogeneity of part vocabularies is fully absorbed into Boolean readings.
* **Its residue is the mode.**  A representation by modes is exactly a cover of `Cr` by boxes
  (products of per-part sets), one per mode (`represents_iff_boxes`).  So the least number of modes
  is the box-cover number of `Cr` — in the two-part case the rectangle-cover number of
  communication complexity (nondeterministic complexity is its logarithm; Yao 1979,
  Kushilevitz–Nisan 1997).
* **One mode suffices exactly for a box** (`represents_unit_iff`), and a box is exactly a criterion
  that **organization-level attachment to the separate parts already determines**
  (`box_iff_closed`): it equals the canonical bearer-level candidate of its own single-part family.
* **Matched criteria need a mode per shared value** (`matched_modes_injective`): "the two parts are
  in the same setting" over a value set `X` needs at least `|X|` whole modes — no Boolean reading
  can share a mode between two settings.

## What it means

Will's reduction is sound and always available, and it relocates rather than removes the whole-level
content: what remains is a whole-level coordinate — the mode — whose minimal size measures how far the
whole criterion is from being determined by its parts separately.  The mode is state attributed to
the *whole organization*, not to any part.  For conjunctive criteria ("everything as intended") the
mode is trivial; for tolerance criteria ("at least k of n within tolerance") it ranges over which
parts may be out; for matched or feedback criteria it must carry the shared target.
-/

set_option autoImplicit false

namespace B3A12.Modes

open B3A12.Attachment

variable {P : Type} {V : P → Type}

/-- Per-mode, per-part Boolean readings: "part `p`, with value `v`, is as intended for mode `m`". -/
abbrev Reading (Mode : Type) (V : P → Type) := Mode → ∀ p, V p → Prop

/-- The readings represent the whole criterion. -/
def Represents {Mode : Type} (R : Reading Mode V) (Cr : Set (∀ p, V p)) : Prop :=
  ∀ g, g ∈ Cr ↔ ∃ m, ∀ p, R m p (g p)

/-- The box of conditions reading as intended for `m`. -/
def box {Mode : Type} (R : Reading Mode V) (m : Mode) : Set (∀ p, V p) :=
  Set.pi Set.univ fun p => {v | R m p v}

/-- **The reduction always exists**: accepted conditions as modes. -/
theorem represents_points (Cr : Set (∀ p, V p)) :
    Represents (Mode := Cr) (fun m p v => v = m.1 p) Cr := by
  intro g
  constructor
  · intro hg; exact ⟨⟨g, hg⟩, fun _ => rfl⟩
  · rintro ⟨m, hm⟩
    have : g = m.1 := funext hm
    exact this ▸ m.2

/-- **A mode representation is a cover of the criterion by boxes, one per mode.** -/
theorem represents_iff_boxes {Mode : Type} (R : Reading Mode V) (Cr : Set (∀ p, V p)) :
    Represents R Cr ↔ Cr = ⋃ m, box R m := by
  constructor
  · intro h; ext g; rw [h g]; simp [box]
  · intro h g; rw [h]; simp [box]

/-- A box criterion. -/
def IsBox (Cr : Set (∀ p, V p)) : Prop := ∃ A : ∀ p, Set (V p), Cr = Set.pi Set.univ A

/-- **One mode suffices exactly for a box.** -/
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

/-- **A box is exactly a criterion determined by attachment to the separate parts**: it equals the
canonical bearer-level candidate of the family it induces on single parts. -/
theorem box_iff_closed (Cr : Set (∀ p, V p)) :
    IsBox Cr ↔ Cr = canon (singles P) (familyOf Cr) := by
  constructor
  · rintro ⟨A, hA⟩
    apply Set.Subset.antisymm
    · intro g hg U hU; exact ⟨g, hg, rfl⟩
    · intro g hg
      rw [hA]
      intro p _
      obtain ⟨g', hg', he⟩ := hg {p} ⟨p, rfl⟩
      have hp : g' p = g p := (res_eq_iff.1 he) p rfl
      rw [hA] at hg'
      exact hp ▸ hg' p trivial
  · intro h
    refine ⟨fun p => {v | ∃ g ∈ Cr, g p = v}, ?_⟩
    apply Set.Subset.antisymm
    · intro g hg p _; exact ⟨g, hg, rfl⟩
    · intro g hg
      rw [h]
      rintro U ⟨p, rfl⟩
      obtain ⟨g', hg', he⟩ := hg p trivial
      refine ⟨g', hg', ?_⟩
      rw [res_eq_iff]; intro q hq
      rw [Set.mem_singleton_iff] at hq; subst hq; exact he

/-! ## Matched criteria -/

/-- Two parts (indexed by `Bool`) "in the same setting", over a common value set `X`. -/
def matched (X : Type) : Set (Bool → X) := {g | g false = g true}

/-- **A matched criterion needs a distinct mode for every shared value**: any representation by
modes yields an injection of the value set into the modes. -/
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

/-- A two-setting example: with three settings, no two-mode representation exists. -/
theorem matched_three_not_two (R : Reading Bool (fun _ : Bool => Fin 3)) :
    ¬ Represents R (matched (Fin 3)) := by
  intro hR
  obtain ⟨φ, hφ⟩ := matched_modes_injective R hR
  have := Fintype.card_le_of_injective φ hφ
  simp at this

end B3A12.Modes
