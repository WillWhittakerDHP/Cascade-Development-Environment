import ASIMath.Run

/-!
# ASIMath.Shape — a common finite interval/event shape, and runs over a shape

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 construction.  Verification and review scope: the MathDev-05 account.  Core Lean only; generic over a time order `T` and a type `V`
of presents.

## Why this file exists

`Run D a c x y` (ASIMath.Run) composes segments and events through shared intermediate presents, but a
run is a *tree* of `seq`s: it has no first-class common shape on which several **member** histories can
be placed side by side.  R06 (`ASI_Math_Core.lean`, `SameShape`, `pack`) assembles member histories
only on one explicit common cut shape.  The shape here is the analogue for `Dyn`: a finite list of
**pieces**, each a segment over a closed interval or an event at an instant.

* `Piece`, `Shape.Spans a sh c`: the pieces meet end to start, segments run forward.
* `ShapeRun D sh x y`: a run of `D` that has exactly the shape `sh`, from `x` to `y`, through the shared
  cut presents; the empty shape is the zero-length run at a formed present.
* `run_iff_shapeRun` (**normal form**): `Run D a c x y` holds iff some shape spanning `[a,c]` carries a
  `ShapeRun`.  Every run has a finite shape; the shape records no information a run lacks.
* `shapeRun_append`: shapes concatenate through ONE intermediate present (the actual shared witness).

Scope.  Only the finite, explicitly given shape is supplied.  Arbitrary asynchronous refinement of two
shapes to a common one is not built (and is not needed for the assembly of
`ASIMath.MemberAssembly`, whose members are placed on the shape supplied).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v

/-- One step of a shape: a segment over a closed interval, or an event at an instant. -/
inductive Piece (T : Type u) : Type u
  | seg (a b : T) : Piece T
  | evt (a : T) : Piece T

namespace Piece
variable {T : Type u}

/-- The start time of a piece. -/
def start : Piece T → T
  | seg a _ => a
  | evt a => a

/-- The end time of a piece (an event has no duration). -/
def stop : Piece T → T
  | seg _ b => b
  | evt a => a

/-- A segment piece runs forward; an event piece is always forward. -/
def Fwd [LE T] : Piece T → Prop
  | seg a b => a ≤ b
  | evt _ => True

end Piece

namespace Shape
variable {T : Type u} [LE T]

/-- The list of pieces spans `[a,c]`: consecutive pieces meet, segments run forward. -/
def Spans : T → List (Piece T) → T → Prop
  | a, [], c => a = c
  | a, p :: ps, c => p.start = a ∧ p.Fwd ∧ Spans p.stop ps c

theorem spans_append {a c : T} {s₁ s₂ : List (Piece T)} :
    Spans a (s₁ ++ s₂) c ↔ ∃ b, Spans a s₁ b ∧ Spans b s₂ c := by
  induction s₁ generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨b, hb, h⟩ => by rw [show a = b from hb]; exact h⟩
  | cons p ps ih =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨b, hb, h⟩ := ih.1 h3
      exact ⟨b, ⟨h1, h2, hb⟩, h⟩
    · rintro ⟨b, ⟨h1, h2, hb⟩, h⟩
      exact ⟨h1, h2, ih.2 ⟨b, hb, h⟩⟩

end Shape

section ShapeRunDef
variable {T : Type u} {V : Type v} [LE T]

/-- A run of `D` that has exactly the shape `sh`, from the present `x` to the present `y`, through the
shared cut presents.  A segment piece is a forward admissible behaviour whose start value is the
incoming present; an event piece is an event relating the incoming present to the next one; the empty
shape is the zero-length run at a formed present. -/
def ShapeRun (D : Dyn T V) : List (Piece T) → V → V → Prop
  | [], x, y => x = y ∧ D.Φ x
  | Piece.seg a b :: ps, x, y => ∃ p : T → V, a ≤ b ∧ D.L.Adm a b p ∧ p a = x ∧ ShapeRun D ps (p b) y
  | Piece.evt _ :: ps, x, y => ∃ z, D.E x z ∧ ShapeRun D ps z y

end ShapeRunDef

section ShapeRunTheory
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T] {D : Dyn T V}

/-- A shape run starts at a formed present. -/
theorem ShapeRun.valid_left : ∀ {sh : List (Piece T)} {x y : V}, ShapeRun D sh x y → D.Φ x
  | [], x, y, h => h.2
  | Piece.seg a b :: _, x, _, ⟨p, hab, hp, hpa, _⟩ => hpa ▸ D.formed hp a (tle_refl a) hab
  | Piece.evt _ :: _, _, _, ⟨_, h, _⟩ => (D.ev_valid h).1

/-- Shape runs concatenate through ONE intermediate present: the actual shared witness. -/
theorem shapeRun_append : ∀ {s₁ s₂ : List (Piece T)} {x z : V},
    ShapeRun D (s₁ ++ s₂) x z ↔ ∃ y, ShapeRun D s₁ x y ∧ ShapeRun D s₂ y z
  | [], s₂, x, z => by
    constructor
    · intro h
      exact ⟨x, ⟨rfl, h.valid_left⟩, h⟩
    · rintro ⟨y, ⟨hxy, _⟩, h⟩
      subst hxy
      exact h
  | Piece.seg a b :: ps, s₂, x, z => by
    constructor
    · rintro ⟨p, hab, hp, hpa, h⟩
      obtain ⟨y, h1, h2⟩ := (shapeRun_append (s₁ := ps) (s₂ := s₂)).1 h
      exact ⟨y, ⟨p, hab, hp, hpa, h1⟩, h2⟩
    · rintro ⟨y, ⟨p, hab, hp, hpa, h1⟩, h2⟩
      exact ⟨p, hab, hp, hpa, (shapeRun_append (s₁ := ps) (s₂ := s₂)).2 ⟨y, h1, h2⟩⟩
  | Piece.evt a :: ps, s₂, x, z => by
    constructor
    · rintro ⟨w, hE, h⟩
      obtain ⟨y, h1, h2⟩ := (shapeRun_append (s₁ := ps) (s₂ := s₂)).1 h
      exact ⟨y, ⟨w, hE, h1⟩, h2⟩
    · rintro ⟨y, ⟨w, hE, h1⟩, h2⟩
      exact ⟨w, hE, (shapeRun_append (s₁ := ps) (s₂ := s₂)).2 ⟨y, h1, h2⟩⟩

/-- **Normal form of runs.**  A run from `x` at time `a` to `y` at time `c` is exactly a shape run over
some shape that spans `[a,c]`: every run has a finite shape, and every shape run is a run.  (The shape
is not unique: `Run.cut` and `seq` refine it.) -/
theorem run_iff_shapeRun {a c : T} {x y : V} :
    Run D a c x y ↔ ∃ sh : List (Piece T), Shape.Spans a sh c ∧ ShapeRun D sh x y := by
  constructor
  · intro r
    induction r with
    | @seg a b p hab h =>
      exact ⟨[Piece.seg a b], ⟨rfl, hab, rfl⟩, p, hab, h, rfl,
        rfl, D.formed h b hab (tle_refl b)⟩
    | @ev a x y h =>
      exact ⟨[Piece.evt a], ⟨rfl, trivial, rfl⟩, y, h, rfl, (D.ev_valid h).2⟩
    | @seq a b c x y z _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, r₁⟩ := ih₁
      obtain ⟨s₂, hs₂, r₂⟩ := ih₂
      exact ⟨s₁ ++ s₂, Shape.spans_append.2 ⟨b, hs₁, hs₂⟩, shapeRun_append.2 ⟨y, r₁, r₂⟩⟩
  · rintro ⟨sh, hs, r⟩
    induction sh generalizing a x with
    | nil =>
      have hac : a = c := hs
      subst hac
      obtain ⟨hxy, hΦ⟩ := r
      subst hxy
      exact Run.unit_of_valid hΦ a
    | cons p ps ih =>
      obtain ⟨h1, _, h3⟩ := hs
      cases p with
      | seg a' b' =>
        obtain ⟨q, hab, hq, hqa, hr⟩ := r
        have e : a' = a := h1
        subst e
        subst hqa
        exact Run.seq (Run.seg hab hq) (ih h3 hr)
      | evt a' =>
        obtain ⟨w, hE, hr⟩ := r
        have e : a' = a := h1
        subst e
        exact Run.seq (Run.ev hE) (ih h3 hr)

end ShapeRunTheory

end ASIMath
