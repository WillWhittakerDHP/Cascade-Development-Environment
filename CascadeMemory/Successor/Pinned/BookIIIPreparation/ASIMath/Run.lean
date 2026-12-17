import Pinned.BookIIIPreparation.ASIMath.Interval

/-!
# ASIMath.Run — formation throughout, events, and interval–event–interval composition

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.

## Objects

A `Dyn T V` fixes, over a time order `T` and a type `V` of presents:

* `L : ILaw T V` — the laws a *segment* (behaviour on a closed interval) must satisfy;
* `Φ : V → Prop` — formation of a present;
* `E : V → V → Prop` — *events*, relating a valid input present to a valid output present;
* `formed` — every admissible segment is formed at every instant of its interval (so formation is
  throughout the interval and at its endpoints, not contingent on represented change);
* `unit` — a valid present has a zero-length segment (valid unit presents are preserved).

`ev_valid` only requires both ends formed: that context persists across an event is declared by `E`, not enforced by `Dyn`.
An event is a modelling convention: it relates two presents at one instant.  It does not assert
that physical reconfiguration takes no time; a duration-bearing change would need its own segment
account.  What persists, jumps or is initialized is declared by `E` itself.

## Composition retaining the witness

`Run D a b x y`: from present `x` at time `a` to present `y` at time `b`, as a chain of admissible
segments and events.  `Run.seq` composes only through ONE intermediate present `y` that is the end
of the first part and the start of the second — the actual matching witness, not independently
possible endpoints.

Main results: `Run.valid` (endpoints are formed), `Run.unit`, `Run.le`, and **`Run.cut`**: a run can
be cut at any time of its span, through a witness present, into two runs (restriction).  At a time
where an event occurs, the witness may be taken before or after the event; both are consequences,
neither is forced.
-/

set_option autoImplicit false

namespace ASIMath

universe u v

/-- Dynamics over a time order. -/
structure Dyn (T : Type u) (V : Type v) [LE T] where
  L : ILaw T V
  Φ : V → Prop
  E : V → V → Prop
  formed : ∀ {a b : T} {p : T → V}, L.Adm a b p → ∀ t, a ≤ t → t ≤ b → Φ (p t)
  unit : ∀ (a : T) (x : V), Φ x → L.Adm a a (fun _ => x)
  ev_valid : ∀ {x y : V}, E x y → Φ x ∧ Φ y

section RunDef
variable {T : Type u} {V : Type v} [LE T]

/-- A run: admissible segments and events, composed through shared intermediate presents. -/
inductive Run (D : Dyn T V) : T → T → V → V → Prop
  | seg {a b : T} {p : T → V} : a ≤ b → D.L.Adm a b p → Run D a b (p a) (p b)
  | ev {a : T} {x y : V} : D.E x y → Run D a a x y
  | seq {a b c : T} {x y z : V} : Run D a b x y → Run D b c y z → Run D a c x z

end RunDef

section RunTheory
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T] {D : Dyn T V}

/-- A run goes forward in time. -/
theorem Run.le {a b : T} {x y : V} (r : Run D a b x y) : a ≤ b := by
  induction r with
  | seg hab _ => exact hab
  | ev _ => exact tle_refl _
  | seq _ _ ih₁ ih₂ => exact tle_trans ih₁ ih₂

/-- Both ends of a run are formed presents. -/
theorem Run.valid {a b : T} {x y : V} (r : Run D a b x y) : D.Φ x ∧ D.Φ y := by
  induction r with
  | seg hab h =>
    exact ⟨D.formed h _ (tle_refl _) hab, D.formed h _ hab (tle_refl _)⟩
  | ev h => exact D.ev_valid h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- **Valid unit presents.**  A formed present is the end of a zero-length run at any time. -/
theorem Run.unit_of_valid {x : V} (hx : D.Φ x) (a : T) : Run D a a x x :=
  Run.seg (tle_refl a) (D.unit a x hx)

/-- A zero-length run from `x` to `x` exists exactly when `x` is formed. -/
theorem Run.unit_iff {x : V} (a : T) : Run D a a x x ↔ D.Φ x :=
  ⟨fun r => r.valid.1, fun h => Run.unit_of_valid h a⟩

/-- **Restriction / cut.**  A run can be cut at any time `t` of its span through a witness present
`w`: the first part runs from `a` to `t` ending in `w`, the second from `t` to `c` starting at `w`. -/
theorem Run.cut {a c : T} {x z : V} (r : Run D a c x z) :
    ∀ t, a ≤ t → t ≤ c → ∃ w, Run D a t x w ∧ Run D t c w z := by
  induction r with
  | @seg a b p hab h =>
    intro t hat htb
    refine ⟨p t, Run.seg hat (D.L.mono (tle_refl a) hat htb h), ?_⟩
    exact Run.seg htb (D.L.mono hat htb (tle_refl b) h)
  | @ev a x y h =>
    intro t hat hta
    have e : a = t := tle_antisymm hat hta
    subst e
    exact ⟨x, Run.unit_of_valid (D.ev_valid h).1 a, Run.ev h⟩
  | @seq a b c x y z h₁ h₂ ih₁ ih₂ =>
    intro t hat htc
    rcases tle_total t b with htb | hbt
    · obtain ⟨w, r₁, r₂⟩ := ih₁ t hat htb
      exact ⟨w, r₁, Run.seq r₂ h₂⟩
    · obtain ⟨w, r₁, r₂⟩ := ih₂ t hbt htc
      exact ⟨w, Run.seq h₁ r₁, r₂⟩

/-- A cut at a time leaves a witness at which the *two parts agree*: the same `w` ends the first run
and starts the second.  Independently possible endpoints would not give this. -/
theorem Run.cut_witness {a c : T} {x z : V} (r : Run D a c x z) {t : T}
    (h₁ : a ≤ t) (h₂ : t ≤ c) : ∃ w, D.Φ w ∧ Run D a t x w ∧ Run D t c w z := by
  obtain ⟨w, r₁, r₂⟩ := r.cut t h₁ h₂
  exact ⟨w, r₁.valid.2, r₁, r₂⟩

omit [Std.IsLinearOrder T] in
/-- **Maintenance along a run, surviving the events.**  A time-indexed condition `Inv` that is carried
across every admissible segment (from its start present to its end present) and preserved by every
event is carried across every run.  The two hypotheses are exactly what must be proved of a
segment law and of the event relation; a maintenance conclusion that holds only within a segment
(`RBoundLaw.maintain`) does not survive an event unless the event premise says so. -/
theorem Run.maintains {Inv : T → V → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → Inv b (p b))
    (hev : ∀ {t : T} {x y : V}, D.E x y → Inv t x → Inv t y)
    {a c : T} {x y : V} (r : Run D a c x y) : Inv a x → Inv c y := by
  induction r with
  | seg hab h => exact hseg hab h
  | ev h => exact hev h
  | seq _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

end RunTheory

/-! ## Building dynamics from a pointwise formation law and a regularity law -/

section Build
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T]

/-- Dynamics whose segments are *formed throughout* (`Φ` at every instant) and satisfy a
regularity law `Lreg`, which must hold vacuously for constant behaviours at one instant
(`hunit`).  Events relate formed presents. -/
def Dyn.ofFormation (Φ : V → Prop) (Lreg : ILaw T V) (E : V → V → Prop)
    (hunit : ∀ (a : T) (x : V), Φ x → Lreg.Adm a a (fun _ => x))
    (hE : ∀ {x y : V}, E x y → Φ x ∧ Φ y) : Dyn T V where
  L := ILaw.inf (Throughout Φ) Lreg
  Φ := Φ
  E := E
  formed := fun h t h1 h2 => h.1 t h1 h2
  unit := fun a x hx =>
    ⟨(throughout_pt Φ a (fun _ => x)).2 hx, hunit a x hx⟩
  ev_valid := hE

end Build

end ASIMath
