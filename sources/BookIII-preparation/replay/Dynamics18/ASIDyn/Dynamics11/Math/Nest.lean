import ASIMath.TimedInput.Replace
import ASIDyn.Dynamics01.Math.SharedEvent

/-!
# ASIDyn.Dynamics11.Math.Nest — a connected pair as one part of an outer pair, against a flat three-part account

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 construction.  Real time.  Generic over three dynamics, their retained keys, two connectors and an
operation type.  No physics.  Imports Dynamics01 (`SharedEvent`); uses no Dynamics10 material.

## The question

Dynamics01 builds a connected pair `Conn` with typed shared events.  Here an existing pair is used AS ONE PART of an
outer pair: its carrier is the pair of inner presents, its dynamics is `inner.dyn`, its retained key is the native
joint key `inner.key`, and its typed operation is `inner.SEv`.  Does the nested object say the same thing as an
account written directly from the three local laws?

## The flat account (`Flat3`), stated without reference to any nesting

Three dynamics `D₁ D₂ D₃` on one clock, keys `π₁ π₂ π₃`, a first connector `C₁₂` on the first two keys, a second
connector `C₃` reading all three keys, and one participation relation per part and operation (`A₁ A₂ A₃`).

* `Flat3.Φ` (formation): the three local formation laws and both connectors.
* `Flat3.L` (segments): the three local segment laws over the same interval and BOTH connectors at every time of it.
* `Flat3.SEv o` (the typed event): the three participation relations and flat formation before and after.
* `Flat3.dyn`, `Flat3.key`.

## The nested account

`Flat3.inner` is the pair of the first two parts (a Dynamics01 `Conn`).  `Flat3.nested` is the outer pair whose first
part is that pair: `D₁ := inner.dyn`, `π₁ := inner.key`, `A₁ := inner.SEv`.  `nest` builds the same object from an
EXISTING inner `Conn` and the outer data; `flatOf` reads the flat account off the same data, and
`flatOf_nested : (flatOf S …).nested = nest S …` holds by unfolding.

## Results (each at the actual presents, through the reassociation `assoc3`)

* `Flat3.nested_Φ_iff` — formation.
* `Flat3.nested_L_iff` — segments, both connectors at every time.
* `Flat3.nested_sev_iff` — the typed event of the same operation.
* `Flat3.nested_key` — the retained keys correspond.
* `Flat3.nested_E_iff`, `Flat3.nested_run_iff` — events and timed runs.

Where the content sits.  The three `iff`s unfold two layers of `pairDyn` formation and `Conn.SEv` and re-bracket the
conjunctions.  The one point that is not bookkeeping: the nested event carries the inner pair's formation before and
after TWICE (once inside `inner.SEv`, once inside outer formation) and the flat event carries it once.
`nested_sev_iff` shows the duplicate is redundant in both directions.  No existence of any completion is assumed:
both end presents are given.

Scope.  One inner pair used as the FIRST part of an outer pair.  A pair used as the second (responding) part is not
treated.  No feedback from the third part to the pair beyond what `C₃` states, no general associativity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## The flat three-part account -/

/-- **Three parts on one clock**, with retained keys, a connector on the first two keys, a connector reading all
three keys, and for every operation the participation relation of each part.  Nothing here mentions a pair. -/
structure Flat3 (V₁ V₂ V₃ K₁ K₂ K₃ O : Type) where
  D₁ : Dyn ℝ V₁
  D₂ : Dyn ℝ V₂
  D₃ : Dyn ℝ V₃
  π₁ : V₁ → K₁
  π₂ : V₂ → K₂
  π₃ : V₃ → K₃
  C₁₂ : K₁ → K₂ → Prop
  C₃ : K₁ → K₂ → K₃ → Prop
  A₁ : O → V₁ → V₁ → Prop
  A₂ : O → V₂ → V₂ → Prop
  A₃ : O → V₃ → V₃ → Prop

namespace Flat3

variable {V₁ V₂ V₃ K₁ K₂ K₃ O : Type} (T : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O)

/-- **Flat formation**: the three local formation laws and both connectors. -/
def Φ (x : V₁ × V₂ × V₃) : Prop :=
  T.D₁.Φ x.1 ∧ T.D₂.Φ x.2.1 ∧ T.D₃.Φ x.2.2 ∧ T.C₁₂ (T.π₁ x.1) (T.π₂ x.2.1) ∧
    T.C₃ (T.π₁ x.1) (T.π₂ x.2.1) (T.π₃ x.2.2)

/-- The two connectors at one present. -/
def Conns (x : V₁ × V₂ × V₃) : Prop :=
  T.C₁₂ (T.π₁ x.1) (T.π₂ x.2.1) ∧ T.C₃ (T.π₁ x.1) (T.π₂ x.2.1) (T.π₃ x.2.2)

/-- **The flat segment law**: three local segments over the same interval, and both connectors at every time. -/
def L : ILaw ℝ (V₁ × V₂ × V₃) where
  Adm a b p := T.D₁.L.Adm a b (fun t => (p t).1) ∧ T.D₂.L.Adm a b (fun t => (p t).2.1) ∧
    T.D₃.L.Adm a b (fun t => (p t).2.2) ∧
    (∀ t, a ≤ t → t ≤ b → T.C₁₂ (T.π₁ (p t).1) (T.π₂ (p t).2.1)) ∧
    ∀ t, a ≤ t → t ≤ b → T.C₃ (T.π₁ (p t).1) (T.π₂ (p t).2.1) (T.π₃ (p t).2.2)
  ext := by
    intro a b p q h hp
    refine ⟨T.D₁.L.ext (fun t h1 h2 => by rw [h t h1 h2]) hp.1,
      T.D₂.L.ext (fun t h1 h2 => by rw [h t h1 h2]) hp.2.1,
      T.D₃.L.ext (fun t h1 h2 => by rw [h t h1 h2]) hp.2.2.1,
      fun t h1 h2 => by rw [← h t h1 h2]; exact hp.2.2.2.1 t h1 h2,
      fun t h1 h2 => by rw [← h t h1 h2]; exact hp.2.2.2.2 t h1 h2⟩
  glue := by
    intro a b c p hab hbc h₁ h₂
    refine ⟨T.D₁.L.glue hab hbc h₁.1 h₂.1, T.D₂.L.glue hab hbc h₁.2.1 h₂.2.1,
      T.D₃.L.glue hab hbc h₁.2.2.1 h₂.2.2.1, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
    · by_cases ht : t ≤ b
      · exact h₁.2.2.2.1 t h1 ht
      · exact h₂.2.2.2.1 t (le_of_not_ge ht) h2
    · by_cases ht : t ≤ b
      · exact h₁.2.2.2.2 t h1 ht
      · exact h₂.2.2.2.2 t (le_of_not_ge ht) h2
  mono := by
    intro a b a' b' p h1 h2 h3 hp
    exact ⟨T.D₁.L.mono h1 h2 h3 hp.1, T.D₂.L.mono h1 h2 h3 hp.2.1, T.D₃.L.mono h1 h2 h3 hp.2.2.1,
      fun t t1 t2 => hp.2.2.2.1 t (le_trans h1 t1) (le_trans t2 h3),
      fun t t1 t2 => hp.2.2.2.2 t (le_trans h1 t1) (le_trans t2 h3)⟩

/-- **The flat typed event of the operation `o`**: each of the three parts takes part by its own relation, and the
flat present is formed before and after. -/
def SEv (o : O) (x y : V₁ × V₂ × V₃) : Prop :=
  T.A₁ o x.1 y.1 ∧ T.A₂ o x.2.1 y.2.1 ∧ T.A₃ o x.2.2 y.2.2 ∧ T.Φ x ∧ T.Φ y

/-- **The flat dynamics.** -/
def dyn : Dyn ℝ (V₁ × V₂ × V₃) where
  L := T.L
  Φ := T.Φ
  E := fun x y => ∃ o, T.SEv o x y
  formed := fun h t h1 h2 =>
    ⟨T.D₁.formed h.1 t h1 h2, T.D₂.formed h.2.1 t h1 h2, T.D₃.formed h.2.2.1 t h1 h2,
      h.2.2.2.1 t h1 h2, h.2.2.2.2 t h1 h2⟩
  unit := fun a x hx =>
    ⟨T.D₁.unit a x.1 hx.1, T.D₂.unit a x.2.1 hx.2.1, T.D₃.unit a x.2.2 hx.2.2.1,
      fun _ _ _ => hx.2.2.2.1, fun _ _ _ => hx.2.2.2.2⟩
  ev_valid := fun h => by
    obtain ⟨o, h⟩ := h
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- The flat retained key. -/
def key (x : V₁ × V₂ × V₃) : K₁ × K₂ × K₃ := (T.π₁ x.1, T.π₂ x.2.1, T.π₃ x.2.2)

/-- Every flat typed event is an event of the flat dynamics (the erasure premise of `Labelled`). -/
theorem labels : ∀ (o : O) (x y : V₁ × V₂ × V₃), T.SEv o x y → T.dyn.E x y := fun o _ _ h => ⟨o, h⟩

theorem sev_formed : ∀ (o : O) (x y : V₁ × V₂ × V₃), T.SEv o x y → T.dyn.Φ x ∧ T.dyn.Φ y :=
  fun _ _ _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Flat segments, read clause by clause. -/
theorem L_iff (a b : ℝ) (p : ℝ → V₁ × V₂ × V₃) :
    T.dyn.L.Adm a b p ↔
      T.D₁.L.Adm a b (fun t => (p t).1) ∧ T.D₂.L.Adm a b (fun t => (p t).2.1) ∧
        T.D₃.L.Adm a b (fun t => (p t).2.2) ∧ ∀ t, a ≤ t → t ≤ b → T.Conns (p t) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun t h1 h2 => ⟨h.2.2.2.1 t h1 h2, h.2.2.2.2 t h1 h2⟩⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, fun t h1 h2 => (h.2.2.2 t h1 h2).1, fun t h1 h2 => (h.2.2.2 t h1 h2).2⟩⟩

/-! ## The nested account: the first two parts as one part -/

/-- The pair of the first two parts. -/
def inner : Conn V₁ V₂ K₁ K₂ O where
  D₁ := T.D₁
  D₂ := T.D₂
  π₁ := T.π₁
  π₂ := T.π₂
  C := T.C₁₂
  A₁ := T.A₁
  A₂ := T.A₂

/-- **The nest.**  An outer pair whose FIRST part is the inner pair: carrier the pair of inner presents, dynamics
`inner.dyn`, key the native joint key, typed operation `inner.SEv`. -/
def nested : Conn (V₁ × V₂) V₃ (K₁ × K₂) K₃ O where
  D₁ := T.inner.dyn
  D₂ := T.D₃
  π₁ := T.inner.key
  π₂ := T.π₃
  C := fun k k₃ => T.C₃ k.1 k.2 k₃
  A₁ := T.inner.SEv
  A₂ := T.A₃

/-! ### Formation, segments, the typed event -/

/-- **Formation corresponds.**  The nested present is formed exactly when its reassociation is flat-formed. -/
theorem nested_Φ_iff (x : (V₁ × V₂) × V₃) : T.nested.Φ x ↔ T.Φ (assoc3 x) := by
  constructor
  · rintro ⟨⟨h1, h2, hc⟩, h3, hc3⟩
    exact ⟨h1, h2, h3, hc, hc3⟩
  · rintro ⟨h1, h2, h3, hc, hc3⟩
    exact ⟨⟨h1, h2, hc⟩, h3, hc3⟩

/-- **Segments correspond**, with both connectors at every time of the interval. -/
theorem nested_L_iff {a b : ℝ} (p : ℝ → (V₁ × V₂) × V₃) :
    T.nested.dyn.L.Adm a b p ↔ T.dyn.L.Adm a b (fun t => assoc3 (p t)) := by
  constructor
  · rintro ⟨⟨h1, h2, hc⟩, h3, hc3⟩
    exact ⟨h1, h2, h3, hc, hc3⟩
  · rintro ⟨h1, h2, h3, hc, hc3⟩
    exact ⟨⟨h1, h2, hc⟩, h3, hc3⟩

/-- The same from the flat side. -/
theorem flat_L_iff {a b : ℝ} (p : ℝ → V₁ × V₂ × V₃) :
    T.dyn.L.Adm a b p ↔ T.nested.dyn.L.Adm a b (fun t => unassoc3 (p t)) := by
  constructor
  · rintro ⟨h1, h2, h3, hc, hc3⟩
    exact ⟨⟨h1, h2, hc⟩, h3, hc3⟩
  · rintro ⟨⟨h1, h2, hc⟩, h3, hc3⟩
    exact ⟨h1, h2, h3, hc, hc3⟩

/-- **The typed event corresponds**, for the same operation, at the actual presents.  The nested event holds the
inner pair's formation twice (in `inner.SEv` and in outer formation); the flat event holds it once. -/
theorem nested_sev_iff (o : O) (x y : (V₁ × V₂) × V₃) :
    T.nested.SEv o x y ↔ T.SEv o (assoc3 x) (assoc3 y) := by
  constructor
  · rintro ⟨⟨a1, a2, -, -⟩, a3, hx, hy⟩
    exact ⟨a1, a2, a3, (T.nested_Φ_iff x).1 hx, (T.nested_Φ_iff y).1 hy⟩
  · rintro ⟨a1, a2, a3, hx, hy⟩
    have hx' := (T.nested_Φ_iff x).2 hx
    have hy' := (T.nested_Φ_iff y).2 hy
    exact ⟨⟨a1, a2, hx'.1, hy'.1⟩, a3, hx', hy'⟩

/-- The same from the flat side. -/
theorem flat_sev_iff (o : O) (x y : V₁ × V₂ × V₃) :
    T.SEv o x y ↔ T.nested.SEv o (unassoc3 x) (unassoc3 y) :=
  (T.nested_sev_iff o (unassoc3 x) (unassoc3 y)).symm

/-- **The nested event, clause by clause**: both ACTUAL inner participations, the third part's participation, and
the five formation clauses before and after. -/
theorem nested_sev_clauses (o : O) (x y : (V₁ × V₂) × V₃) :
    T.nested.SEv o x y ↔
      T.A₁ o x.1.1 y.1.1 ∧ T.A₂ o x.1.2 y.1.2 ∧ T.A₃ o x.2 y.2 ∧ T.Φ (assoc3 x) ∧ T.Φ (assoc3 y) :=
  T.nested_sev_iff o x y

/-- The retained keys correspond. -/
theorem nested_key (x : (V₁ × V₂) × V₃) : T.key (assoc3 x) = assoc3 (T.nested.key x) := rfl

theorem flat_key (x : V₁ × V₂ × V₃) : T.nested.key (unassoc3 x) = unassoc3 (T.key x) := rfl

/-! ### Events and timed runs -/

theorem nested_E_iff (x y : (V₁ × V₂) × V₃) : T.nested.dyn.E x y ↔ T.dyn.E (assoc3 x) (assoc3 y) := by
  constructor
  · rintro ⟨o, h⟩
    exact ⟨o, (T.nested_sev_iff o x y).1 h⟩
  · rintro ⟨o, h⟩
    exact ⟨o, (T.nested_sev_iff o x y).2 h⟩

/-- **Timed runs correspond**: the same clock, the same intervals, the same events in the same order. -/
theorem nested_run_iff {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run T.nested.dyn a c x y ↔ Run T.dyn a c (assoc3 x) (assoc3 y) := by
  constructor
  · exact run_map assoc3 (fun hp => (T.nested_L_iff _).1 hp) (fun h => (T.nested_E_iff _ _).1 h)
  · intro r
    have h := run_map (D := T.dyn) (D' := T.nested.dyn) unassoc3 (fun hp => (T.flat_L_iff _).1 hp)
      (fun {x y} h => (T.nested_E_iff (unassoc3 x) (unassoc3 y)).2 h) r
    exact h

end Flat3

/-! ## From an existing inner pair -/

section FromConn

variable {V₁ V₂ V₃ K₁ K₂ K₃ O : Type}

/-- **An existing connected pair as the first part of an outer pair** with a third dynamics `D₃`, its key, a
connector `C` reading the inner pair's native joint key and the third key, and the third part's participation. -/
def nest (S : Conn V₁ V₂ K₁ K₂ O) (D₃ : Dyn ℝ V₃) (π₃ : V₃ → K₃) (C : K₁ × K₂ → K₃ → Prop)
    (A₃ : O → V₃ → V₃ → Prop) : Conn (V₁ × V₂) V₃ (K₁ × K₂) K₃ O where
  D₁ := S.dyn
  D₂ := D₃
  π₁ := S.key
  π₂ := π₃
  C := C
  A₁ := S.SEv
  A₂ := A₃

/-- The flat three-part account of the same data: the inner pair's two local dynamics, keys, connector and
participation relations, read off one by one, and the third part's. -/
def flatOf (S : Conn V₁ V₂ K₁ K₂ O) (D₃ : Dyn ℝ V₃) (π₃ : V₃ → K₃) (C : K₁ × K₂ → K₃ → Prop)
    (A₃ : O → V₃ → V₃ → Prop) : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O where
  D₁ := S.D₁
  D₂ := S.D₂
  D₃ := D₃
  π₁ := S.π₁
  π₂ := S.π₂
  π₃ := π₃
  C₁₂ := S.C
  C₃ := fun k₁ k₂ k₃ => C (k₁, k₂) k₃
  A₁ := S.A₁
  A₂ := S.A₂
  A₃ := A₃

/-- The flat account's inner pair is the pair we started from. -/
theorem flatOf_inner (S : Conn V₁ V₂ K₁ K₂ O) (D₃ : Dyn ℝ V₃) (π₃ : V₃ → K₃) (C : K₁ × K₂ → K₃ → Prop)
    (A₃ : O → V₃ → V₃ → Prop) : (flatOf S D₃ π₃ C A₃).inner = S := rfl

/-- The flat account's nest is the nest of the existing pair. -/
theorem flatOf_nested (S : Conn V₁ V₂ K₁ K₂ O) (D₃ : Dyn ℝ V₃) (π₃ : V₃ → K₃) (C : K₁ × K₂ → K₃ → Prop)
    (A₃ : O → V₃ → V₃ → Prop) : (flatOf S D₃ π₃ C A₃).nested = nest S D₃ π₃ C A₃ := rfl

variable (S : Conn V₁ V₂ K₁ K₂ O) (D₃ : Dyn ℝ V₃) (π₃ : V₃ → K₃) (C : K₁ × K₂ → K₃ → Prop)
  (A₃ : O → V₃ → V₃ → Prop)

/-- **Nested-to-flat correspondence for an existing inner pair: formation.** -/
theorem nest_Φ_iff (x : (V₁ × V₂) × V₃) :
    (nest S D₃ π₃ C A₃).Φ x ↔ (flatOf S D₃ π₃ C A₃).Φ (assoc3 x) :=
  (flatOf S D₃ π₃ C A₃).nested_Φ_iff x

/-- **… segments.** -/
theorem nest_L_iff {a b : ℝ} (p : ℝ → (V₁ × V₂) × V₃) :
    (nest S D₃ π₃ C A₃).dyn.L.Adm a b p ↔ (flatOf S D₃ π₃ C A₃).dyn.L.Adm a b (fun t => assoc3 (p t)) :=
  (flatOf S D₃ π₃ C A₃).nested_L_iff p

/-- **… the typed event of the same operation.** -/
theorem nest_sev_iff (o : O) (x y : (V₁ × V₂) × V₃) :
    (nest S D₃ π₃ C A₃).SEv o x y ↔ (flatOf S D₃ π₃ C A₃).SEv o (assoc3 x) (assoc3 y) :=
  (flatOf S D₃ π₃ C A₃).nested_sev_iff o x y

/-- **… timed runs.** -/
theorem nest_run_iff {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (nest S D₃ π₃ C A₃).dyn a c x y ↔ Run (flatOf S D₃ π₃ C A₃).dyn a c (assoc3 x) (assoc3 y) :=
  (flatOf S D₃ π₃ C A₃).nested_run_iff x y

end FromConn

end

end ASIMath.Dynamics
