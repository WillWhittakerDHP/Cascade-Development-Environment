import Cascade.Answer.Field

/-!
# Negative observations with coverage and a detection limit

A history assigns a quantity to each point (a place, an instant, or a place at an instant).  The observation "nothing
detected on the covered points `C`, with detection limit `θ`" keeps the histories that stay below `θ` on `C`
(`NotDetected C θ`).

* `notDetected_anti_cover`, `notDetected_mono_limit` — more coverage or a finer limit only removes compatible histories.
* `absent_underdetermined` — if there is a point and something positive lies below the limit, "the quantity is zero
  everywhere" stays open, even with total coverage.
* `uncovered_underdetermined` — if the scale has a nonzero value, the quantity at a point outside the coverage is left
  open, whatever the (positive) limit.
* `box_determined_iff` — when the admitted values are restricted point by point, a condition stated point by point is
  settled on `D` iff every admitted value at every point of `D` meets it.
* `below_limit_determined_iff` — with a positive limit the observation settles that the quantity is below a given bound
  no finer than the limit on `D` iff `D` is covered.
* `zero_determined_iff` — with a positive limit and exact detection (nothing positive below the limit) of a nonnegative
  quantity the observation settles "zero on `D`" iff `D` is covered; so it settles "zero everywhere" exactly when every
  point is covered.
-/

namespace Cascade.Observation.Coverage
open Cascade.Answer

variable {X V : Type} [LinearOrder V] [Zero V]

/-- The histories compatible with "nothing detected on `C` at detection limit `θ`".  A point may include the test
condition and the time. -/
def NotDetected (C : Set X) (θ : V) : Set (X → V) := {h | ∀ x ∈ C, h x < θ}

theorem notDetected_anti_cover {C C' : Set X} (hC : C ⊆ C') (θ : V) : NotDetected C' θ ⊆ NotDetected C θ :=
  fun _ h x hx => h x (hC hx)

theorem notDetected_mono_limit (C : Set X) {θ θ' : V} (hθ : θ ≤ θ') : NotDetected C θ ⊆ NotDetected C θ' :=
  fun _ h x hx => lt_of_lt_of_le (h x hx) hθ

/-- "The quantity is zero everywhere." -/
def AbsentEverywhere : (X → V) → Prop := fun h => ∀ x, h x = 0

theorem absent_underdetermined [Nonempty X] (C : Set X) {θ ε : V} (hε : 0 < ε) (hεθ : ε < θ) :
    Field.Underdetermined (NotDetected C θ) (AbsentEverywhere (X := X) (V := V)) := by
  refine ⟨fun _ => 0, fun _ _ => lt_trans hε hεθ, fun _ => ε, fun _ _ => hεθ, ?_⟩
  have h1 : AbsentEverywhere (fun _ : X => (0 : V)) = True := eq_true fun _ => rfl
  have h2 : AbsentEverywhere (fun _ : X => ε) = False :=
    eq_false fun h => (ne_of_gt hε) (h (Classical.arbitrary X))
  rw [h1, h2]; exact fun h => h ▸ trivial

theorem uncovered_underdetermined (C : Set X) {θ : V} (hθ : 0 < θ) {x₀ : X} (hx₀ : x₀ ∉ C) {v : V}
    (hv : v ≠ 0) : Field.Underdetermined (NotDetected C θ) (fun h : X → V => h x₀) := by
  classical
  refine ⟨fun _ => 0, fun _ _ => hθ, fun x => if x = x₀ then v else 0, fun x hx => ?_, ?_⟩
  · have : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
    simp [this, hθ]
  · simp only [ite_true]; exact fun h => hv h.symm

omit [LinearOrder V] [Zero V] in
theorem box_determined_iff (A : X → Set V) (hA : ∀ x, (A x).Nonempty) (D : Set X) (P : X → V → Prop) :
    Field.Determined {h : X → V | ∀ x, h x ∈ A x} (fun h => ∀ x ∈ D, P x (h x)) True ↔ ∀ x ∈ D, ∀ v ∈ A x, P x v := by
  classical
  choose b hb using hA
  refine ⟨fun h x hx v hv => ?_, fun H => ⟨⟨b, hb⟩, fun h hh => eq_true fun x hx => H x hx _ (hh x)⟩⟩
  have := of_eq_true (h.2 (Function.update b x v) fun y => by
    rcases eq_or_ne y x with rfl | e
    · simpa using hv
    · simpa [e] using hb y) x hx
  simpa using this

theorem below_limit_determined_iff {C D : Set X} {θ θ' : V} (h0 : 0 < θ) (hθ : θ ≤ θ') :
    Field.Determined (NotDetected C θ) (fun h : X → V => ∀ x ∈ D, h x < θ') True ↔ D ⊆ C := by
  classical
  refine ⟨fun h x hx => by_contra fun hC => ?_, fun hD => ⟨⟨fun _ => 0, fun _ _ => h0⟩, fun h hh =>
    eq_true fun x hx => (hh x (hD hx)).trans_le hθ⟩⟩
  have := of_eq_true (h.2 (fun y => if y = x then θ' else 0) fun y hy => by
    simpa [show y ≠ x from fun e => hC (e ▸ hy)] using h0) x hx
  simp at this

/-- Detection is **exact** at `θ` when no positive amount lies below it. -/
def Exact (θ : V) : Prop := ∀ v : V, 0 ≤ v → v < θ → v = 0

theorem zero_determined_iff {C D : Set X} {θ : V} (h0 : 0 < θ) (hex : Exact θ) :
    Field.Determined {h | h ∈ NotDetected C θ ∧ ∀ x, 0 ≤ h x} (fun h : X → V => ∀ x ∈ D, h x = 0) True ↔ D ⊆ C := by
  classical
  refine ⟨fun h x hx => by_contra fun hC => ?_, fun hD => ⟨⟨fun _ => 0, fun _ _ => h0, fun _ => le_rfl⟩, fun h hh =>
    eq_true fun x hx => hex _ (hh.2 x) (hh.1 x (hD hx))⟩⟩
  have := of_eq_true (h.2 (fun y => if y = x then θ else 0) ⟨fun y hy => by
    simpa [show y ≠ x from fun e => hC (e ▸ hy)] using h0,
    fun y => by dsimp only; split_ifs; exacts [h0.le, le_rfl]⟩) x hx
  simp [h0.ne'] at this

end Cascade.Observation.Coverage
