import ASIMath.Whole
import ASIMath.Run
import ASIMath.Rate
import ASIMath.Context

/-!
# ASIInterp.Thermal — a thermal series interface: jointly constrained, nonconstant, with a connection event

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.

## Interpretation (assumptions are supplied, not derived)

Two conductive paths in series: an upper path of conductance `g1` joins a hot end `v1` to an interface;
a lower path of conductance `g0` joins the interface to a cold end `v0`.  The interface temperature `Ti`
is the *shared assignment* no single path bears; each path's flow is its own law at that `Ti`
(`q1 = g1·(v1 − Ti)`, `q0 = g0·(Ti − v0)`), and the *balance* is `q1 = q0` (steady heat balance at the
interface).  This is a conduction/balance model at quasi-static balance: **the family below is a
time-parameterized family of balance solutions with a declared drifting hot end; it is not a
dynamic heat-storage law** (no interface heat capacity).  No actual-house warrant is claimed.

Time domain: core `Rat` (an ordered field, dense, not complete; completeness is not used).

## What is demonstrated

* `Th.formed_iff_whole`: `Formed` of the relocated R13 `Whole` is exactly `Th.Φ` *minus* the two
  positivity conjuncts (`Φ` is strictly stronger).
* `E_moves_Ti`: for the declared connection event `Th.E`, if `Ti ≠ v0` then the interface
  temperature changes (derived, not a numeric check).  Limits: `Th.E` is a stipulated relation; the
  rate bound `1/2` is an assumed hypothesis, not derived from the conductances.
* `thermal_edit_moves`: attaching a parallel path (an edit of the lower member's conductance) forces the
  interface temperature to move — from the relocated `completion_moves`.
* `seg1`, `seg2`: two inhabited, nonconstant families over positive intervals; formed throughout, context
  fixed except the declared hot-end drift `v1(t) = 4 + t`, with a rate bound `1/2`.
* `thermal_run`: seg ; **connection event** ; seg composed through the actual boundary presents.
* `thermal_cap`, `thermal_exit_time`: duration/rate consequences for the Boolean test `Ti ≤ 5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Thermal

open ASIMath

/-! ## 1. The present and its formation -/

/-- A thermal present: context `(g1, g0, v0, v1)`, shared assignment `Ti`, flows `(q1, q0)`. -/
structure Th where
  g1 : Rat
  g0 : Rat
  v0 : Rat
  v1 : Rat
  Ti : Rat
  q1 : Rat
  q0 : Rat

/-- Formation: positive conductances, each path's law at the shared `Ti`, and the balance. -/
def Th.Φ (x : Th) : Prop :=
  0 < x.g1 ∧ 0 < x.g0 ∧ x.q1 = x.g1 * (x.v1 - x.Ti) ∧ x.q0 = x.g0 * (x.Ti - x.v0) ∧ x.q1 = x.q0

/-- The relocated R13 whole for this interpretation: two members (`true` = upper path, `false` =
lower path); datum `(conductance, end value)`; the shared assignment is `Ti`; a member's response is the
flow it delivers *into* the interface; the balance is that the flows sum to zero. -/
abbrev thermalWhole : Whole where
  M := Bool
  D := Rat × Rat
  BD := Unit
  X := Unit
  S := Rat
  V := Rat
  act := fun _ => True
  bd := fun _ => ()
  law := fun d σ v => v = d.1 * (d.2 - σ)
  bal := fun _ _ r => r true + r false = 0

/-- The context of a thermal present as a context of the whole. -/
def Th.cx (x : Th) : Cx thermalWhole :=
  ⟨fun m => cond m (x.g1, x.v1) (x.g0, x.v0), ()⟩

/-- Responses of a thermal present: flows into the interface. -/
def Th.resp (x : Th) : Bool → Rat := fun m => cond m x.q1 (-x.q0)

/-- **Correspondence with the relocated formation account.**  Away from the positivity of the
conductances, `Th`-formation is exactly `Formed` of the whole at `(Ti, flows)`. -/
theorem Th.formed_iff_whole (x : Th) :
    thermalWhole.Formed x.cx x.Ti x.resp ↔
      (x.q1 = x.g1 * (x.v1 - x.Ti) ∧ x.q0 = x.g0 * (x.Ti - x.v0) ∧ x.q1 = x.q0) := by
  constructor
  · rintro ⟨hl, hb⟩
    have h1 := hl true trivial
    have h2 := hl false trivial
    have h3 : x.q1 + -x.q0 = 0 := hb
    simp only [Th.cx, Th.resp, thermalWhole] at h1 h2
    simp at h1 h2
    refine ⟨h1, ?_, ?_⟩
    · grind
    · grind
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro m _
      cases m
      · simp only [Th.cx, Th.resp, thermalWhole]; simp; grind
      · simp only [Th.cx, Th.resp, thermalWhole]; simp; exact h1
    · show x.resp true + x.resp false = 0
      simp only [Th.resp]; simp; grind

/-! ## 2. The connection event forces the interface temperature to move (relocated `completion_moves`) -/

/-- Attaching a parallel path edits the lower member's datum (its conductance) and leaves the upper
member, the end values and the balance data framed.  If the lower flow is nonzero (`Ti ≠ v0`) and the
conductance really changes, then **no** completion of the edited whole keeps the interface
temperature. -/
theorem thermal_edit_moves (x : Th) (hf : thermalWhole.Formed x.cx x.Ti x.resp)
    (g0' : Rat) (hne : g0' ≠ x.g0) (hT : x.Ti ≠ x.v0) :
    let c' : Cx thermalWhole := ⟨fun m => cond m (x.g1, x.v1) (g0', x.v0), ()⟩
    ∀ σ' r', thermalWhole.Formed c' σ' r' → σ' ≠ x.Ti := by
  intro c'
  have e : Edit thermalWhole (fun m => m = false) x.cx c' := by
    refine ⟨?_, ?_, rfl⟩
    · intro m hm
      cases m
      · exact absurd rfl hm
      · rfl
    · intro m hm
      rfl
  refine completion_moves e hf (j := false) trivial ?_ ?_ ?_
  · intro m _ hm
    cases m
    · exact absurd rfl hm
    · intro v v' hv hv'
      exact hv.trans hv'.symm
  · intro x' bs r r' h h' hrest
    have h1 : r true + r false = 0 := h
    have h2 : r' true + r' false = 0 := h'
    have h3 : r true = r' true := hrest true trivial (by decide)
    grind
  · intro hrej
    have hl := (Th.formed_iff_whole x).1 hf
    simp only [Th.cx, Th.resp, thermalWhole, c'] at hrej
    simp at hrej
    apply hne
    have h4 : x.q0 = x.g0 * (x.Ti - x.v0) := hl.2.1
    have hz : (g0' - x.g0) * (x.Ti - x.v0) = 0 := by grind
    have hz2 : x.Ti - x.v0 ≠ 0 := by
      intro h; apply hT; grind
    have : g0' - x.g0 = 0 := by
      rcases Classical.em (g0' - x.g0 = 0) with h | h
      · exact h
      · exfalso
        exact hz2 (by
          have := Lean.Grind.Field.mul_inv_cancel h
          grind)
    grind


/-! ## 3. Dynamics: formed throughout, context fixed within a segment, interface rate bounded -/

/-- The context carried by a present: conductances and cold end. (The hot end drifts.) -/
def Th.ctx (x : Th) : Rat × Rat × Rat := (x.g1, x.g0, x.v0)

/-- Connection event: a parallel path is attached to the lower member (its conductance increases),
the upper member and both end values persist, and both sides are formed.  The interface temperature
and flows are *not* declared to persist: they are re-determined by the balance. -/
def Th.E (x y : Th) : Prop :=
  x.Φ ∧ y.Φ ∧ y.g1 = x.g1 ∧ y.v0 = x.v0 ∧ y.v1 = x.v1 ∧ x.g0 < y.g0

/-- Segments: formed throughout, context constant, interface rate bounded by `1/2`. -/
def thermalDyn : Dyn Rat Th :=
  Dyn.ofFormation Th.Φ
    (ILaw.inf (ConstOn Th.ctx) (RBoundLaw Th.Ti (1 / 2 : Rat)))
    Th.E
    (fun a x _ => ⟨constOn_unit Th.ctx a x, rbound_unit Th.Ti _ a x⟩)
    (fun h => ⟨h.1, h.2.1⟩)

/-- Family 1 (single lower path): `g1 = g0 = 1`, `v0 = 0`, `v1(t) = 4 + t`, `Ti = (4+t)/2`. -/
def seg1 (t : Rat) : Th :=
  ⟨1, 1, 0, 4 + t, (4 + t) / 2, (4 + t) / 2, (4 + t) / 2⟩

/-- Family 2 (parallel path attached, `g0 = 2`): `Ti = (4+t)/3`. -/
def seg2 (t : Rat) : Th :=
  ⟨1, 2, 0, 4 + t, (4 + t) / 3, 2 * (4 + t) / 3, 2 * (4 + t) / 3⟩

theorem seg1_formed (t : Rat) : (seg1 t).Φ := by
  unfold seg1 Th.Φ; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem seg2_formed (t : Rat) : (seg2 t).Φ := by
  unfold seg2 Th.Φ; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem seg1_adm (a b : Rat) : thermalDyn.L.Adm a b seg1 := by
  refine ⟨fun t _ _ => seg1_formed t, ?_, ?_⟩
  · intro t _ _; rfl
  · intro s t hs hst ht
    simp only [seg1]
    constructor <;> grind

theorem seg2_adm (a b : Rat) : thermalDyn.L.Adm a b seg2 := by
  refine ⟨fun t _ _ => seg2_formed t, ?_, ?_⟩
  · intro t _ _; rfl
  · intro s t hs hst ht
    simp only [seg2]
    constructor <;> grind

/-- The connection event at the boundary. -/
theorem event_12 : Th.E (seg1 2) (seg2 2) := by
  refine ⟨seg1_formed 2, seg2_formed 2, rfl, rfl, rfl, ?_⟩
  simp only [seg1, seg2]; grind

/-- **The event is a genuine jump**: the interface temperature does not persist across the connection. -/
theorem event_jump : (seg1 2).Ti ≠ (seg2 2).Ti := by
  simp only [seg1, seg2]; grind

/-- **A run: segment ; connection event ; segment**, composed through the actual boundary presents
`seg1 2` and `seg2 2`. -/
theorem thermal_run : Run thermalDyn 0 5 (seg1 0) (seg2 5) :=
  Run.seq (Run.seg (by grind) (seg1_adm 0 2))
    (Run.seq (Run.ev (a := 2) event_12) (Run.seg (by grind) (seg2_adm 2 5)))

/-- Boolean consequences of the run: both ends formed; interface temperature at the end is `3`. -/
theorem thermal_run_end : (seg2 5).Ti = 3 := by
  simp only [seg2]; grind

/-- Restriction: the run can be cut at time `1` through a witness present with both parts runs. -/
theorem thermal_run_cut : ∃ w, thermalDyn.Φ w ∧ Run thermalDyn 0 1 (seg1 0) w ∧ Run thermalDyn 1 5 w (seg2 5) :=
  thermal_run.cut_witness (t := 1) (by grind) (by grind)

/-! ## 4. Duration / threshold consequences for the Boolean test `Ti ≤ 5`

These hold for **every** admissible segment of `thermalDyn`, not only the two families. -/

/-- **Maintenance of `Ti ≤ 5`.**  A segment starting at `Ti ≤ 4` keeps `Ti ≤ 5` for at least two time units. -/
theorem thermal_cap {a b t : Rat} {p : Rat → Th} (h : thermalDyn.L.Adm a b p)
    (ha : (p a).Ti ≤ 4) (hat : a ≤ t) (htb : t ≤ b) (h2 : t - a ≤ 2) : (p t).Ti ≤ 5 := by
  have := RBoundLaw.cap h.2.2 hat htb
  grind

/-- **Lower bound on time to violate.**  If `Ti > 5` at `t`, then `(5 - Ti(a)) < (t - a)/2`:
the violation cannot have been reached sooner. -/
theorem thermal_exit_time {a b t : Rat} {p : Rat → Th} (h : thermalDyn.L.Adm a b p)
    (hat : a ≤ t) (htb : t ≤ b) (hv : 5 < (p t).Ti) : 5 - (p a).Ti < (1 / 2 : Rat) * (t - a) :=
  RBoundLaw.enter_lower_bound h.2.2 hat htb hv

/-- **Derived (not numeric): the connection event moves the interface temperature** whenever the lower
flow is nonzero. -/
theorem E_moves_Ti {x y : Th} (h : Th.E x y) (hT : x.Ti ≠ x.v0) : y.Ti ≠ x.Ti := by
  obtain ⟨⟨_, _, hq1, hq0, hq⟩, ⟨_, _, hq1', hq0', hq'⟩, hg, hv0, hv1, hlt⟩ := h
  intro heq
  apply hT
  have e1 : y.q1 = x.q1 := by rw [hq1, hq1', heq, hg, hv1]
  have e2 : y.q0 = y.g0 * (x.Ti - x.v0) := by rw [hq0', heq, hv0]
  have hz : (y.g0 - x.g0) * (x.Ti - x.v0) = 0 := by grind
  have hne : y.g0 - x.g0 ≠ 0 := by grind
  have hinv := Lean.Grind.Field.mul_inv_cancel hne
  grind

end ASIInterp.Thermal
