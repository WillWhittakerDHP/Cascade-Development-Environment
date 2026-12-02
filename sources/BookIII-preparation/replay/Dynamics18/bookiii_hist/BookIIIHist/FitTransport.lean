import ASIDyn.Dynamics01.Interp.ThermalWitness
import ASIDyn.Dynamics12.Interp.FurnaceModel
import ASIDyn.Dynamics14.Math.Instants
import BookIII.History.Transport

/-!
# Cascade.Port.FitTransport — the older fitting hypotheses against Book III's `TransportData` (rows A-time, A-dyn)

Checked against the UNCHANGED historical tree (`current/replay/Dynamics18`) with the Book III replay copy
`BookIII.History.Transport`.  No `sorry`, no new axiom.

Book III §5.3 leaves open *when* its hypothesis `Cascade.History.TransportData D Ev k` holds: it gives
"injective key" and "a symmetry fixing the key" as sufficient conditions and "same logs" as a necessary one.
The older source has a third, independent sufficient condition, stated on the laws:

* `ASIMath.SegFit D k` (`ASIMath.Trace`): a segment and a formed present with the start key admit a segment
  from that present with the SAME key trace;
* `ASIMath.Dynamics.OpFitAt D Ev k o` (`Dynamics01.Math.Labelled`): a step of `o` is answered, from every
  formed present with the same key, by a step of the SAME operation with the same end key.

## What is proved (real declarations on both sides)

* `fit_transport`: under `SegFit` and `OpFitAt` for every operation (and typed steps being events of `D`),
  every history restarts at every formed present with the start key, with the same end key, the same log, AND
  the same occurrence list read through the key (stamp, operation, key before, key after).  This is strictly
  more than `TransportData` asks.
* `transportData_of_fit`: hence `TransportData D Ev k`.
* `ev_of_zero_span_single`, `opFitAt_of_transportData`: conversely `TransportData` forces `OpFitAt` for every
  operation (when the present after a typed step is formed and there is an instant).  So on the event side
  the older hypothesis is exactly the content of Book III's.
* `transportData_iff_opFit_of_segFit`: under `SegFit`, `TransportData ↔ ∀ o, OpFitAt`.
* `futures_eq_of_fit`: read as an inquiry (family = formed presents, record = key, question = the set of
  futures `(log, end key)` over a span): under fitting the question is constant on every fibre of the record.
* `thermal_transportData`, `thermal_key_not_injective`: the inherited thermal junction pair of Dynamics01
  satisfies `TransportData` at its native joint key, and that key is NOT injective on formed presents
  (`xB ≠ pA₁ 0` with one key).  An instance from the historical corpus where Book III's S3 applies to a key
  that forgets something, obtained from the component laws and not from a symmetry.

* `fur_transportData_iff_opFit`: for the declared furnace (constant segments, `fur_segFit` at every key),
  `TransportData fur Ev k ↔ ∀ o, OpFitAt fur Ev k o` at every key `k`.

Not proved here: that `TransportData` implies `SegFit` (it should not: `TransportData` keeps only the end key
of a transported segment, `SegFit` the whole key trace); no separating model is given.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cascade.Port.FitTransport

open ASIMath ASIMath.Inquiry ASIMath.Dynamics Cascade.History

universe u v w z

section Generic

variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {k : V → K}

/-- **Fitting transports histories, keeping the keyed occurrence list.**  Under specified-trace segment
fitting and replay of every operation at the key, a history from `w` restarts at every formed `w'` with the
same key: same span, same end key, same timed operations, and the same occurrences read through the key. -/
theorem fit_transport (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D k)
    (he : ∀ o, OpFitAt D Ev k o) :
    ∀ {t c : T} {w z : V} (h₂ : Hist D Ev t c w z) (w' : V), D.Φ w' → k w = k w' →
      ∃ (z' : V) (h₂' : Hist D Ev t c w' z'), k z' = k z ∧ h₂'.ops = h₂.ops ∧
        h₂'.stepList.map (Step.map k) = h₂.stepList.map (Step.map k)
  | _, _, _, _, Hist.done a x hx, w', hw', hk => ⟨w', Hist.done a w' hw', hk.symm, rfl, rfl⟩
  | a, _, x, _, Hist.seg (b := b) p hab hp hx rest, w', hw', hk => by
      have hπ : k w' = k (p a) := by rw [hx]; exact hk.symm
      obtain ⟨p', hp', hpa, hag⟩ := hs hab hp w' hw' hπ
      have hb : k (p b) = k (p' b) := (hag b hab (tle_refl b)).symm
      obtain ⟨z', r', hz, hops, hsl⟩ :=
        fit_transport hEv hs he rest (p' b) (D.formed hp' b hab (tle_refl b)) hb
      exact ⟨z', Hist.seg p' hab hp' hpa r', hz, hops, hsl⟩
  | a, _, x, _, Hist.evt (z := z₁) o hE rest, w', hw', hk => by
      obtain ⟨y', hE', hy'⟩ := he o x z₁ w' hE hw' hk.symm
      obtain ⟨z', r', hz, hops, hsl⟩ :=
        fit_transport hEv hs he rest y' (D.ev_valid (hEv o _ _ hE')).2 hy'.symm
      refine ⟨z', Hist.evt o hE' r', hz, ?_, ?_⟩
      · show (a, o) :: r'.ops = (a, o) :: rest.ops
        rw [hops]
      · have e : Step.map k (⟨a, o, w', y'⟩ : Step T O V) = Step.map k ⟨a, o, x, z₁⟩ := by
          show (⟨a, o, k w', k y'⟩ : Step T O K) = ⟨a, o, k x, k z₁⟩
          rw [← hk, hy']
        show Step.map k (⟨a, o, w', y'⟩ : Step T O V) :: r'.stepList.map (Step.map k) =
          Step.map k ⟨a, o, x, z₁⟩ :: rest.stepList.map (Step.map k)
        rw [e, hsl]

/-- **The older fitting hypotheses give Book III's data-level transport.** -/
theorem transportData_of_fit (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D k)
    (he : ∀ o, OpFitAt D Ev k o) : TransportData D Ev k := by
  intro t c w w' z hw' hk h₂
  obtain ⟨z', h₂', hz, hops, -⟩ := fit_transport hEv hs he h₂ w' hw' hk
  exact ⟨z', h₂', hz, hops⟩

/-- A history over a zero span with no operation ends where it starts. -/
theorem eq_of_zero_span_no_ops : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), c ≤ a → h.ops = [] → x = y
  | _, _, _, _, Hist.done _ _ _, _, _ => rfl
  | a, c, x, y, Hist.seg (b := b) p hab hp hx rest, hca, ho => by
      have ih : p b = y := eq_of_zero_span_no_ops rest (tle_trans hca hab) ho
      have hba : b ≤ a := tle_trans (Hist.le rest) hca
      have e : a = b := tle_antisymm hab hba
      have hpb : p b = x := by rw [← e]; exact hx
      exact hpb.symm.trans ih
  | _, _, _, _, Hist.evt o hE rest, _, ho => by
      exact absurd ho (List.cons_ne_nil _ _)

/-- A history over a zero span whose log is a single operation IS a step of that operation between its
endpoints: zero-length segments do not move the present. -/
theorem ev_of_zero_span_single : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : T} {o : O},
    c ≤ a → h.ops = [(s, o)] → Ev o x y
  | _, _, _, _, Hist.done _ _ _, _, _, _, ho => absurd ho.symm (List.cons_ne_nil _ _)
  | a, c, x, y, Hist.seg (b := b) p hab hp hx rest, s, o, hca, ho => by
      have ih : Ev o (p b) y := ev_of_zero_span_single rest (tle_trans hca hab) ho
      have hba : b ≤ a := tle_trans (Hist.le rest) hca
      have e : a = b := tle_antisymm hab hba
      have hpb : p b = x := by rw [← e]; exact hx
      rw [← hpb]
      exact ih
  | a, c, x, y, Hist.evt (z := z₁) o' hE rest, s, o, hca, ho => by
      have ho' : (a, o') :: rest.ops = [(s, o)] := ho
      have h1 : (a, o') = (s, o) := List.head_eq_of_cons_eq ho'
      have h2 : rest.ops = [] := List.tail_eq_of_cons_eq ho'
      have eo : o' = o := congrArg Prod.snd h1
      have ey : z₁ = y := eq_of_zero_span_no_ops rest hca h2
      subst eo
      subst ey
      exact hE

/-- **Book III's transport forces replay of every operation at the key.** -/
theorem opFitAt_of_transportData (hΦ : ∀ o x z, Ev o x z → D.Φ z) (t₀ : T)
    (hT : TransportData D Ev k) : ∀ o, OpFitAt D Ev k o := by
  intro o x y x' hE hx' hπ
  obtain ⟨z', h₂', hz, hops⟩ :=
    hT t₀ t₀ x x' y hx' hπ.symm (Hist.evt o hE (Hist.done t₀ y (hΦ o x y hE)))
  exact ⟨z', ev_of_zero_span_single h₂' (tle_refl t₀) hops, hz⟩

/-- **Under segment fitting, Book III's transport is exactly replay of every operation.** -/
theorem transportData_iff_opFit_of_segFit (hEv : ∀ o x y, Ev o x y → D.E x y) (t₀ : T)
    (hs : SegFit D k) : TransportData D Ev k ↔ ∀ o, OpFitAt D Ev k o :=
  ⟨opFitAt_of_transportData (fun o x z h => (D.ev_valid (hEv o x z h)).2) t₀,
    transportData_of_fit hEv hs⟩

/-- **In the terms of an inquiry: the key determines the futures.**  Take the formed presents as the family,
the key as the record, and as the question the set of futures `(log, end key)` of the histories over `[t, c]`
from a present.  Under the fitting hypotheses the question is constant on every fibre of the record: two
formed presents with one key have the same set of futures. -/
theorem futures_eq_of_fit (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D k)
    (he : ∀ o, OpFitAt D Ev k o) {w w' : V} (hw : D.Φ w) (hw' : D.Φ w') (hk : k w = k w') (t c : T) :
    {f : List (T × O) × K | ∃ (z : V) (h : Hist D Ev t c w z), h.ops = f.1 ∧ k z = f.2} =
      {f : List (T × O) × K | ∃ (z : V) (h : Hist D Ev t c w' z), h.ops = f.1 ∧ k z = f.2} := by
  ext f
  constructor
  · rintro ⟨z, h, ho, hz⟩
    obtain ⟨z', h', hz', ho', -⟩ := fit_transport hEv hs he h w' hw' hk
    exact ⟨z', h', ho'.trans ho, hz'.trans hz⟩
  · rintro ⟨z, h, ho, hz⟩
    obtain ⟨z', h', hz', ho', -⟩ := fit_transport hEv hs he h w hw hk.symm
    exact ⟨z', h', ho'.trans ho, hz'.trans hz⟩

end Generic

/-! ## An instance from the historical corpus with a non-injective key -/

open ASIInterp.Dynamics.Thermal

/-- **The Dynamics01 thermal junction pair satisfies Book III's data-level transport** at its native joint
key, from the component fitting lemmas `thermal_segFit`, `thermal_opFitAt`. -/
theorem thermal_transportData :
    TransportData thermal.conn.dyn thermal.conn.SEv thermal.conn.key :=
  transportData_of_fit thermal.conn.labels thermal_segFit thermal_opFitAt

/-- ... and that key is not injective on formed presents: `xB` and the witnessed start `pA₁ 0` are distinct
formed joint presents with one key. -/
theorem thermal_key_not_injective :
    thermal.conn.dyn.Φ xB ∧ thermal.conn.dyn.Φ (pA₁ 0) ∧
      thermal.conn.key xB = thermal.conn.key (pA₁ 0) ∧ xB ≠ pA₁ 0 :=
  ⟨xB_formed, thermal.conn.dyn.formed pA₁_adm 0 (le_refl 0) zero_le_one, xB_key, xB_ne⟩

/-- **The furnace, at every key.**  The declared furnace of Dynamics12 has constant segments, so it fits
segments at every key (`fur_segFit`).  Hence for it Book III's data-level transport at a key is EXACTLY replay
of every operation at that key.  (Book III proves separately, `Cascade.History.Furnace.transportData_fur_iff`,
that this happens exactly for keys injective on formed presents.) -/
theorem fur_transportData_iff_opFit {K : Type} (k : ASIInterp.Dynamics.Furnace.Pres → K) :
    TransportData ASIInterp.Dynamics.Furnace.fur ASIInterp.Dynamics.Furnace.Ev k ↔
      ∀ o, OpFitAt ASIInterp.Dynamics.Furnace.fur ASIInterp.Dynamics.Furnace.Ev k o :=
  transportData_iff_opFit_of_segFit ASIInterp.Dynamics.Furnace.hEv (0 : ℝ)
    (ASIInterp.Dynamics.Furnace.fur_segFit k)

end Cascade.Port.FitTransport
