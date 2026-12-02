import BookIII.History.Keyed
import Cascade.Agreement

/-!
# BookIII.History.TransportCriterion — when a continuation restarts at a present with the same key (O5 settled)

`Cascade.History.TransportData D Ev k` asks two things of every continuation restarted at a formed present with
the same key: the same timed operations AND the same ending key.  The first return proved that it forces
presents with equal keys to admit the same logs (`transportData_necessary`) and asked (open problem O5) whether
that is enough.  It is not, and the exact condition is found.

**The counterexample, in the real history type** (namespace `Three`).  Three formed presents `A`, `B`, `C`,
constant segments of any length, one always-enabled operation: `A ↦ A`, `B ↦ C`, `C ↦ C`.  Keys `A, B ↦ 0`,
`C ↦ 1`.
* `Three.logs_transport` — every history from any present is matched, log for log, by a history from any other
  present: the necessary condition holds for every pair of starts.
* `Three.one_step_end_keys` — from `A` and from `B`, which share key `0`, the one-operation log at time `0`
  ends at keys `0` and `1`, for EVERY history with that log.
* `Three.not_transportData` — so `TransportData` fails; `Three.necessary_not_sufficient` states the refutation
  of the converse of `transportData_necessary`, in the deterministic constant-segment case.
* `Three.joint_differs_marginals_agree` — over `[0, 0]` the one-operation log is attainable from `A` and from
  `B`; the PAIR (that log, ending key `0`) is attainable from `A` only.

**The exact criterion.**  `KeySim D Ev k`: equality of keys is a simulation on formed presents — whenever `w`,
`w'` are formed with one key and `o` takes `w` to `y`, `o` takes `w'` to some `y'` with the key of `y`.
* `transportData_of_keySim` — sufficient, when events relate formed presents, a formed present may wait over any
  span (`hwait`), and the key is kept along segments (`hkseg`).
* `keySim_of_transportData` — necessary, when segments do not move the present.
* `transportData_iff_keySim` — hence exact for constant-segment dynamics with free waiting.  This is a LOCAL
  test: one operation, one pair of presents.
* Deterministic partial updates (`Ev o x y ↔ Φ x ∧ G o x ∧ y = step o x`): `keySim_iff_guard_and_key` — on each
  formed key class the enabled operations agree, and each enabled operation takes equal keys to equal keys.
  Total updates: `keySim_iff_key_total`.
* The induced update on keys: `keyCongr_iff_descends` (directly) and `keyCongr_iff_respects` (through
  `Cascade.Agreement.respects_iff_descends` on the formed presents).  No premise is needed for keys outside the
  realized image; there the induced update is simply not determined (`Three.descended_update_not_unique`
  shows two updates that agree on realized keys and differ elsewhere).

**The general relational statement** is the unfolding `transportData_iff_contRel_sub`: transport at a key holds
exactly when presents with one key have the same JOINT set of attainable (timed log, ending key) pairs
(`contRel`).  It is a restatement, not a test; it is what remains when segments move the present and no
one-step criterion is available.

**Scope.**  Reachability: `TransportData` quantifies over ALL formed presents with one key, reached or not, and
so does `KeySim`; `transportDataOn_of_keySimOn` is the version relative to a set of presents closed under the
operations (for instance the reachable ones).  Formation: the restart present must be formed; the original
start is formed because it starts a history.  Span: the restart must be allowed to wait wherever the original
waited (`hwait`); without it the furnace-style argument has nothing to copy the segments with.

**Regressions** (namespace `Furnace`): `Furnace.keySim_iff_transport`, `Furnace.not_keySim_burner`,
`Furnace.keySim_noBlower` — the criterion reproduces the first return's two furnace results: the distinguishing
operations refute it for any key that forgets a formed distinction, and it holds for the inert blower.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v w z

section Criterion
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **Equality of keys is a simulation on the presents of `R`.** -/
def KeySimOn (R : V → Prop) (Ev : O → V → V → Prop) (k : V → K) : Prop :=
  ∀ (o : O) (w w' y : V), R w → R w' → k w = k w' → Ev o w y → ∃ y', Ev o w' y' ∧ k y' = k y

/-- **Equality of keys is a simulation on formed presents.** -/
def KeySim (D : Dyn T V) (Ev : O → V → V → Prop) (k : V → K) : Prop := KeySimOn D.Φ Ev k

/-- Transport relative to a set of presents. -/
def TransportDataOn (R : V → Prop) (D : Dyn T V) (Ev : O → V → V → Prop) (k : V → K) : Prop :=
  ∀ (t c : T) (w w' z : V), R w → R w' → k w = k w' → ∀ h₂ : Hist D Ev t c w z,
    ∃ (z' : V) (h₂' : Hist D Ev t c w' z'), k z' = k z ∧ h₂'.ops = h₂.ops

/-- **Sufficiency, relative to a closed set of presents.**  If `R` consists of formed presents, is closed under
the typed steps and under segments, a present of `R` may wait over any span, the key is kept along segments,
and equality of keys is a simulation on `R`, then every continuation from a present of `R` restarts at any
present of `R` with the same key, with the same timed operations and the same ending key. -/
theorem transportDataOn_of_keySimOn {R : V → Prop} (k : V → K)
    (hstep : ∀ o x y, R x → Ev o x y → R y)
    (hsegR : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → R (p a) → R (p b))
    (hwait : ∀ x, R x → ∀ a b : T, a ≤ b → D.L.Adm a b (fun _ => x))
    (hkseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → k (p b) = k (p a))
    (hRΦ : ∀ x, R x → D.Φ x) (hsim : KeySimOn R Ev k) : TransportDataOn R D Ev k := by
  intro t c w w' z hw hw' hk h₂
  induction h₂ generalizing w' with
  | done a x hx => exact ⟨w', Hist.done a w' (hRΦ w' hw'), hk.symm, rfl⟩
  | @seg a b c x y p hab hp hx rest ih =>
    have hRb : R (p b) := hsegR hab hp (hx ▸ hw)
    have hkb : k (p b) = k w' := (hkseg hab hp).trans ((congrArg k hx).trans hk)
    obtain ⟨z', h', hz, hops⟩ := ih w' hRb hw' hkb
    exact ⟨z', Hist.seg (fun _ => w') hab (hwait w' hw' a b hab) rfl h', hz, hops⟩
  | @evt a c x m y o hE rest ih =>
    obtain ⟨m', hE', hkm⟩ := hsim o x w' m hw hw' hk hE
    obtain ⟨z', h', hz, hops⟩ := ih m' (hstep o x m hw hE) (hstep o w' m' hw' hE') hkm.symm
    exact ⟨z', Hist.evt o hE' h', hz, congrArg (fun l => (a, o) :: l) hops⟩

/-- **Sufficiency.**  When events relate formed presents, a formed present may wait over any span and the key is
kept along segments, a key whose equality is a simulation on formed presents transports continuations. -/
theorem transportData_of_keySim (k : V → K) (hΦ : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hwait : ∀ x, D.Φ x → ∀ a b : T, a ≤ b → D.L.Adm a b (fun _ => x))
    (hkseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → k (p b) = k (p a))
    (hsim : KeySim D Ev k) : TransportData D Ev k := by
  intro t c w w' z hw' hk h₂
  exact transportDataOn_of_keySimOn (R := D.Φ) k (fun o x y _ hE => (hΦ o x y hE).2)
    (fun hab hp _ => D.formed hp _ hab (tle_refl _)) hwait hkseg (fun _ hx => hx) hsim t c w w' z
    (Hist.start_formed (fun o x y hE => (hΦ o x y hE).1) h₂) hw' hk h₂

/-- **Necessity.**  When segments do not move the present, transport at a key makes equality of keys a
simulation on formed presents: restart the one-operation continuation. -/
theorem keySim_of_transportData (k : V → K) (hD : SegmentsConstant D) (hΦ : ∀ o x y, Ev o x y → D.Φ y) (t₀ : T)
    (hT : TransportData D Ev k) : KeySim D Ev k := by
  intro o w w' y _ hw' hk hE
  obtain ⟨z', h', hz, hops⟩ := hT t₀ t₀ w w' y hw' hk (Hist.evt o hE (Hist.done t₀ y (hΦ o w y hE)))
  have hc := stepChain_ops hD h'
  rw [hops] at hc
  obtain ⟨y', hE', hy'⟩ := hc
  have e : y' = z' := hy'
  exact ⟨y', hE', by rw [e]; exact hz⟩

/-- **The exact criterion**, for dynamics whose segments do not move the present and in which a formed present
may wait over any span: transport at a key holds iff equality of keys is a simulation on formed presents. -/
theorem transportData_iff_keySim (k : V → K) (hD : SegmentsConstant D) (hΦ : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hwait : ∀ x, D.Φ x → ∀ a b : T, a ≤ b → D.L.Adm a b (fun _ => x)) (t₀ : T) :
    TransportData D Ev k ↔ KeySim D Ev k :=
  ⟨keySim_of_transportData k hD (fun o x y hE => (hΦ o x y hE).2) t₀,
    transportData_of_keySim k hΦ hwait
      (fun {_ b _} hab hp => congrArg k (hD hp b hab (tle_refl b)))⟩

/-! ## Deterministic updates: guards and keys -/

/-- **Partial deterministic updates.**  When `o` is enabled at a formed `x` exactly if `G o x`, and then takes it
to `step o x`: equality of keys is a simulation iff on each formed key class the enabled operations agree and
each enabled operation takes equal keys to equal keys. -/
theorem keySim_iff_guard_and_key (k : V → K) (G : O → V → Prop) (step : O → V → V)
    (hEv : ∀ o x y, Ev o x y ↔ D.Φ x ∧ G o x ∧ y = step o x) :
    KeySim D Ev k ↔ ∀ o w w', D.Φ w → D.Φ w' → k w = k w' →
      (G o w ↔ G o w') ∧ (G o w → k (step o w) = k (step o w')) := by
  constructor
  · intro hsim o w w' hw hw' hk
    have fwd : ∀ u u', D.Φ u → D.Φ u' → k u = k u' → G o u → G o u' ∧ k (step o u') = k (step o u) := by
      intro u u' hu hu' hkk hG
      obtain ⟨y', hE', hky⟩ := hsim o u u' (step o u) hu hu' hkk ((hEv o u _).2 ⟨hu, hG, rfl⟩)
      obtain ⟨-, hG', rfl⟩ := (hEv o u' y').1 hE'
      exact ⟨hG', hky⟩
    exact ⟨⟨fun hG => (fwd w w' hw hw' hk hG).1, fun hG => (fwd w' w hw' hw hk.symm hG).1⟩,
      fun hG => (fwd w w' hw hw' hk hG).2.symm⟩
  · intro h o w w' y hw hw' hk hE
    obtain ⟨-, hG, rfl⟩ := (hEv o w y).1 hE
    obtain ⟨hiff, hkey⟩ := h o w w' hw hw' hk
    exact ⟨step o w', (hEv o w' _).2 ⟨hw', hiff.1 hG, rfl⟩, (hkey hG).symm⟩

/-- **Total deterministic updates**: every operation is enabled at every formed present.  The criterion is that
each operation preserves equality of keys on formed presents. -/
theorem keySim_iff_key_total (k : V → K) (step : O → V → V) (hEv : ∀ o x y, Ev o x y ↔ D.Φ x ∧ y = step o x) :
    KeySim D Ev k ↔ ∀ o w w', D.Φ w → D.Φ w' → k w = k w' → k (step o w) = k (step o w') := by
  rw [keySim_iff_guard_and_key k (fun _ _ => True) step
    (fun o x y => (hEv o x y).trans ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)]
  exact ⟨fun h o w w' hw hw' hk => (h o w w' hw hw' hk).2 trivial,
    fun h o w w' hw hw' hk => ⟨Iff.rfl, fun _ => h o w w' hw hw' hk⟩⟩

/-- **A key-preserving step induces an update on key values.**  Nothing is assumed about keys no formed present
has; there the update is not determined by the step. -/
theorem keyCongr_iff_descends (k : V → K) (f : V → V) :
    (∀ w w', D.Φ w → D.Φ w' → k w = k w' → k (f w) = k (f w')) ↔
      ∃ F : K → K, ∀ x, D.Φ x → k (f x) = F (k x) := by
  constructor
  · intro h
    classical
    refine ⟨fun κ => if hκ : ∃ x, D.Φ x ∧ k x = κ then k (f hκ.choose) else κ, fun x hx => ?_⟩
    have hκ : ∃ x', D.Φ x' ∧ k x' = k x := ⟨x, hx, rfl⟩
    simp only [hκ, dite_true]
    exact h x hκ.choose hx hκ.choose_spec.1 hκ.choose_spec.2.symm
  · rintro ⟨F, hF⟩ w w' hw hw' hk
    rw [hF w hw, hF w' hw', hk]

end Criterion

/-! ## The general relational statement: the joint set of attainable pairs -/

section Joint
variable {T V K O : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **The attainable (timed log, ending key) pairs.**  Transport at a key is exactly: formed presents with one
key have the same joint set of attainable pairs, over every span.  This unfolds the definition; it is the
statement available when segments move the present. -/
theorem transportData_iff_contRel_sub (k : V → K) (hΦ : ∀ o x y, Ev o x y → D.Φ x) :
    TransportData D Ev k ↔ ∀ (t c : T) (w w' : V), D.Φ w → D.Φ w' → k w = k w' →
      ∀ lκ, contRel D Ev k t c w lκ → contRel D Ev k t c w' lκ := by
  constructor
  · rintro hT t c w w' - hw' hk lκ ⟨z, h, e, hκ⟩
    obtain ⟨z', h', hz, hops⟩ := hT t c w w' z hw' hk h
    exact ⟨z', h', hops.trans e, hz.trans hκ⟩
  · intro h t c w w' z hw' hk h₂
    obtain ⟨z', h', e, hκ⟩ := h t c w w' (Hist.start_formed hΦ h₂) hw' hk (h₂.ops, k z) ⟨z, h₂, rfl, rfl⟩
    exact ⟨z', h', hκ, e⟩

end Joint

/-! ## The link to Book I: a step that respects agreement descends -/

section Agreement
variable {T V K : Type} [LE T] {D : Dyn T V}

/-- **Key-preservation is Book I's "respects agreement"**, read on the formed presents with the key as the
one observation.  By `Cascade.Agreement.respects_iff_descends` such a step descends to an operation on views. -/
theorem keyCongr_iff_respects (k : V → K) (f : V → V) (hf : ∀ x, D.Φ x → D.Φ (f x)) :
    (∀ w w', D.Φ w → D.Φ w' → k w = k w' → k (f w) = k (f w')) ↔
      Cascade.Agreement.Respects (fun (_ : Unit) (x : {x // D.Φ x}) => k x.1)
        (fun x => (⟨f x.1, hf x.1 x.2⟩ : {x // D.Φ x})) := by
  constructor
  · intro h m m' hag _
    exact h m.1 m'.1 m.2 m'.2 (hag ())
  · intro h w w' hw hw' hk
    exact h ⟨w, hw⟩ ⟨w', hw'⟩ (fun _ => hk) ()

end Agreement

/-! ## The three-state counterexample -/

namespace Three

/-- Three presents. -/
inductive P where
  | A | B | C
  deriving DecidableEq

/-- The one operation: `A ↦ A`, `B ↦ C`, `C ↦ C`. -/
def step : P → P
  | P.A => P.A
  | P.B => P.C
  | P.C => P.C

/-- The reported key: `A, B ↦ 0`, `C ↦ 1`. -/
def key : P → ℕ
  | P.A => 0
  | P.B => 0
  | P.C => 1

/-- The typed step of the one operation: always enabled. -/
def Ev3 : Unit → P → P → Prop := fun _ x y => y = step x

/-- The dynamics: every present formed, segments constant, of any length. -/
noncomputable def three : Dyn ℝ P :=
  Dyn.ofFormation (fun _ => True) (ConstOn fun x : P => x) (fun x y => ∃ o, Ev3 o x y)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

theorem three_segmentsConstant : SegmentsConstant three := fun hp t h1 h2 => hp.2 t h1 h2

theorem three_wait (x : P) (a b : ℝ) : three.L.Adm a b (fun _ => x) := ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩

/-- **Every timed log transports**: with the trivial key the simulation is immediate, so a history from any
present is matched, log for log, by a history from any other present. -/
theorem logs_transport : TransportData three Ev3 (fun _ : P => ()) :=
  transportData_of_keySim (D := three) (fun _ : P => ()) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    (fun x _ a b _ => three_wait x a b) (fun _ _ => rfl)
    (fun _ _ w' _ _ _ _ _ => ⟨step w', rfl, rfl⟩)

/-- The necessary condition of `transportData_necessary` holds between every two presents. -/
theorem same_logs {t c : ℝ} {w z : P} (w' : P) (h : Hist three Ev3 t c w z) :
    ∃ (z' : P) (h' : Hist three Ev3 t c w' z'), h'.ops = h.ops := by
  obtain ⟨z', h', -, hops⟩ := logs_transport t c w w' z trivial rfl h
  exact ⟨z', h', hops⟩

/-- One operation at time `0` from `A`. -/
noncomputable def oneFromA : Hist three Ev3 0 0 P.A P.A := Hist.evt () rfl (Hist.done 0 P.A trivial)

/-- **The failed ending-key equality.**  `A` and `B` share key `0`.  Every history from `A` over `[0, 0]` whose
log is the one operation ends at key `0`; every such history from `B` ends at key `1`. -/
theorem one_step_end_keys :
    key P.A = key P.B ∧ oneFromA.ops = [((0 : ℝ), ())] ∧
      (∀ (z : P) (h : Hist three Ev3 0 0 P.A z), h.ops = [((0 : ℝ), ())] → key z = 0) ∧
      (∀ (z : P) (h : Hist three Ev3 0 0 P.B z), h.ops = [((0 : ℝ), ())] → key z = 1) := by
  refine ⟨rfl, rfl, fun z h hops => ?_, fun z h hops => ?_⟩
  · have hc := stepChain_ops three_segmentsConstant h
    rw [hops] at hc
    obtain ⟨y, hE, hy⟩ := hc
    have e1 : y = step P.A := hE
    have e2 : y = z := hy
    rw [← e2, e1]; rfl
  · have hc := stepChain_ops three_segmentsConstant h
    rw [hops] at hc
    obtain ⟨y, hE, hy⟩ := hc
    have e1 : y = step P.B := hE
    have e2 : y = z := hy
    rw [← e2, e1]; rfl

/-- **Transport fails at the key.** -/
theorem not_transportData : ¬ TransportData three Ev3 key := by
  intro hT
  obtain ⟨z', h', hz, hops⟩ := hT 0 0 P.A P.B P.A trivial rfl oneFromA
  have := one_step_end_keys.2.2.2 z' h' hops
  rw [this] at hz
  exact absurd hz (by decide)

/-- **O5 refuted.**  Presents with equal keys admit the same timed logs over every span, and transport at the
key fails: the necessary condition of `transportData_necessary` is not sufficient, even for one total
deterministic operation and constant segments. -/
theorem necessary_not_sufficient :
    (∀ (t c : ℝ) (w w' z : P), key w = key w' → ∀ h : Hist three Ev3 t c w z,
        ∃ (z' : P) (h' : Hist three Ev3 t c w' z'), h'.ops = h.ops) ∧ ¬ TransportData three Ev3 key :=
  ⟨fun _ _ _ w' _ _ h => same_logs w' h, not_transportData⟩

/-- The local test sees it: the operation does not preserve equality of keys. -/
theorem not_keySim : ¬ KeySim three Ev3 key := fun h =>
  not_transportData ((transportData_iff_keySim key three_segmentsConstant (fun _ _ _ _ => ⟨trivial, trivial⟩)
    (fun x _ a b _ => three_wait x a b) 0).2 h)

/-- **The log alone is attainable from both; the pair is not.**  Over `[0, 0]` the pair (one-operation log,
ending key `0`) is attainable from `A` and not from `B`, although the one-operation log is attainable from `B`
(with ending key `1`).  Keeping the logs and the ending keys as two separate sets loses exactly this. -/
theorem joint_differs_marginals_agree :
    contRel three Ev3 key 0 0 P.A ([((0 : ℝ), ())], 0) ∧ ¬ contRel three Ev3 key 0 0 P.B ([((0 : ℝ), ())], 0) ∧
      (∃ κ, contRel three Ev3 key 0 0 P.B ([((0 : ℝ), ())], κ)) := by
  refine ⟨⟨P.A, oneFromA, rfl, rfl⟩, ?_, ⟨1, P.C, Hist.evt () rfl (Hist.done 0 P.C trivial), rfl, rfl⟩⟩
  rintro ⟨z, h, hops, hκ⟩
  have := one_step_end_keys.2.2.2 z h hops
  rw [this] at hκ
  exact absurd hκ (by decide)

/-- The key `2` is realized by no present, and an induced key update is not determined there: the coarser key
"is it `C`" is preserved by the step, and two updates that agree on its realized values `0, 1` and differ at
`2` both describe it. -/
theorem descended_update_not_unique :
    ∃ F F' : ℕ → ℕ, (∀ x : P, key (step (step x)) = F (key (step x))) ∧
      (∀ x : P, key (step (step x)) = F' (key (step x))) ∧ F 2 ≠ F' 2 :=
  ⟨fun n => n, fun n => if n = 2 then 0 else n, fun x => by cases x <;> rfl, fun x => by cases x <;> rfl,
    by decide⟩

end Three

/-! ## Regressions: the furnace -/

namespace Furnace

open ASIInterp.Dynamics.Furnace

/-- **For the furnace the criterion is exact**: transport at a key holds iff equality of keys is a simulation on
formed presents. -/
theorem keySim_iff_transport {K : Type} (k : Pres → K) : TransportData fur Ev k ↔ KeySim fur Ev k :=
  transportData_iff_keySim k fur_segmentsConstant (fun _ _ _ h => ev_formed h) (fun _ hx a b _ => persist hx a b) 0

/-- The burner key fails the local test (regression of `not_transportData_burner`): some operation is enabled
at one of two formed presents with the same burner reading and not at the other. -/
theorem not_keySim_burner : ¬ KeySim fur Ev (fun x : Pres => x.burner) := fun h =>
  not_transportData_burner ((keySim_iff_transport _).2 h)

/-- The inert blower passes it (regression of `transportData_noBlower`), with the blower operations removed. -/
theorem keySim_noBlower : KeySim fur EvNoBlower noBlowerKey :=
  keySim_of_transportData noBlowerKey fur_segmentsConstant (fun _ _ _ h => (ev_formed h.1).2) 0
    transportData_noBlower

end Furnace

end Cascade.History
