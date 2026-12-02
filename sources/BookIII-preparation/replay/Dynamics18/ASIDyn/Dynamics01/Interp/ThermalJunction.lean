import ASIDyn.Dynamics01.Math.SharedEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# ASIDyn.Dynamics01.Interp.ThermalJunction — two quasi-static thermal junctions joined one way

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 interpretation: a test of `ASIDyn.Dynamics01.Math.SharedEvent`, not a thermal theory.

## The declared model laws

A **junction** is a node joined to a hot-side reference temperature `ref` through an installed conductance `gh`, and
to a reservoir at temperature `0` through installed cold branches of conductances `cold`.  It also carries an
installed allowed range `[lo, hi]` for its reference.

* **Formation** (`Junction.Formed`): installed conductances positive, the reference in the installed range, and the
  quasi-static balance `gh * (ref - T) = G * T`, `G` the total cold conductance.  The junction temperature `T` is the
  re-formed part; the bearer (`Bearer`: `gh`, the individual cold branches, the range) is installed.
* **Segments** (`jDyn`): formed at every instant, the bearer constant.  The reference may vary in time.  No heat
  capacity, no rate law: the junction is at balance at every instant (quasi-static is a declared idealization).
  The segment law carries NO continuity or rate condition: any reference profile within the range is admitted, so
  a jump of the reference inside a segment is admitted too (`ThermalScope.jump_inside_segment`).  What a segment
  cannot do is change a bearer; in this model the event is forced by the initiator's installed change.
* **Operation** (`OpRel (addCold g)`): install one more cold branch of conductance `g > 0` (the guard); the
  reference is kept and the present is re-formed at the enlarged bearer.
* **One-way connector**: the first junction's temperature is the second junction's hot-side reference.  The second
  junction does not load the first.  A reciprocal model would need simultaneous laws for both and is not claimed.

## What is proved here

* Formation is determinate and solvable: `Junction.Formed.T_eq`, `solve_formed`, `Junction.Formed.eq_solve`, `formed_det`.
* The retained key `Junction.key` keeps `gh`, the TOTAL cold conductance, the range, the reference and the
  temperature.  It does not keep how the total is split among branches.  `Junction.Formed.transport`, `key_transport`: a
  formed present can be re-seated on any installed bearer with the same summary.
* `jDyn_segFit`: segments fit at the key (the new start's own bearer carries the same reference and temperature
  profile).  `op_pfit`: the operation replays at the key.  `passive_hex`, `passive_hread`: existence and readout
  fitting of the passive law.
* `thermal : OneWay …` and its consequences: `thermal_opFitAt`, `thermal_segFit`, `sev_addCold` (the shared event
  from the two local laws), `pairSeg_adm` (a joint quasi-static segment driven by a hot-side reference profile),
  `pair_formed`, `seg_passive_bearer`.
* `thermal_domKey`, `passive_hex_via_domKey`: the installed range is retained by the key and decides solvability, so
  the existence premise also follows from `Reform.hex_of_domKey`.  `passDyn_zero_span`: at one instant the passive
  dynamics is the identity.

Scope.  Idealized model with supplied laws.  Nothing is claimed about a physical junction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

noncomputable section

/-! ## Bearer, junction, formation -/

/-- What a junction bears: the installed hot conductance, the installed cold branches (each to the `0` reservoir)
and the installed allowed range of the reference. -/
@[ext] structure Bearer where
  gh : ℝ
  cold : List ℝ
  lo : ℝ
  hi : ℝ

/-- Total cold conductance. -/
def Bearer.G (β : Bearer) : ℝ := β.cold.sum

/-- The installed data are physical: positive conductances. -/
def Bearer.Inst (β : Bearer) : Prop := 0 < β.gh ∧ ∀ g ∈ β.cold, 0 < g

/-- One more cold branch installed. -/
def Bearer.add (β : Bearer) (g : ℝ) : Bearer := { β with cold := g :: β.cold }

/-- Two bearers with the same summary: hot conductance, total cold conductance and range. -/
def SameSum (β β' : Bearer) : Prop := β.gh = β'.gh ∧ β.G = β'.G ∧ β.lo = β'.lo ∧ β.hi = β'.hi

/-- A junction present: its bearer, the hot-side reference it is formed at, and its temperature. -/
@[ext] structure Junction where
  b : Bearer
  ref : ℝ
  T : ℝ

/-- **Formation**: physical installed data, reference in the installed range, quasi-static balance. -/
def Junction.Formed (x : Junction) : Prop :=
  x.b.Inst ∧ x.b.lo ≤ x.ref ∧ x.ref ≤ x.b.hi ∧ x.b.gh * (x.ref - x.T) = x.b.G * x.T

/-- The heat flow through each cold branch (a constituent response: it reads the individual branches). -/
def Junction.flows (x : Junction) : List ℝ := x.b.cold.map (fun g => g * x.T)

/-- The retained key: hot conductance, TOTAL cold conductance, range, reference, temperature. -/
@[ext] structure JKey where
  gh : ℝ
  G : ℝ
  lo : ℝ
  hi : ℝ
  ref : ℝ
  T : ℝ

def Junction.key (x : Junction) : JKey := ⟨x.b.gh, x.b.G, x.b.lo, x.b.hi, x.ref, x.T⟩

/-- The completion of a bearer at a reference. -/
def solve (β : Bearer) (r : ℝ) : Junction := ⟨β, r, β.gh * r / (β.gh + β.G)⟩

/-! ### Elementary facts -/

theorem Bearer.add_G (β : Bearer) (g : ℝ) : (β.add g).G = g + β.G := by
  show (g :: β.cold).sum = g + β.cold.sum
  exact List.sum_cons

theorem Bearer.add_inst {β : Bearer} {g : ℝ} (hg : 0 < g) (h : β.Inst) : (β.add g).Inst := by
  refine ⟨h.1, ?_⟩
  intro g' hg'
  have hg'' : g' ∈ g :: β.cold := hg'
  rcases List.mem_cons.1 hg'' with e | e
  · rw [e]
    exact hg
  · exact h.2 g' e

theorem Bearer.G_nonneg {β : Bearer} (h : β.Inst) : 0 ≤ β.G :=
  List.sum_nonneg (fun g hg => le_of_lt (h.2 g hg))

theorem Bearer.den_pos {β : Bearer} (h : β.Inst) : 0 < β.gh + β.G :=
  add_pos_of_pos_of_nonneg h.1 (Bearer.G_nonneg h)

theorem SameSum.refl (β : Bearer) : SameSum β β := ⟨rfl, rfl, rfl, rfl⟩

theorem SameSum.symm {β β' : Bearer} (h : SameSum β β') : SameSum β' β :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem SameSum.trans {β β' β'' : Bearer} (h : SameSum β β') (h' : SameSum β' β'') : SameSum β β'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem SameSum.add {β β' : Bearer} (h : SameSum β β') (g : ℝ) : SameSum (β.add g) (β'.add g) := by
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  rw [Bearer.add_G, Bearer.add_G, h.2.1]

/-- Equal keys: same summary, same reference, same temperature. -/
theorem key_eq_iff (x y : Junction) :
    x.key = y.key ↔ SameSum x.b y.b ∧ x.ref = y.ref ∧ x.T = y.T := by
  constructor
  · intro h
    exact ⟨⟨congrArg JKey.gh h, congrArg JKey.G h, congrArg JKey.lo h, congrArg JKey.hi h⟩,
      congrArg JKey.ref h, congrArg JKey.T h⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    exact JKey.ext h1 h2 h3 h4 h5 h6

/-! ### Solvable and determinate formation -/

/-- **Existence**: an installed bearer has a formed completion at every reference in its range. -/
theorem solve_formed {β : Bearer} {r : ℝ} (h : β.Inst) (h1 : β.lo ≤ r) (h2 : r ≤ β.hi) :
    (solve β r).Formed := by
  refine ⟨h, h1, h2, ?_⟩
  have hd : β.gh + β.G ≠ 0 := ne_of_gt (Bearer.den_pos h)
  have hT : β.gh * r / (β.gh + β.G) * (β.gh + β.G) = β.gh * r := div_mul_cancel₀ _ hd
  show β.gh * (r - β.gh * r / (β.gh + β.G)) = β.G * (β.gh * r / (β.gh + β.G))
  linear_combination (-1 : ℝ) * hT

/-- **The temperature is forced** by the summary and the reference. -/
theorem Junction.Formed.T_eq {x : Junction} (h : x.Formed) : x.T = x.b.gh * x.ref / (x.b.gh + x.b.G) := by
  have hd : x.b.gh + x.b.G ≠ 0 := ne_of_gt (Bearer.den_pos h.1)
  have hbal : x.b.gh * (x.ref - x.T) = x.b.G * x.T := h.2.2.2
  rw [eq_div_iff hd]
  linear_combination (-1 : ℝ) * hbal

/-- A formed junction is the completion of its bearer at its reference. -/
theorem Junction.Formed.eq_solve {x : Junction} (h : x.Formed) : x = solve x.b x.ref :=
  Junction.ext rfl rfl h.T_eq

/-- **Determinate formation.** -/
theorem formed_det (x y : Junction) (hx : x.Formed) (hy : y.Formed) (hb : y.b = x.b)
    (hr : y.ref = x.ref) : y = x := by
  rw [hx.eq_solve, hy.eq_solve, hb, hr]

/-- A formed junction has its reference in its range. -/
theorem Junction.Formed.range {x : Junction} (h : x.Formed) : x.b.lo ≤ x.ref ∧ x.ref ≤ x.b.hi := ⟨h.2.1, h.2.2.1⟩

/-- **Re-seating on another bearer with the same summary.**  The reference and temperature of a formed junction
form a junction on every installed bearer with the same summary. -/
theorem Junction.Formed.transport {z : Junction} (hz : z.Formed) {β : Bearer} (hβ : β.Inst) (hs : SameSum β z.b) :
    (⟨β, z.ref, z.T⟩ : Junction).Formed := by
  refine ⟨hβ, ?_, ?_, ?_⟩
  · show β.lo ≤ z.ref
    rw [hs.2.2.1]
    exact hz.2.1
  · show z.ref ≤ β.hi
    rw [hs.2.2.2]
    exact hz.2.2.1
  · show β.gh * (z.ref - z.T) = β.G * z.T
    rw [hs.1, hs.2.1]
    exact hz.2.2.2

/-- The re-seated junction has the same key. -/
theorem key_transport {z : Junction} {β : Bearer} (hs : SameSum β z.b) :
    (⟨β, z.ref, z.T⟩ : Junction).key = z.key :=
  (key_eq_iff _ _).2 ⟨hs, rfl, rfl⟩

/-- The temperature of a formed junction is fixed by its key's summary and reference. -/
theorem formed_T_of_sameSum {x y : Junction} (hx : x.Formed) (hy : y.Formed) (hs : SameSum y.b x.b)
    (hr : y.ref = x.ref) : y.T = x.T := by
  rw [hy.T_eq, hx.T_eq, hs.1, hs.2.1, hr]

/-! ## Dynamics -/

/-- The junction segment law: formed at every instant, bearer constant on the segment. -/
def jLaw : ILaw ℝ Junction := ILaw.inf (Throughout Junction.Formed) (ConstOn Junction.b)

/-- Junction dynamics with a supplied event relation: segments obey `jLaw`. -/
def jDyn (E : Junction → Junction → Prop) (hE : ∀ {x y : Junction}, E x y → x.Formed ∧ y.Formed) :
    Dyn ℝ Junction :=
  Dyn.ofFormation Junction.Formed (ConstOn Junction.b) E (fun a x _ => constOn_unit Junction.b a x) hE

theorem jDyn_L (E : Junction → Junction → Prop) (hE : ∀ {x y : Junction}, E x y → x.Formed ∧ y.Formed) :
    (jDyn E hE).L = jLaw := rfl

theorem jLaw_adm_iff (a b : ℝ) (p : ℝ → Junction) :
    jLaw.Adm a b p ↔
      (∀ t, a ≤ t → t ≤ b → (p t).Formed) ∧ ∀ t, a ≤ t → t ≤ b → (p t).b = (p a).b :=
  Iff.rfl

/-- **A quasi-static segment** of an installed bearer driven by any reference profile within its range. -/
theorem quasi_adm {β : Bearer} (hβ : β.Inst) {a b : ℝ} (r : ℝ → ℝ)
    (hr : ∀ t, a ≤ t → t ≤ b → β.lo ≤ r t ∧ r t ≤ β.hi) :
    jLaw.Adm a b (fun t => solve β (r t)) :=
  ⟨fun t h1 h2 => solve_formed hβ (hr t h1 h2).1 (hr t h1 h2).2, fun _ _ _ => rfl⟩

/-- **Segments fit at the key.**  From a formed start with the same key, the start's own bearer carries the same
reference and temperature profile. -/
theorem jDyn_segFit (E : Junction → Junction → Prop) (hE : ∀ {x y : Junction}, E x y → x.Formed ∧ y.Formed) :
    SegFit (jDyn E hE) Junction.key := by
  intro a c p hac hp x' hx' hπ
  have hsa : SameSum x'.b (p a).b := ((key_eq_iff _ _).1 hπ).1
  have hst : ∀ t, a ≤ t → t ≤ c → SameSum x'.b (p t).b := by
    intro t h1 h2
    rw [hp.2 t h1 h2]
    exact hsa
  refine ⟨fun t => ⟨x'.b, (p t).ref, (p t).T⟩, ⟨?_, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro t h1 h2
    exact (hp.1 t h1 h2).transport hx'.1 (hst t h1 h2)
  · exact Junction.ext rfl ((key_eq_iff _ _).1 hπ).2.1.symm ((key_eq_iff _ _).1 hπ).2.2.symm
  · intro t h1 h2
    exact key_transport (hst t h1 h2)

/-! ## The typed operation of the initiating junction -/

/-- Operations: install one more cold branch of the given conductance. -/
inductive JOp
  | addCold (g : ℝ)

/-- **The local operation.**  Guard: the new conductance is positive.  Update: the branch is installed, the
reference is kept, and the present is re-formed at the enlarged bearer. -/
def OpRel : JOp → Junction → Junction → Prop
  | JOp.addCold g, x, y => 0 < g ∧ x.Formed ∧ y.Formed ∧ y.b = x.b.add g ∧ y.ref = x.ref

theorem OpRel.formed {o : JOp} {x y : Junction} (h : OpRel o x y) : x.Formed ∧ y.Formed := by
  cases o with
  | addCold g => exact ⟨h.2.1, h.2.2.1⟩

/-- The operation exists from every formed present: the enlarged bearer is solvable at the kept reference. -/
theorem op_intro {g : ℝ} (hg : 0 < g) {x : Junction} (hx : x.Formed) :
    OpRel (JOp.addCold g) x (solve (x.b.add g) x.ref) :=
  ⟨hg, hx, solve_formed (Bearer.add_inst hg hx.1) hx.2.1 hx.2.2.1, rfl, rfl⟩

/-- The successor of the operation is forced. -/
theorem op_det {g : ℝ} {x y : Junction} (h : OpRel (JOp.addCold g) x y) : y = solve (x.b.add g) x.ref := by
  obtain ⟨-, -, hy, hb, hr⟩ := h
  rw [hy.eq_solve, hb, hr]

/-- **The operation replays at the key**: its guard reads only the operand, and the update of the summary is
decided by the summary. -/
theorem op_pfit (o : JOp) : PFit Junction.Formed OpRel Junction.key o := by
  cases o with
  | addCold g =>
    intro x y x' hA _ _ hx' hπ
    obtain ⟨hg, -, hy, hb, hr⟩ := hA
    obtain ⟨hs, hrf, -⟩ := (key_eq_iff _ _).1 hπ
    have hs' : SameSum (x'.b.add g) y.b := by
      rw [hb]
      exact hs.add g
    have hf : (⟨x'.b.add g, y.ref, y.T⟩ : Junction).Formed :=
      hy.transport (Bearer.add_inst hg hx'.1) hs'
    exact ⟨⟨x'.b.add g, y.ref, y.T⟩, ⟨hg, hx', hf, rfl, hr.trans hrf.symm⟩, hf, key_transport hs'⟩

theorem opEv_formed {x y : Junction} (h : ∃ o, OpRel o x y) : x.Formed ∧ y.Formed := by
  obtain ⟨o, h⟩ := h
  exact h.formed

theorem noEv_formed {x y : Junction} (h : False) : x.Formed ∧ y.Formed := h.elim

/-- The initiating junction: its events are the operations. -/
def initDyn : Dyn ℝ Junction := jDyn (fun x y => ∃ o, OpRel o x y) opEv_formed

/-- The passive junction: it has no events of its own. -/
def passDyn : Dyn ℝ Junction := jDyn (fun _ _ => False) noEv_formed

theorem initDyn_segFit : SegFit initDyn Junction.key := jDyn_segFit _ opEv_formed

theorem passDyn_segFit : SegFit passDyn Junction.key := jDyn_segFit _ noEv_formed

/-! ## The one-way pair -/

/-- The passive account of a junction: it bears its `Bearer` and is formed at its hot-side reference. -/
def jReform : Reform Junction Bearer ℝ where
  bearer := Junction.b
  ref := Junction.ref

/-- **Two junctions, joined one way**: the first junction's temperature is the second's hot-side reference. -/
def thermal : OneWay Junction Junction JKey JKey JOp Bearer ℝ where
  D₁ := initDyn
  D₂ := passDyn
  π₁ := Junction.key
  π₂ := Junction.key
  Op := OpRel
  op_ev := fun o _ _ h => ⟨o, h⟩
  F := jReform
  out := JKey.T
  rin := JKey.ref
  rin_ref := fun _ => rfl

theorem thermal_sup (x : Junction) : thermal.sup x = x.T := rfl

/-- Passive formation is determinate (the identity-response premise holds). -/
theorem thermal_det : thermal.F.Det thermal.D₂.Φ := formed_det

/-- **Existence for the passive law at the transported input**: the new start's own bearer has the same summary, so
the witnessed new reference lies in its range and the witnessed temperature balances it. -/
theorem passive_hex (x y x' : Junction) (h : jReform.Re Junction.Formed x y) (hx' : x'.Formed)
    (hπ : x'.key = x.key) : jReform.Solv Junction.Formed x'.b y.ref := by
  have hs : SameSum x'.b y.b := by
    have hb : y.b = x.b := h.2.2
    rw [hb]
    exact ((key_eq_iff _ _).1 hπ).1
  exact ⟨⟨x'.b, y.ref, y.T⟩, h.2.1.transport hx'.1 hs, rfl, rfl⟩

/-- **The retained range decides solvability**: a formed junction's bearer can be formed at `r` exactly when `r`
lies in the range kept by its key.  The range test is retained, not hidden. -/
theorem thermal_domKey (x : Junction) (hx : x.Formed) (r : ℝ) :
    jReform.Solv Junction.Formed (jReform.bearer x) r ↔ x.key.lo ≤ r ∧ r ≤ x.key.hi := by
  constructor
  · rintro ⟨y, hy, hb, hr⟩
    have hb' : y.b = x.b := hb
    have hr' : y.ref = r := hr
    have h := hy.range
    rw [hb', hr'] at h
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨solve x.b r, solve_formed hx.1 h1 h2, rfl, rfl⟩

/-- The existence premise through the retained domain (`Reform.hex_of_domKey`). -/
theorem passive_hex_via_domKey (x y x' : Junction) (h : jReform.Re Junction.Formed x y) (hx' : x'.Formed)
    (hπ : x'.key = x.key) : jReform.Solv Junction.Formed x'.b y.ref :=
  Reform.hex_of_domKey (F := jReform) (Φ := Junction.Formed) (π := Junction.key)
    (dom := fun k r => k.lo ≤ r ∧ r ≤ k.hi) thermal_domKey x y x' h hx' hπ

/-- **Readout fitting for the passive law**: the key after re-formation is fixed by the key before and the new
reference. -/
theorem passive_hread (x y x' y' : Junction) (h : jReform.Re Junction.Formed x y)
    (h' : jReform.Re Junction.Formed x' y') (hπ : x'.key = x.key) (hr : y'.ref = y.ref) :
    y'.key = y.key := by
  have hb : y.b = x.b := h.2.2
  have hb' : y'.b = x'.b := h'.2.2
  have hs : SameSum y'.b y.b := by
    rw [hb, hb']
    exact ((key_eq_iff _ _).1 hπ).1
  exact (key_eq_iff _ _).2 ⟨hs, hr, formed_T_of_sameSum h.2.1 h'.2.1 hs hr⟩

/-- **Replay of every operation at the joint key**, from the component premises. -/
theorem thermal_opFitAt (o : JOp) : OpFitAt thermal.conn.dyn thermal.conn.SEv thermal.conn.key o :=
  thermal.opFitAt (op_pfit o) passive_hex passive_hread

/-- Joint segment fitting from the two junctions' segment fitting. -/
theorem thermal_segFit : SegFit thermal.conn.dyn thermal.conn.key :=
  Conn.segFit (S := thermal.conn) initDyn_segFit passDyn_segFit

/-- Joint formation, unfolded: both formed and the passive reference is the initiator's temperature. -/
theorem thermal_Φ_iff (x : Junction × Junction) :
    thermal.conn.Φ x ↔ x.1.Formed ∧ x.2.Formed ∧ x.2.ref = x.1.T :=
  thermal.Φ_iff x

/-- **The shared event from the two local laws.**  From a formed connected pair, installing a cold branch `g > 0`
on the initiator re-forms it at its kept reference; if the initiator's NEW temperature lies in the passive junction's
installed range, the passive junction re-forms on its own bearer at that temperature. -/
theorem sev_addCold {g : ℝ} (hg : 0 < g) {x : Junction × Junction} (hx : thermal.conn.Φ x)
    (hlo : x.2.b.lo ≤ (solve (x.1.b.add g) x.1.ref).T) (hhi : (solve (x.1.b.add g) x.1.ref).T ≤ x.2.b.hi) :
    thermal.conn.SEv (JOp.addCold g) x
      (solve (x.1.b.add g) x.1.ref, solve x.2.b (solve (x.1.b.add g) x.1.ref).T) := by
  obtain ⟨h1, h2, h3⟩ := (thermal_Φ_iff x).1 hx
  exact (thermal.sev_iff (JOp.addCold g) x _).2
    ⟨op_intro hg h1, ⟨h2, solve_formed h2.1 hlo hhi, rfl⟩, h3, rfl⟩

/-- **A joint quasi-static segment** driven by a hot-side reference profile `h`: the initiator at balance with
`h t`, the passive junction at balance with the initiator's temperature, connected at every instant. -/
def pairSeg (βi βp : Bearer) (h : ℝ → ℝ) : ℝ → Junction × Junction :=
  fun t => (solve βi (h t), solve βp (solve βi (h t)).T)

theorem pairSeg_adm {βi βp : Bearer} (hi : βi.Inst) (hp : βp.Inst) {a b : ℝ} (h : ℝ → ℝ)
    (hri : ∀ t, a ≤ t → t ≤ b → βi.lo ≤ h t ∧ h t ≤ βi.hi)
    (hrp : ∀ t, a ≤ t → t ≤ b → βp.lo ≤ (solve βi (h t)).T ∧ (solve βi (h t)).T ≤ βp.hi) :
    thermal.conn.dyn.L.Adm a b (pairSeg βi βp h) :=
  ⟨quasi_adm hi h hri, quasi_adm hp (fun t => (solve βi (h t)).T) hrp, fun _ _ _ => rfl⟩

/-- A formed connected pair of completions: the initiator at reference `h`, the passive junction at the
initiator's temperature. -/
theorem pair_formed {βi βp : Bearer} (hi : βi.Inst) (hp : βp.Inst) {h r : ℝ} (h1 : βi.lo ≤ h)
    (h2 : h ≤ βi.hi) (h3 : βp.lo ≤ r) (h4 : r ≤ βp.hi) (hc : r = (solve βi h).T) :
    thermal.conn.Φ (solve βi h, solve βp r) :=
  (thermal_Φ_iff _).2 ⟨solve_formed hi h1 h2, solve_formed hp h3 h4, hc⟩

/-- **At one instant the passive dynamics is the identity**: it has no events, and a zero-span segment is one
present. -/
theorem passDyn_zero_span {a c : ℝ} {x y : Junction} (r : Run passDyn a c x y) (hac : a = c) : y = x := by
  induction r with
  | @seg a b p hab hp =>
    subst hac
    rfl
  | @ev a x y hE => exact hE.elim
  | @seq a b c x y z r₁ r₂ ih₁ ih₂ =>
    have hab : a = b := le_antisymm r₁.le (by rw [hac]; exact r₂.le)
    have hbc : b = c := by rw [← hab]; exact hac
    rw [ih₂ hbc, ih₁ hab]

/-- On a joint segment the passive bearer is constant. -/
theorem seg_passive_bearer {a b : ℝ} {p : ℝ → Junction × Junction} (hp : thermal.conn.dyn.L.Adm a b p)
    {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : (p t).2.b = (p a).2.b :=
  hp.2.1.2 t h1 h2

end

end ASIInterp.Dynamics.Thermal
