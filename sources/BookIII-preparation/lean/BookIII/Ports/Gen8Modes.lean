import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Gen8Modes — `portMode`, `flowMode`, jointly admissible presents and the girder reconstruction (draft)

Row E-G8-b.  A self-contained finite transcription of the Gen8 C29–C32 constructions.  No `sorry`, no axiom.

Provenance of each part (source files are inside the return archives under `history/gen8`):

* `Element` — C30 `core/I0_Core.lean` (`Perm`, `pmLaw`, `fmLaw`, `classify`, `Acc.couple`), `workers/W2B/W2B_Joint.lean`
  (`JSer`, `permJ`, `JAdm`) and `repair/Repair.lean` (`JAdmC`, `PP_box_strictly_larger`, `regime_derived`).  The
  source carriers are `Int` scales; here each scale is cut down to two or three points.  `Perm`, `fmLaw`, `JSer`,
  `classify` keep the source's defining formula.  The numbers (`cap`, `head`, `res`) are supplied, as in the source.
* `Hosts` — C29 `candidate/suffix_final.lean` (`Host`, `hostUnit`, `Present`, `posLaw`) over MS-0008's pins
  `Open` (flow 0) and `Closed` (drop 0).
* `Changeover`, `Staged` — C31 `SOURCE/CascadeC31_suffix_FINAL.lean`, declarations copied with their names
  (`Member`, `Pos`, `Valve`, `St`, `Joint`, `mk`, `okT`, `Adm`, `Port`, `own`, `passD`, `passV`, `pass`, `connStd`,
  `connSwap`, `IsRoute`, `Adm3`).  The unchanged C31 suffix was also elaborated in this session after a prelude
  of verbatim MS-0008 excerpts (see the report); the statements below are finite restatements, proved natively.
* `Girder` — C32 `SOURCE/CascadeC32.lean` (`Bearer`, `Datum`, `Bearer.gap`, `Bearer.toSupport`, `Bearer.shim`,
  `Bearer.settle`, `opening`, `compression`, `datum0`, `endB`, `postB`, `bear`) over `Int`.
  **RECONSTRUCTED, not copied:** `Support`, `Contact`, `Tie`, `Support.Resp`, `disp`, `sumOver`, `Realization`,
  `rea`, `girder`, `eq3`, `gird`.  C32 imports them from the C24 module `Cascade.Bearing`, whose source is not in
  the packet.  They are rebuilt from C32's frozen premise file (P1–P6) and from the way C32's own proofs unfold
  them.  A statement here about `girder` is a statement about the reconstruction.
-/

set_option linter.dupNamespace false

namespace Cascade.Port.Gen8

/-! ## 1. One element: `portMode`, `flowMode` and the cross-kind constraint (C30) -/

namespace Element

/-- A law is a relation between a drop `v` and a flow `i` (MS-0008 `Cascade.PortLaws.Law`). -/
abbrev Law : Type := Int → Int → Prop

/-- Three points of C30's position scale `[closed, full]`: the values of `portMode`. -/
inductive Pos | seated | partly | full
  deriving DecidableEq

instance : Fintype Pos := ⟨{.seated, .partly, .full}, by intro x; cases x <;> decide⟩

/-- Two points of C30's signed conveyor-motion scale (datum `stopped`): the values of `flowMode`. -/
inductive Spin | stopped | running
  deriving DecidableEq

instance : Fintype Spin := ⟨{.stopped, .running}, by intro x; cases x <;> decide⟩

/-- The stored command (C30 `controlMode`, the two latch values `lo`, `hi`). -/
inductive Cmd | inhibit | demand
  deriving DecidableEq

instance : Fintype Cmd := ⟨{.inhibit, .demand}, by intro x; cases x <;> decide⟩

/-- The element's own body, cut at the lockout level `trip + tsRate`. -/
inductive Body | cool | hot
  deriving DecidableEq

instance : Fintype Body := ⟨{.cool, .hot}, by intro x; cases x <;> decide⟩

/-- A present of one element: one coordinate per kind (C30 `Cfg`, four of its five sites). -/
structure Present where
  cm : Cmd
  pm : Pos
  fm : Spin
  ts : Body
  deriving DecidableEq

/-- `portMode`: the position of the interface mechanism. -/
def portMode (c : Present) : Pos := c.pm

/-- `flowMode`: the motion state of the element's own conveying mechanism. -/
def flowMode (c : Present) : Spin := c.fm

/-- C30 `Perm`, verbatim: passive sign and flow bounded by capacity times drop. -/
def Perm (c : Nat) : Law := fun v i => 0 ≤ v * i ∧ i.natAbs ≤ c * v.natAbs

/-- Supplied capacities; `cap seated` is the seat-leak rating (zero here). -/
def cap : Pos → Nat
  | .seated => 0
  | .partly => 1
  | .full => 2

/-- C30 `pmLaw`: the permitted behaviour of the interface in position `p`.  Permitted, not realized. -/
def pmLaw (p : Pos) : Law := Perm (cap p)

/-- Supplied head developed at each motion state; zero at the datum (C30 `head_datum`). -/
def head : Spin → Int
  | .stopped => 0
  | .running => 3

/-- Supplied internal resistance (C30 `FMPar.r`, non-negative). -/
def res : Int := 1

/-- C30 `fmLaw`, verbatim form: `v = r * i - head ω`. -/
def fmLaw (w : Spin) : Law := fun v i => v = res * i - head w

/-- C30 `JSer`, verbatim: series composition. -/
def JSer (L₁ L₂ : Law) : Law := fun v i => ∃ v₁ v₂, L₁ v₁ i ∧ L₂ v₂ i ∧ v = v₁ + v₂

/-- C30 `permJ`: the conveyor and the interface in series. -/
def permJ (c : Present) : Law := JSer (fmLaw c.fm) (pmLaw c.pm)

/-- C30 `FlowClass` and `classify`, verbatim: a function of the reading alone. -/
inductive FlowClass | noFlow | forward | reverse
  deriving DecidableEq

def classify (i : Int) : FlowClass :=
  if i = 0 then FlowClass.noFlow else if 0 < i then FlowClass.forward else FlowClass.reverse

/-- The earned cross-kind constraint of C30 (`Coupled.JAdmC`), in finite form: a body at or above the lockout
level has the stored command at inhibit.  The per-kind box `JAdm` is all of `Present` here. -/
abbrev JAdmC (c : Present) : Prop := c.ts = Body.hot → c.cm = Cmd.inhibit

/-- (a) A jointly admissible present exists. -/
theorem jointly_admissible_exists : ∃ cm pm fm ts, JAdmC ⟨cm, pm, fm, ts⟩ := by decide

/-- (b) **The coupling.**  "Command stored On" is admissible, "body hot" is admissible, and no admissible present
has both.  Finite form of C30 `PP_box_strictly_larger`. -/
theorem separately_not_jointly :
    (∃ pm fm ts, JAdmC ⟨Cmd.demand, pm, fm, ts⟩) ∧ (∃ cm pm fm, JAdmC ⟨cm, pm, fm, Body.hot⟩) ∧
      ¬ ∃ pm fm, JAdmC ⟨Cmd.demand, pm, fm, Body.hot⟩ := by decide

/-- The constraint does not touch `portMode` or `flowMode`: every pair of their values is admissible. -/
theorem modes_unconstrained :
    ∀ p : Pos, ∀ w : Spin, ∃ cm ts, JAdmC ⟨cm, p, w, ts⟩ ∧ portMode ⟨cm, p, w, ts⟩ = p ∧ flowMode ⟨cm, p, w, ts⟩ = w := by
  decide

/-- Seated with zero leak permits no flow at any drop (C30 `seated_tight_iff`). -/
theorem seated_no_flow (v i : Int) (h : pmLaw Pos.seated v i) : i = 0 := by
  have h2 : i.natAbs ≤ 0 * v.natAbs := h.2
  rw [Nat.zero_mul] at h2
  exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp h2)

/-- A held partly open position permits a nonzero flow that the seated position excludes
(C30 `a2_stationary_partly_open`, its law clause, at one point). -/
theorem partly_open_permits_flow : pmLaw Pos.partly 1 1 ∧ ¬ pmLaw Pos.seated 1 1 := by
  refine ⟨by unfold pmLaw Perm cap; decide, fun h => ?_⟩
  exact absurd (seated_no_flow 1 1 h) (by decide)

/-- **A two-valued reading loses `portMode`.**  `partly` and `full` both permit passage and permit different
flows (C30 `pmLin_class_loses_capacity`, C31 `permission_not_state`). -/
theorem passage_loses_position :
    (∃ v i, pmLaw Pos.partly v i ∧ i ≠ 0) ∧ (∃ v i, pmLaw Pos.full v i ∧ i ≠ 0) ∧
      pmLaw Pos.full 1 2 ∧ ¬ pmLaw Pos.partly 1 2 := by
  refine ⟨⟨1, 1, by unfold pmLaw Perm cap; decide, by decide⟩, ⟨1, 1, by unfold pmLaw Perm cap; decide, by decide⟩,
    by unfold pmLaw Perm cap; decide, by unfold pmLaw Perm cap; decide⟩

/-- At the datum the conveyor is a plain resistor and permits back-flow; running, it permits flow against the
drop.  `flowMode` is not a two-valued gate on a link. -/
theorem flowMode_is_not_a_gate :
    fmLaw Spin.stopped (-1) (-1) ∧ fmLaw Spin.running (-2) 1 ∧ ¬ fmLaw Spin.stopped (-2) 1 := by
  unfold fmLaw res head; decide

/-- The reading class "forward" is the same at both motion states: `classify` reads `i` and nothing else
(C30 `classify_not_state`, in the weaker form "one class, two states"). -/
theorem classify_same_two_states :
    fmLaw Spin.stopped 1 1 ∧ fmLaw Spin.running (-2) 1 ∧ classify 1 = FlowClass.forward := by
  refine ⟨by unfold fmLaw res head; decide, by unfold fmLaw res head; decide, by decide⟩

/-- The permitted law of a present depends on `portMode` and `flowMode` only (C30 `permJ_congr`). -/
theorem permJ_congr (c c' : Present) (hpm : portMode c = portMode c') (hfm : flowMode c = flowMode c') :
    permJ c = permJ c' := by
  unfold portMode at hpm
  unfold flowMode at hfm
  unfold permJ
  rw [hpm, hfm]

/-- The reading "zero drop, zero flow" is permitted by every present: it identifies neither mode
(C30 `Joint.A5`, in the form used here). -/
theorem zero_reading_open (c : Present) : permJ c 0 0 := by
  refine ⟨- head c.fm, head c.fm, ?_, ?_, ?_⟩
  · show - head c.fm = res * 0 - head c.fm
    simp [res]
  · exact ⟨by simp, by simp⟩
  · simp

end Element

/-! ## 2. Absent, closed, fully open: the absent member is the unit of its host (C29) -/

namespace Hosts

abbrev Law : Type := Int → Int → Prop

/-- MS-0008 pins.  `Open` is zero flow (a closed valve); `Closed` is zero drop (a fully open valve). -/
def Closed : Law := fun v _ => v = 0
def Open : Law := fun _ i => i = 0

inductive Host | par | ser

/-- C29 `hostUnit`, verbatim. -/
def hostUnit : Host → Law
  | .par => Open
  | .ser => Closed

/-- C29 `Present`, verbatim: the element, or the host's unit when absent. -/
def Present (h : Host) (s : Bool) (L : Law) : Law := if s then L else hostUnit h

/-- C29 `Cond` and `posLaw`, verbatim. -/
def Cond (g : Int) : Law := fun v i => i = g * v

def posLaw (N : Int) (p : Int) : Law :=
  if p ≤ 0 then Open else if N ≤ p then Closed else Cond p

/-- In a parallel host an absent branch has the law of a closed valve; in a series host an absent element has the
law of a fully open valve.  Which of the two "absent" resembles depends on the host. -/
theorem absent_is_host_unit (L : Law) :
    Present Host.par false L = posLaw 3 0 ∧ Present Host.ser false L = posLaw 3 3 := by
  constructor <;> rfl

/-- The two are different laws. -/
theorem closed_ne_fullyOpen : posLaw 3 0 ≠ posLaw 3 3 := by
  intro h
  have h1 : posLaw 3 3 0 1 := by simp [posLaw, Closed]
  have h0 : ¬ posLaw 3 0 0 1 := by simp [posLaw, Open]
  exact h0 (h ▸ h1)

/-- C29 `force_balance_not_rect`, verbatim statement: a balance of two reactions is not a product constraint. -/
theorem force_balance_not_rect (W : Int) (hW : W ≠ 0) :
    ¬ ∃ A B : Int → Prop, ∀ r₁ r₂ : Int, r₁ + r₂ = W ↔ (A r₁ ∧ B r₂) := by
  rintro ⟨A, B, h⟩
  have h1 := (h W 0).mp (by omega)
  have h2 := (h 0 W).mp (by omega)
  have := (h 0 0).mpr ⟨h2.1, h1.2⟩
  omega

end Hosts

/-! ## 3. A jointly constrained whole: the changeover assembly (C31) -/

namespace Changeover

inductive Member | diverter | isoA | isoB
  deriving DecidableEq

instance : Fintype Member := ⟨{.diverter, .isoA, .isoB}, by intro x; cases x <;> decide⟩

/-- The present position of the diverter. -/
inductive Pos | toA | toB
  deriving DecidableEq

instance : Fintype Pos := ⟨{.toA, .toB}, by intro x; cases x <;> decide⟩

/-- The present setting of an isolating valve.  `throttled` and `wide` both permit passage. -/
inductive Valve | closed | throttled | wide
  deriving DecidableEq

instance : Fintype Valve := ⟨{.closed, .throttled, .wide}, by intro x; cases x <;> decide⟩

/-- Different members have different state spaces. -/
abbrev St : Member → Type
  | .diverter => Pos
  | .isoA => Valve
  | .isoB => Valve

/-- C31 `Joint`: a joint present state is a tuple of member states. -/
abbrev Joint (S : Member → Type) : Type := ∀ i : Member, S i

abbrev mk (p : Pos) (a b : Valve) : Joint St
  | .diverter => p
  | .isoA => a
  | .isoB => b

theorem eta (s : Joint St) : s = mk (s .diverter) (s .isoA) (s .isoB) := by
  funext m
  cases m <;> rfl

/-- C31 `okT`, verbatim: a valve is other than closed only while the diverter is set toward its branch. -/
abbrev okT (p : Pos) (a b : Valve) : Bool :=
  (a == .closed || p == .toA) && (b == .closed || p == .toB)

/-- C31 `Adm`, verbatim: the supplied joint admissibility. -/
abbrev Adm (s : Joint St) : Prop := okT (s .diverter) (s .isoA) (s .isoB) = true

/-- (a) A jointly admissible present exists. -/
theorem adm_exists : Adm (mk .toA .wide .closed) := by decide

/-- The admissible triples, counted: 6 of the 18 in the free product. -/
theorem adm_count :
    (Finset.univ.filter fun t : Pos × Valve × Valve => okT t.1 t.2.1 t.2.2 = true).card = 6 := by decide

/-- (b) **The coupling.**  "A wide" is admissible, "B wide" is admissible, and no admissible joint state has both
(C31 `both_unrealizable`, `both_product_realizable`). -/
theorem separately_not_jointly :
    (∃ p b, okT p .wide b = true) ∧ (∃ p a, okT p a .wide = true) ∧ ¬ ∃ p, okT p .wide .wide = true := by decide

/-- Every pair of members is separately satisfiable in the sense of (b); the excluded combination is a pair
(A, B), read through the third member.  No diverter position admits it. -/
theorem excluded_for_every_diverter (p : Pos) : ¬ Adm (mk p .wide .wide) := by cases p <;> decide

/-- The admissible joint states are not a product of per-member sets (C31 `active_not_box`, for `Adm` itself). -/
theorem adm_not_box : ¬ ∃ F : ∀ m : Member, St m → Prop, ∀ s : Joint St, Adm s ↔ ∀ m, F m (s m) := by
  rintro ⟨F, hF⟩
  have h1 := (hF (mk .toA .wide .closed)).mp (by decide)
  have h2 := (hF (mk .toB .closed .wide)).mp (by decide)
  have h3 := (hF (mk .toA .wide .wide)).mpr (by
    intro m
    cases m
    · exact h1 .diverter
    · exact h1 .isoA
    · exact h2 .isoB)
  exact absurd h3 (by decide)

/-- The seven interfaces and their owners (C31 `Port`, `own`). -/
inductive Port | com | outA | outB | aIn | aOut | bIn | bOut
  deriving DecidableEq

instance : Fintype Port := ⟨{.com, .outA, .outB, .aIn, .aOut, .bIn, .bOut}, by intro x; cases x <;> decide⟩

abbrev own : Port → Member
  | .com => .diverter | .outA => .diverter | .outB => .diverter
  | .aIn => .isoA | .aOut => .isoA | .bIn => .isoB | .bOut => .isoB

/-- C31 `passD`, `passV`, `pass`, verbatim. -/
abbrev passD (p : Pos) (j k : Port) : Prop :=
  match p with
  | .toA => (j = .com ∧ k = .outA) ∨ (j = .outA ∧ k = .com)
  | .toB => (j = .com ∧ k = .outB) ∨ (j = .outB ∧ k = .com)

abbrev passV (i o : Port) (v : Valve) (j k : Port) : Prop :=
  v ≠ .closed ∧ ((j = i ∧ k = o) ∨ (j = o ∧ k = i))

abbrev pass : (m : Member) → St m → Port → Port → Prop
  | .diverter, p => passD p
  | .isoA, v => passV .aIn .aOut v
  | .isoB, v => passV .bIn .bOut v

instance (p : Pos) (j k : Port) : Decidable (passD p j k) := by cases p <;> exact inferInstance

instance (m : Member) (x : St m) (j k : Port) : Decidable (pass m x j k) := by cases m <;> exact inferInstance

/-- C31 `connStd`, `connSwap`, verbatim. -/
abbrev connStd (j k : Port) : Prop :=
  (j = .outA ∧ k = .aIn) ∨ (j = .aIn ∧ k = .outA) ∨ (j = .outB ∧ k = .bIn) ∨
  (j = .bIn ∧ k = .outB) ∨ (j = .aOut ∧ k = .bOut) ∨ (j = .bOut ∧ k = .aOut)

abbrev connSwap (j k : Port) : Prop :=
  (j = .outA ∧ k = .bIn) ∨ (j = .bIn ∧ k = .outA) ∨ (j = .outB ∧ k = .aIn) ∨
  (j = .aIn ∧ k = .outB) ∨ (j = .aOut ∧ k = .bOut) ∨ (j = .bOut ∧ k = .aOut)

/-- C31 `Wiring.step` for a joint state: internal passage of the owner in its present state, or a connection. -/
def step (conn : Port → Port → Prop) (s : Joint St) (j k : Port) : Prop :=
  pass (own j) (s (own j)) j k ∨ conn j k

instance : DecidableRel connStd := fun _ _ => inferInstance

instance : DecidableRel connSwap := fun _ _ => inferInstance

instance (conn : Port → Port → Prop) [DecidableRel conn] (s : Joint St) (j k : Port) :
    Decidable (step conn s j k) :=
  inferInstanceAs (Decidable (pass (own j) (s (own j)) j k ∨ conn j k))

/-- MS-0008 `Cascade.Coarsening.IsRoute`, verbatim. -/
def IsRoute {α : Type} (S : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => S a b ∧ IsRoute S (b :: t)

/-- Same member states, same membership, same linkage, different arrangement: the supply route to A exists under
the standard arrangement and not under the swapped one (C31 `arrangement_matters`). -/
theorem arrangement_matters :
    IsRoute (step connStd (mk .toA .wide .closed)) [.com, .outA, .aIn, .aOut] ∧
      ¬ IsRoute (step connSwap (mk .toA .wide .closed)) [.com, .outA, .aIn, .aOut] := by
  unfold IsRoute IsRoute IsRoute IsRoute
  decide

/-- **Stepwise possible, never coherent.**  With both valves closed, `outA → com` is permitted by one admissible
state and `com → outB` by another; no admissible state with both valves closed permits both
(C31 `crossDiverter_possible_shut`, `crossDiverter_not_coherent_shut`). -/
theorem crossDiverter :
    (∃ p, okT p .closed .closed = true ∧ step connStd (mk p .closed .closed) .outA .com) ∧
      (∃ p, okT p .closed .closed = true ∧ step connStd (mk p .closed .closed) .com .outB) ∧
      ∀ p, okT p .closed .closed = true →
        ¬ (step connStd (mk p .closed .closed) .outA .com ∧ step connStd (mk p .closed .closed) .com .outB) := by
  decide

/-- **Passage does not see the trim.**  `throttled` and `wide` give the same permitted steps at every pair of
interfaces (C31 `permission_not_state`). -/
theorem permission_not_state :
    (Valve.throttled ≠ Valve.wide) ∧
      ∀ j k : Port, step connStd (mk .toA .throttled .closed) j k ↔ step connStd (mk .toA .wide .closed) j k := by
  decide

/-- **A closed diverter leg is not an absent link, and one member is not one gate.**  Read as two gated links
`com–outA`, `com–outB`, the diverter's two positions give exactly the gate pairs `(on, off)` and `(off, on)`:
a single member already carries a joint constraint on gate values. -/
def gates (p : Pos) : Bool × Bool := (decide (passD p .com .outA), decide (passD p .com .outB))

theorem diverter_gates_not_free :
    gates .toA = (true, false) ∧ gates .toB = (false, true) ∧ ∀ p, gates p ≠ (true, true) ∧ gates p ≠ (false, false) := by
  decide

end Changeover

/-! ## 4. Pairwise admissible, not jointly admissible (C31 `Staged`, C29 `atMostOne`) -/

namespace Staged

/-- C31 `Adm3` on three two-valued members: never all three open at once. -/
abbrev Adm3 (s : Bool × Bool × Bool) : Prop := ¬ (s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true)

/-- Every two members can be open together in an admissible state; all three cannot. -/
theorem pairwise_not_jointly :
    (∃ s, Adm3 s ∧ s.1 = true ∧ s.2.1 = true) ∧ (∃ s, Adm3 s ∧ s.1 = true ∧ s.2.2 = true) ∧
      (∃ s, Adm3 s ∧ s.2.1 = true ∧ s.2.2 = true) ∧ ¬ ∃ s, Adm3 s ∧ s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true := by
  decide

/-- C29 `atMostOne` on two switched cells: each may be closed, not both. -/
abbrev atMostOne (s : Bool × Bool) : Prop := ¬ (s.1 = true ∧ s.2 = true)

theorem gang_separately_not_jointly :
    (∃ s, atMostOne s ∧ s.1 = true) ∧ (∃ s, atMostOne s ∧ s.2 = true) ∧ ¬ ∃ s, atMostOne s ∧ s.1 = true ∧ s.2 = true := by
  decide

end Staged

/-! ## 5. The girder reconstruction (C32), over `Int` -/

namespace Girder

/-- RECONSTRUCTED (C24 `Support{x,g,c,tie}`): site, installed clearance, flexibility, fastened. -/
structure Support where
  x : Int
  g : Int
  c : Int
  tie : Bool
  deriving DecidableEq

/-- C32 `Bearer`, at `K = Int`: site, base level, unstressed thickness, flexibility, fastened. -/
structure Bearer where
  x : Int
  z : Int
  τ : Int
  c : Int
  tie : Bool
  deriving DecidableEq

/-- C32 `Datum`: the reference underside line `p + q * x`. -/
structure Datum where
  p : Int
  q : Int

/-- C32 `Bearer.gap`, `Bearer.toSupport`, `Bearer.shim`, `Bearer.settle`, verbatim at `K = Int`. -/
def Bearer.gap (d : Datum) (b : Bearer) : Int := (d.p + d.q * b.x) - (b.z + b.τ)

def Bearer.toSupport (d : Datum) (b : Bearer) : Support := ⟨b.x, b.gap d, b.c, b.tie⟩

def Bearer.shim (t : Int) (b : Bearer) : Bearer := { b with τ := b.τ + t }

def Bearer.settle (u : Int) (b : Bearer) : Bearer := { b with z := b.z - u }

/-- C32 `opening`, `compression`, verbatim at `K = Int`. -/
def opening (s : Support) (δ R : Int) : Int := s.g + s.c * R - δ

def compression (s : Support) (R : Int) : Int := s.c * R

/-- RECONSTRUCTED from frozen premises P1, P2, P6. -/
def disp (v θ x : Int) : Int := v + θ * x

def Contact (g c δ R : Int) : Prop := (R = 0 ∧ δ ≤ g) ∨ (0 < R ∧ δ = g + c * R)

def Tie (g c δ R : Int) : Prop := δ = g + c * R

def Support.Resp (s : Support) (δ R : Int) : Prop :=
  if s.tie = true then Tie s.g s.c δ R else Contact s.g s.c δ R

def sumOver (f : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: t => f i + sumOver f t

structure Realization (a : Nat → Support) (ids : List Nat) (W M v θ : Int) (R : Nat → Int) : Prop where
  law : ∀ i ∈ ids, (a i).Resp (disp v θ (a i).x) (R i)
  force : sumOver R ids = W
  moment : sumOver (fun i => R i * (a i).x) ids = M

def rea (a b c : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | _ => c

/-- RECONSTRUCTED (P2): three resting unit-flexibility supports at 0, 4, 8 with the given middle clearance. -/
def gird (g : Int) : Nat → Support
  | 0 => ⟨0, 0, 1, false⟩
  | 1 => ⟨4, g, 1, false⟩
  | _ => ⟨8, 0, 1, false⟩

/-- RECONSTRUCTED: the girder of the earlier case, middle clearance 10; and the all-zero-clearance listing. -/
def girder : Nat → Support := gird 10

def eq3 : Nat → Support := gird 0

/-- C32 `datum0`, `endB`, `postB`, `bear`, verbatim. -/
def datum0 : Datum := ⟨0, 0⟩

def endB (x : Int) : Bearer := ⟨x, -5, 5, 1, false⟩

def postB : Bearer := ⟨4, -20, 10, 1, false⟩

def bear : Nat → Bearer
  | 0 => endB 0
  | 1 => postB
  | _ => endB 8

/-- (c) **Exact reconstruction** (C32 `girder_from_bearers`, same statement, against the reconstructed
`girder`): the bundled supports are the supports derived from separated bearer data at the datum. -/
theorem girder_from_bearers : (fun i => (bear i).toSupport datum0) = girder := by
  funext i
  rcases i with _ | _ | i <;> rfl

/-- The reconstruction map is onto (C32 `Bearer.toSupport_onto`, at `K = Int`). -/
theorem toSupport_onto (d : Datum) (s : Support) : ∃ b : Bearer, b.toSupport d = s := by
  refine ⟨⟨s.x, 0, d.p + d.q * s.x - s.g, s.c, s.tie⟩, ?_⟩
  cases s
  simp only [Bearer.toSupport, Bearer.gap, Support.mk.injEq, and_true, true_and]
  omega

/-- The reconstruction map is not injective: a shim of `t` and a raising of the base by `t` give the same support
(C32 `Bearer.shim_eq_settle`, at `K = Int`). -/
theorem shim_eq_settle (d : Datum) (t : Int) (b : Bearer) :
    (b.shim t).toSupport d = (b.settle (-t)).toSupport d := by
  simp only [Bearer.toSupport, Bearer.gap, Bearer.shim, Bearer.settle, Support.mk.injEq, and_true, true_and]
  omega

/-- ... while the two bearers differ whenever `t ≠ 0`: the cause is not carried by the support. -/
theorem shim_ne_settle (t : Int) (ht : t ≠ 0) (b : Bearer) : b.shim t ≠ b.settle (-t) := by
  intro h
  have := congrArg Bearer.τ h
  simp only [Bearer.shim, Bearer.settle] at this
  omega

/-- C32 `q1_in_new_coordinates`, verbatim statement.  Loads 16, 20, 32 at midspan: the post is uncompressed at 16
and 20 and compressed by 4 at 32; its opening is 2, 0 and 0. -/
theorem q1_in_new_coordinates :
    (opening (girder 1) (disp 8 0 4) 0 = 2 ∧ compression (girder 1) 0 = 0) ∧
    (opening (girder 1) (disp 10 0 4) 0 = 0 ∧ compression (girder 1) 0 = 0) ∧
    (opening (girder 1) (disp 14 0 4) 4 = 0 ∧ compression (girder 1) 4 = 4) ∧
    (opening (girder 0) (disp 14 0 0) 14 = 0 ∧ opening (girder 2) (disp 14 0 8) 14 = 0) := by
  decide

theorem mem3 {i : Nat} (hi : i ∈ [0, 1, 2]) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simpa using hi

/-- A listed realization on `[0, 1, 2]`, from its three laws and two balances. -/
theorem realization_of {a : Nat → Support} {W M v θ : Int} {R : Nat → Int}
    (h0 : (a 0).Resp (disp v θ (a 0).x) (R 0)) (h1 : (a 1).Resp (disp v θ (a 1).x) (R 1))
    (h2 : (a 2).Resp (disp v θ (a 2).x) (R 2)) (hF : R 0 + (R 1 + (R 2 + 0)) = W)
    (hM : R 0 * (a 0).x + (R 1 * (a 1).x + (R 2 * (a 2).x + 0)) = M) :
    Realization a [0, 1, 2] W M v θ R :=
  ⟨fun i hi => by rcases mem3 hi with rfl | rfl | rfl <;> assumption, hF, hM⟩

/-- The three states of the first question are realizations: separated, touching at zero reaction, loaded.
Three values of an interface status against one membership (C24 `girder_light/touch/heavy`, restated). -/
theorem q1_realizations :
    Realization girder [0, 1, 2] 16 64 8 0 (rea 8 0 8) ∧
    Realization girder [0, 1, 2] 20 80 10 0 (rea 10 0 10) ∧
    Realization girder [0, 1, 2] 32 128 14 0 (rea 14 4 14) := by
  refine ⟨realization_of ?_ ?_ ?_ ?_ ?_, realization_of ?_ ?_ ?_ ?_ ?_, realization_of ?_ ?_ ?_ ?_ ?_⟩ <;>
    first
      | decide
      | (unfold Support.Resp Contact Tie disp; decide)

/-- **The jointly constrained whole.**  At load 32, moment 128, balance alone admits the triples `(8,16,8)` and
`(14,4,14)`; `R₀ = 8` and `R₁ = 4` each occur in a balanced triple and no balanced triple has both. -/
theorem balance_is_joint :
    ((8 : Int) + 16 + 8 = 32 ∧ (16 : Int) * 4 + 8 * 8 = 128) ∧ ((14 : Int) + 4 + 14 = 32 ∧ (4 : Int) * 4 + 14 * 8 = 128) ∧
      ¬ ∃ r₂ : Int, 8 + 4 + r₂ = 32 ∧ 4 * 4 + r₂ * 8 = 128 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨r, h1, h2⟩
  omega

/-- Balance does not make `(8,16,8)` a state: no pose realizes it (C24 `balance_alone_underdetermined`, the
half that compatibility decides). -/
theorem balanced_not_realized : ¬ ∃ v θ : Int, Realization girder [0, 1, 2] 32 128 v θ (rea 8 16 8) := by
  rintro ⟨v, θ, h⟩
  have l0 := h.law 0 (by simp)
  have l1 := h.law 1 (by simp)
  have l2 := h.law 2 (by simp)
  simp [girder, gird, Support.Resp, Contact, disp, rea] at l0 l1 l2
  omega

/-- The reactions of a realization at this load are fixed (C24 `reaction_unique`, at this instance). -/
theorem reactions_fixed {v θ : Int} {R : Nat → Int} (h : Realization girder [0, 1, 2] 32 128 v θ R) :
    R 0 = 14 ∧ R 1 = 4 ∧ R 2 = 14 := by
  have l0 := h.law 0 (by simp)
  have l1 := h.law 1 (by simp)
  have l2 := h.law 2 (by simp)
  have f := h.force
  have m := h.moment
  simp [girder, gird, Support.Resp, Contact, disp, sumOver] at l0 l1 l2 f m
  omega

/-- **Same reactions, different pose** (C32 `single_loaded_pose_free`, same statement against the reconstructed
`eq3`): the post is touching in one realization and separated in the other. -/
theorem single_loaded_pose_free :
    Realization eq3 [0, 1, 2] 8 0 8 (-2) (rea 8 0 0) ∧ Realization eq3 [0, 1, 2] 8 0 8 (-3) (rea 8 0 0) ∧
    opening (eq3 1) (disp 8 (-2) 4) 0 = 0 ∧ opening (eq3 1) (disp 8 (-3) 4) 0 = 4 := by
  refine ⟨realization_of ?_ ?_ ?_ ?_ ?_, realization_of ?_ ?_ ?_ ?_ ?_, by decide, by decide⟩ <;>
    first
      | decide
      | (unfold Support.Resp Contact Tie disp; decide)

/-- C32 `bearShim`, `bearLow`, verbatim. -/
def bearShim : Nat → Bearer
  | 0 => endB 0
  | 1 => postB.shim 3
  | _ => endB 8

def bearLow : Nat → Bearer
  | 0 => (endB 0).settle 3
  | 1 => postB
  | _ => (endB 8).settle 3

/-- **Two different changes, the same reactions.**  Thickening the post by 3 and lowering both ends by 3 give the
same reactions `(13,6,13)`; the girder's pose against the same datum is 13 in one and 16 in the other
(C32 `shim_state`, `low_state`). -/
theorem shim_and_low :
    Realization (fun i => (bearShim i).toSupport datum0) [0, 1, 2] 32 128 13 0 (rea 13 6 13) ∧
    Realization (fun i => (bearLow i).toSupport datum0) [0, 1, 2] 32 128 16 0 (rea 13 6 13) := by
  refine ⟨realization_of ?_ ?_ ?_ ?_ ?_, realization_of ?_ ?_ ?_ ?_ ?_⟩ <;>
    first
      | decide
      | (unfold Support.Resp Contact Tie disp; decide)

/-- The integral model has no state at middle clearance 11 (C32 `fam32_gap11_no_int_state`): a limit of the
`Int` carrier, not of the situation. -/
theorem gap11_no_int_state : ¬ ∃ (v θ : Int) (R : Nat → Int), Realization (gird 11) [0, 1, 2] 32 128 v θ R := by
  rintro ⟨v, θ, R, h⟩
  have l0 := h.law 0 (by simp)
  have l1 := h.law 1 (by simp)
  have l2 := h.law 2 (by simp)
  have f := h.force
  have m := h.moment
  simp [gird, Support.Resp, Contact, disp, sumOver] at l0 l1 l2 f m
  omega

end Girder

/-! ## 6. A ratchet coordinate dates a replacement (C30 `HSStep`) -/

namespace Ratchet

/-- C30 `HSStep` at three health levels, absorbing level dropped: under transitions health never rises. -/
def WearStep (h h' : Fin 3) : Prop := h' ≤ h

/-- C30 `hs_ratchet`, along any number of steps. -/
theorem never_improves {h h' : Fin 3} (hr : Relation.ReflTransGen WearStep h h') : h' ≤ h := by
  induction hr with
  | refl => exact le_refl _
  | tail _ hs ih => exact le_trans hs ih

/-- Two dated readings of one socket with the later health higher are not joined by transitions of one body:
an intervention (repair or replacement) lies between them. -/
theorem improvement_is_not_a_transition : ¬ Relation.ReflTransGen WearStep (0 : Fin 3) 2 := by
  intro h
  exact absurd (never_improves h) (by decide)

end Ratchet

end Cascade.Port.Gen8
