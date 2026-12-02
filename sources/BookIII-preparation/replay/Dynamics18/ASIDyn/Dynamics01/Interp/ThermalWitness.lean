import ASIDyn.Dynamics01.Interp.ThermalJunction

/-!
# ASIDyn.Dynamics01.Interp.ThermalWitness — the discriminating witnesses of Dynamics01

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 interpretation.  Concrete numbers in the declared model of `ThermalJunction`.

## The setting

Initiator: hot conductance `1`, one cold branch `1` (`βi`).  At hot-side reference `12` it sits at `6`.  The
operation `addCold 1` installs a second unit cold branch: at the same reference it re-forms at `4`.

Passive junction, fed one way by the initiator's temperature: hot conductance `1`, cold branches of total `4`.  At
reference `6` it sits at `6/5`; at reference `4` it re-forms at `4/5`.  Two installed splits of the total are used:
`βA = (1, 3)` and `βB = (2, 2)`.  The retained key keeps the total, not the split.

Supplied history: hot-side reference `6 + 6t` on `[0, 1]`, the operation at `t = 1`, then `9 + 3t` on `[1, 2]`.
Both sides have nonconstant profiles on both positive-duration segments (`profiles_nonconstant`,
`replay_nonconstant`).

## Witnesses

1. **Lawful shared event and nontrivial lift.**
   * `ev_lit`, `evA`: the shared event at `t = 1`, derived from the initiator's operation and the passive junction's
     own balance law at its kept bearer.  `passive_changed`, `passive_bearer_kept`.
   * `sesA`: the realized history from the `(1, 3)` start.
   * `xB_formed`, `xB_key`, `xB_ne`, `start_flows_differ`: a different formed joint start — initiator cold split
     `(1/2, 1/2)`, passive split `(2, 2)` — with the same retained description and different branch heat flows.
   * `replay_B`: the SAME history (profiles, event time, operation, readouts) realized from that start, as a timed
     joint run over `[0, 2]`.  `replay_B_event`, `replay_B_flows`: in every such replay the passive junction keeps the
     `(2, 2)` bearer through the event and its branch flows after the event are `(8/5, 8/5)`, against
     `(4/5, 12/5)` in the witnessed history (`flows_A`).  `replay_B_initiator`: the same operation acts on the
     start's own initiator bearer `(1/2, 1/2)`, which becomes `(1, 1/2, 1/2)`.
2. **Blocked.**
   * `blocked_reformation`: a formed start whose passive range `[5, 100]` contains `6` and excludes `4` has NO shared
     event of `addCold 1`.
   * `coarse_key_hidden_guard`: for the coarser key that drops the installed range, that start and the witnessed one
     have the same key, the operation is witnessed at one and cannot lift at the other; so the operation does not
     replay at the coarse key.
3. **Failure of the idle interleaving** (for this operation and these endpoints).
   * `idle_interleaving_fails`: both mixed endpoints violate the connector; no idle-partner event of the inherited
     `pairDyn` makes the initiator's change while the passive present is held; no two separate idle-partner events
     (in either order, even with passive re-formation admitted as an event) join the two presents; and along every
     zero-span idle-partner run from the start the initiator's temperature stays `6`.
   * `passive_step_not_member`: the passive step is neither an event of the passive dynamics nor the identity, so the
     member-event-or-identity premise of `Connected.run_member` fails for it.  `passive_step_not_instant_run`: no
     zero-span run of the passive dynamics makes it.  (Over a positive span the passive dynamics, whose segments
     carry no continuity law, does join the passive start and end: `ThermalScope.passDyn_run_across_event`.)
   * `no_idle_route_at_instant`; `supplied_history_not_idle`: the inherited `pairDyn` cannot realize the supplied
     history from any start.  These are separations AT ONE INSTANT and for the supplied history.  They are not
     reachability separations: `ThermalScope.idle_positive_span_route` joins the same two presents by an
     idle-partner run of positive span.

Scope.  One model, one operation, one history.  The numbers test the premises of `SharedEvent`; they are not a
calibration of anything.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

noncomputable section

/-! ## Installed data -/

/-- The initiator before the operation. -/
def βi : Bearer := ⟨1, [1], 0, 100⟩

/-- Another initiator with the same summary: the unit cold conductance split in two. -/
def βi₂ : Bearer := ⟨1, [1 / 2, 1 / 2], 0, 100⟩

/-- Passive junction, cold split `(1, 3)`. -/
def βA : Bearer := ⟨1, [1, 3], 0, 100⟩

/-- Passive junction, cold split `(2, 2)`. -/
def βB : Bearer := ⟨1, [2, 2], 0, 100⟩

/-- Passive junction, cold split `(1, 3)`, allowed reference range `[5, 100]`. -/
def βX : Bearer := ⟨1, [1, 3], 5, 100⟩

/-- The operation: install one unit cold branch. -/
def op : JOp := JOp.addCold 1

theorem inst_one {gh a lo hi : ℝ} (h : 0 < gh) (ha : 0 < a) : (⟨gh, [a], lo, hi⟩ : Bearer).Inst := by
  refine ⟨h, ?_⟩
  intro g hg
  have hg' : g ∈ [a] := hg
  rcases List.mem_cons.1 hg' with e | hg'
  · rw [e]
    exact ha
  · cases hg'

theorem inst_two {gh a b lo hi : ℝ} (h : 0 < gh) (ha : 0 < a) (hb : 0 < b) :
    (⟨gh, [a, b], lo, hi⟩ : Bearer).Inst := by
  refine ⟨h, ?_⟩
  intro g hg
  have hg' : g ∈ [a, b] := hg
  rcases List.mem_cons.1 hg' with e | hg'
  · rw [e]
    exact ha
  rcases List.mem_cons.1 hg' with e | hg'
  · rw [e]
    exact hb
  · cases hg'

theorem βi_inst : βi.Inst := inst_one one_pos one_pos

theorem βi₂_inst : βi₂.Inst := inst_two one_pos (by norm_num) (by norm_num)

theorem βA_inst : βA.Inst := inst_two one_pos one_pos (by norm_num)

theorem βB_inst : βB.Inst := inst_two one_pos (by norm_num) (by norm_num)

theorem βX_inst : βX.Inst := inst_two one_pos one_pos (by norm_num)

theorem βi'_inst : (βi.add 1).Inst := Bearer.add_inst one_pos βi_inst

theorem βi_G : βi.G = 1 := by norm_num [Bearer.G, βi]

theorem βi₂_G : βi₂.G = 1 := by norm_num [Bearer.G, βi₂]

theorem βA_G : βA.G = 4 := by norm_num [Bearer.G, βA]

theorem βB_G : βB.G = 4 := by norm_num [Bearer.G, βB]

theorem βX_G : βX.G = 4 := by norm_num [Bearer.G, βX]

theorem βi'_G : (βi.add 1).G = 2 := by
  rw [Bearer.add_G, βi_G]
  norm_num

/-- The two initiators have the same summary. -/
theorem sameSum_i : SameSum βi₂ βi := ⟨rfl, by rw [βi₂_G, βi_G], rfl, rfl⟩

/-- The two passive splits have the same summary. -/
theorem sameSum_BA : SameSum βB βA := ⟨rfl, by rw [βB_G, βA_G], rfl, rfl⟩

/-- The splits are different installed data. -/
theorem βB_ne_βA : βB ≠ βA := by
  intro h
  have h1 : βB.cold = βA.cold := congrArg Bearer.cold h
  have h2 : ([2, 2] : List ℝ) = [1, 3] := h1
  have h3 : (2 : ℝ) = 1 := (List.cons.inj h2).1
  norm_num at h3

/-! ### Temperatures of the completions -/

theorem solve_T (β : Bearer) (r : ℝ) : (solve β r).T = β.gh * r / (β.gh + β.G) := rfl

theorem Ti (r : ℝ) : (solve βi r).T = r / 2 := by
  rw [solve_T, βi_G]
  show (1 : ℝ) * r / (1 + 1) = r / 2
  norm_num

theorem Ti₂ (r : ℝ) : (solve βi₂ r).T = r / 2 := by
  rw [solve_T, βi₂_G]
  show (1 : ℝ) * r / (1 + 1) = r / 2
  norm_num

theorem Ti' (r : ℝ) : (solve (βi.add 1) r).T = r / 3 := by
  rw [solve_T, βi'_G]
  show (1 : ℝ) * r / (1 + 2) = r / 3
  norm_num

theorem TA (r : ℝ) : (solve βA r).T = r / 5 := by
  rw [solve_T, βA_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

theorem TB (r : ℝ) : (solve βB r).T = r / 5 := by
  rw [solve_T, βB_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

/-! ## The supplied history, realized from the `(1, 3)` start -/

/-- Hot-side reference before the event: `6 + 6t` on `[0, 1]`. -/
def h₁ : ℝ → ℝ := fun t => 6 + 6 * t

/-- Hot-side reference after the event: `9 + 3t` on `[1, 2]`. -/
def h₂ : ℝ → ℝ := fun t => 9 + 3 * t

/-- The joint segment before the event. -/
def pA₁ : ℝ → Junction × Junction := pairSeg βi βA h₁

/-- The joint segment after the event. -/
def pA₂ : ℝ → Junction × Junction := pairSeg (βi.add 1) βA h₂

theorem pA₁_adm : thermal.conn.dyn.L.Adm 0 1 pA₁ :=
  pairSeg_adm βi_inst βA_inst h₁
    (fun t h1 h2 => by
      have e : h₁ t = 6 + 6 * t := rfl
      show (0 : ℝ) ≤ h₁ t ∧ h₁ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve βi (h₁ t)).T = (6 + 6 * t) / 2 := by
        rw [Ti]
        rfl
      show (0 : ℝ) ≤ (solve βi (h₁ t)).T ∧ (solve βi (h₁ t)).T ≤ 100
      rw [e]
      constructor <;> linarith)

theorem pA₂_adm : thermal.conn.dyn.L.Adm 1 2 pA₂ :=
  pairSeg_adm βi'_inst βA_inst h₂
    (fun t h1 h2 => by
      have e : h₂ t = 9 + 3 * t := rfl
      show (0 : ℝ) ≤ h₂ t ∧ h₂ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve (βi.add 1) (h₂ t)).T = (9 + 3 * t) / 3 := by
        rw [Ti']
        rfl
      show (0 : ℝ) ≤ (solve (βi.add 1) (h₂ t)).T ∧ (solve (βi.add 1) (h₂ t)).T ≤ 100
      rw [e]
      constructor <;> linarith)

/-- The start of the witnessed history. -/
theorem pA₁_zero : pA₁ 0 = (solve βi 6, solve βA 3) := by
  have e1 : h₁ 0 = 6 := by norm_num [h₁]
  have e2 : (6 : ℝ) / 2 = 3 := by norm_num
  show (solve βi (h₁ 0), solve βA (solve βi (h₁ 0)).T) = (solve βi 6, solve βA 3)
  rw [e1, Ti, e2]

/-- The joint present just before the event: initiator at reference `12`, passive at reference `6`. -/
theorem pA₁_one : pA₁ 1 = (solve βi 12, solve βA 6) := by
  have e1 : h₁ 1 = 12 := by norm_num [h₁]
  have e2 : (12 : ℝ) / 2 = 6 := by norm_num
  show (solve βi (h₁ 1), solve βA (solve βi (h₁ 1)).T) = (solve βi 12, solve βA 6)
  rw [e1, Ti, e2]

/-- The joint present just after the event: initiator at reference `12` with two cold branches, passive at `4`. -/
theorem pA₂_one : pA₂ 1 = (solve (βi.add 1) 12, solve βA 4) := by
  have e1 : h₂ 1 = 12 := by norm_num [h₂]
  have e2 : (12 : ℝ) / 3 = 4 := by norm_num
  show (solve (βi.add 1) (h₂ 1), solve βA (solve (βi.add 1) (h₂ 1)).T) = (solve (βi.add 1) 12, solve βA 4)
  rw [e1, Ti', e2]

/-- **The commission's numbers.**  Initiator `6 → 4` at reference `12`; passive reference `6 → 4`, passive
temperature `6/5 → 4/5`. -/
theorem event_values :
    (solve βi 12).T = 6 ∧ (solve (βi.add 1) 12).T = 4 ∧ (solve βA 6).T = 6 / 5 ∧ (solve βA 4).T = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ti]
    norm_num
  · rw [Ti']
    norm_num
  · rw [TA]
  · rw [TA]

/-- The joint present before the event is formed. -/
theorem x1_formed : thermal.conn.Φ (solve βi 12, solve βA 6) :=
  pair_formed βi_inst βA_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num) event_values.1.symm

/-- The joint present after the event is formed. -/
theorem y1_formed : thermal.conn.Φ (solve (βi.add 1) 12, solve βA 4) :=
  pair_formed βi'_inst βA_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num) event_values.2.1.symm

/-- **The lawful shared event.**  The initiator's operation `addCold 1` at reference `12`, and the passive junction
re-formed by its own balance law, on its own bearer, at the newly supplied temperature `4`. -/
theorem ev_lit : thermal.conn.SEv op (solve βi 12, solve βA 6) (solve (βi.add 1) 12, solve βA 4) := by
  have hT : (solve (βi.add 1) 12).T = 4 := event_values.2.1
  have h : thermal.conn.SEv op (solve βi 12, solve βA 6)
      (solve (βi.add 1) 12, solve βA (solve (βi.add 1) 12).T) :=
    sev_addCold (g := 1) one_pos x1_formed
      (by show (0 : ℝ) ≤ (solve (βi.add 1) 12).T; rw [hT]; norm_num)
      (by show (solve (βi.add 1) 12).T ≤ (100 : ℝ); rw [hT]; norm_num)
  rw [hT] at h
  exact h

/-- The same event between the actual end of the first segment and the actual start of the second. -/
theorem evA : thermal.conn.SEv op (pA₁ 1) (pA₂ 1) := by
  rw [pA₁_one, pA₂_one]
  exact ev_lit

/-- The passive present changed: this is a re-formation at a changed input, not an idle step. -/
theorem passive_changed : (pA₂ 1).2 ≠ (pA₁ 1).2 := by
  rw [pA₁_one, pA₂_one]
  intro h
  have h1 : (4 : ℝ) = 6 := congrArg Junction.ref h
  norm_num at h1

/-- The passive bearer is exactly kept across the event. -/
theorem passive_bearer_kept : (pA₂ 1).2.b = (pA₁ 1).2.b := thermal.sev_bearer evA

/-- The retained profile before the event. -/
def qA₁ : ℝ → JKey × JKey := fun t => thermal.conn.key (pA₁ t)

/-- The retained profile after the event. -/
def qA₂ : ℝ → JKey × JKey := fun t => thermal.conn.key (pA₂ t)

/-- **The witnessed history**: segment on `[0, 1]`, the operation at `1`, segment on `[1, 2]`. -/
theorem sesA :
    SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op (pA₁ 0) pA₁ pA₂ :=
  ⟨zero_le_one, one_le_two, pA₁_adm, rfl, fun _ _ _ => rfl, evA, pA₂_adm, fun _ _ _ => rfl⟩

/-- The supplied retained history. -/
theorem hkA :
    OpKRun thermal.conn.dyn thermal.conn.SEv thermal.conn.key (sesWord 0 1 2 qA₁ qA₂ op) (qA₁ 0)
      (thermal.conn.key (pA₂ 2)) :=
  opRealizes_kRun _ _ _ sesA.realizes

/-! ## A different admissible start with the same retained description -/

/-- The other start: the initiator with its cold conductance split `(1/2, 1/2)`, the passive junction with the
split `(2, 2)`. -/
def xB : Junction × Junction := (solve βi₂ 6, solve βB 3)

theorem xB_formed : thermal.conn.Φ xB :=
  pair_formed βi₂_inst βB_inst (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 3; norm_num) (by show (3 : ℝ) ≤ 100; norm_num)
    (by rw [Ti₂]; norm_num)

/-- The same retained start as the witnessed history. -/
theorem xB_key : thermal.conn.key xB = qA₁ 0 := by
  have k1 : (solve βi₂ 6).key = (solve βi 6).key :=
    (key_eq_iff _ _).2 ⟨sameSum_i, rfl, by rw [Ti₂, Ti]⟩
  have k2 : (solve βB 3).key = (solve βA 3).key :=
    (key_eq_iff _ _).2 ⟨sameSum_BA, rfl, by rw [TB, TA]⟩
  show thermal.conn.key xB = thermal.conn.key (pA₁ 0)
  rw [pA₁_zero]
  exact Prod.ext k1 k2

/-- A genuinely different present: the passive bearers differ. -/
theorem xB_ne : xB ≠ pA₁ 0 := by
  rw [pA₁_zero]
  intro h
  exact βB_ne_βA (congrArg (fun x : Junction × Junction => x.2.b) h)

/-- **The hidden difference is operative**: the branch heat flows of the two passive starts differ. -/
theorem start_flows_differ : xB.2.flows = [6 / 5, 6 / 5] ∧ (pA₁ 0).2.flows = [3 / 5, 9 / 5] := by
  constructor
  · show [2 * (solve βB 3).T, 2 * (solve βB 3).T] = [6 / 5, 6 / 5]
    rw [TB]
    norm_num
  · rw [pA₁_zero]
    show [1 * (solve βA 3).T, 3 * (solve βA 3).T] = [3 / 5, 9 / 5]
    rw [TA]
    norm_num

/-- **Replay.**  The supplied history is realized from the other start: the same profiles on `[0, 1]` and
`[1, 2]`, the same operation at time `1` between the actual end of the first segment and the actual start of the
second, the same retained end, as a timed joint run over `[0, 2]`, with the passive bearer kept across the event. -/
theorem replay_B :
    ∃ p₁ p₂ : ℝ → Junction × Junction,
      SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB p₁ p₂ ∧
        thermal.conn.key (p₂ 2) = thermal.conn.key (pA₂ 2) ∧ Run thermal.conn.dyn 0 2 xB (p₂ 2) ∧
        thermal.F.bearer (p₂ 1).2 = thermal.F.bearer (p₁ 1).2 :=
  thermal.ses_replay initDyn_segFit passDyn_segFit (op_pfit op)
    (fun x y x' h _ hx' hπ => passive_hex x y x' h hx' hπ)
    (fun x y x' y' h _ h' hπ hr => passive_hread x y x' y' h h' hπ hr) hkA xB xB_formed xB_key

/-- **In every replay from the other start the passive junction keeps its `(2, 2)` bearer through the event**, at
the supplied readouts: reference `6`, temperature `6/5` before; reference `4`, temperature `4/5` after. -/
theorem replay_B_event {p₁ p₂ : ℝ → Junction × Junction}
    (h : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB p₁ p₂) :
    (p₁ 1).2 = ⟨βB, 6, 6 / 5⟩ ∧ (p₂ 1).2 = ⟨βB, 4, 4 / 5⟩ := by
  have hb0 : (p₁ 0).2.b = βB := by
    rw [h.start]
    rfl
  have hb1 : (p₁ 1).2.b = βB := (seg_passive_bearer h.adm₁ zero_le_one (le_refl 1)).trans hb0
  have hb2 : (p₂ 1).2.b = βB := (thermal.sev_bearer h.ev).trans hb1
  have hk1 : (p₁ 1).2.key = (pA₁ 1).2.key := congrArg Prod.snd h.readouts.1
  have hk2 : (p₂ 1).2.key = (pA₂ 1).2.key := congrArg Prod.snd h.readouts.2
  rw [pA₁_one] at hk1
  rw [pA₂_one] at hk2
  obtain ⟨-, r1, t1⟩ := (key_eq_iff _ _).1 hk1
  obtain ⟨-, r2, t2⟩ := (key_eq_iff _ _).1 hk2
  constructor
  · exact Junction.ext hb1 r1 (t1.trans event_values.2.2.1)
  · exact Junction.ext hb2 r2 (t2.trans event_values.2.2.2)

/-- **The initiator side of every replay from the other start**: the SAME operation acts on the start's OWN
initiator bearer `(1/2, 1/2)` at the kept reference `12`; the installed cold branches become `(1, 1/2, 1/2)`. -/
theorem replay_B_initiator {p₁ p₂ : ℝ → Junction × Junction}
    (h : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB p₁ p₂) :
    (p₁ 1).1 = ⟨βi₂, 12, 6⟩ ∧ (p₂ 1).1 = ⟨βi₂.add 1, 12, 4⟩ ∧ (p₂ 1).1.b.cold = [1, 1 / 2, 1 / 2] := by
  have hb0 : (p₁ 0).1.b = βi₂ := by
    rw [h.start]
    rfl
  have hb1 : (p₁ 1).1.b = βi₂ := (h.adm₁.1.2 1 zero_le_one (le_refl 1)).trans hb0
  have hop : OpRel op (p₁ 1).1 (p₂ 1).1 := h.ev.1
  obtain ⟨-, -, -, hbb, -⟩ := hop
  have hk1 : (p₁ 1).1.key = (pA₁ 1).1.key := congrArg Prod.fst h.readouts.1
  have hk2 : (p₂ 1).1.key = (pA₂ 1).1.key := congrArg Prod.fst h.readouts.2
  rw [pA₁_one] at hk1
  rw [pA₂_one] at hk2
  obtain ⟨-, r1, t1⟩ := (key_eq_iff _ _).1 hk1
  obtain ⟨-, r2, t2⟩ := (key_eq_iff _ _).1 hk2
  have hb2 : (p₂ 1).1.b = βi₂.add 1 := by rw [hbb, hb1]
  refine ⟨Junction.ext hb1 r1 (t1.trans event_values.1), Junction.ext hb2 r2 (t2.trans event_values.2.1), ?_⟩
  rw [hb2]
  rfl

/-- Branch heat flows after the event in the witnessed history: `(4/5, 12/5)`. -/
theorem flows_A : (pA₂ 1).2.flows = [4 / 5, 12 / 5] := by
  rw [pA₂_one]
  show [1 * (solve βA 4).T, 3 * (solve βA 4).T] = [4 / 5, 12 / 5]
  rw [TA]
  norm_num

/-- **The replay differs where the key is silent.**  In every replay from the other start the branch heat flows
after the event are `(8/5, 8/5)`, not the witnessed `(4/5, 12/5)`. -/
theorem replay_B_flows {p₁ p₂ : ℝ → Junction × Junction}
    (h : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB p₁ p₂) :
    (p₂ 1).2.flows = [8 / 5, 8 / 5] ∧ (p₂ 1).2.flows ≠ (pA₂ 1).2.flows := by
  have e : (p₂ 1).2.flows = [8 / 5, 8 / 5] := by
    rw [(replay_B_event h).2]
    show [2 * (4 / 5 : ℝ), 2 * (4 / 5)] = [8 / 5, 8 / 5]
    norm_num
  refine ⟨e, ?_⟩
  rw [e, flows_A]
  intro h'
  have h1 : (8 / 5 : ℝ) = 4 / 5 := (List.cons.inj h').1
  norm_num at h1

/-! ### The supplied profiles are nonconstant on both sides of both segments -/

theorem qA₁_T1 (t : ℝ) : (qA₁ t).1.T = (6 + 6 * t) / 2 := by
  show (solve βi (h₁ t)).T = _
  rw [Ti]
  rfl

theorem qA₁_T2 (t : ℝ) : (qA₁ t).2.T = (6 + 6 * t) / 2 / 5 := by
  show (solve βA (solve βi (h₁ t)).T).T = _
  rw [TA, Ti]
  rfl

theorem qA₂_T1 (t : ℝ) : (qA₂ t).1.T = (9 + 3 * t) / 3 := by
  show (solve (βi.add 1) (h₂ t)).T = _
  rw [Ti']
  rfl

theorem qA₂_T2 (t : ℝ) : (qA₂ t).2.T = (9 + 3 * t) / 3 / 5 := by
  show (solve βA (solve (βi.add 1) (h₂ t)).T).T = _
  rw [TA, Ti']
  rfl

/-- Initiator and passive temperatures both change over `[0, 1]` and over `[1, 2]` in the supplied profiles. -/
theorem profiles_nonconstant :
    (qA₁ 0).1.T ≠ (qA₁ 1).1.T ∧ (qA₁ 0).2.T ≠ (qA₁ 1).2.T ∧
      (qA₂ 1).1.T ≠ (qA₂ 2).1.T ∧ (qA₂ 1).2.T ≠ (qA₂ 2).2.T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qA₁_T1, qA₁_T1]
    norm_num
  · rw [qA₁_T2, qA₁_T2]
    norm_num
  · rw [qA₂_T1, qA₂_T1]
    norm_num
  · rw [qA₂_T2, qA₂_T2]
    norm_num

/-- So every replay from the other start moves on both sides on both positive-duration segments. -/
theorem replay_nonconstant {p₁ p₂ : ℝ → Junction × Junction}
    (h : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB p₁ p₂) :
    (p₁ 0).1.T ≠ (p₁ 1).1.T ∧ (p₁ 0).2.T ≠ (p₁ 1).2.T ∧ (p₂ 1).1.T ≠ (p₂ 2).1.T ∧
      (p₂ 1).2.T ≠ (p₂ 2).2.T := by
  have k10 : thermal.conn.key (p₁ 0) = qA₁ 0 := h.prof₁ 0 (le_refl 0) zero_le_one
  have k11 : thermal.conn.key (p₁ 1) = qA₁ 1 := h.prof₁ 1 zero_le_one (le_refl 1)
  have k21 : thermal.conn.key (p₂ 1) = qA₂ 1 := h.prof₂ 1 (le_refl 1) one_le_two
  have k22 : thermal.conn.key (p₂ 2) = qA₂ 2 := h.prof₂ 2 one_le_two (le_refl 2)
  obtain ⟨n1, n2, n3, n4⟩ := profiles_nonconstant
  have a1 : (p₁ 0).1.T = (qA₁ 0).1.T := congrArg (fun k : JKey × JKey => k.1.T) k10
  have b1 : (p₁ 1).1.T = (qA₁ 1).1.T := congrArg (fun k : JKey × JKey => k.1.T) k11
  have a2 : (p₁ 0).2.T = (qA₁ 0).2.T := congrArg (fun k : JKey × JKey => k.2.T) k10
  have b2 : (p₁ 1).2.T = (qA₁ 1).2.T := congrArg (fun k : JKey × JKey => k.2.T) k11
  have a3 : (p₂ 1).1.T = (qA₂ 1).1.T := congrArg (fun k : JKey × JKey => k.1.T) k21
  have b3 : (p₂ 2).1.T = (qA₂ 2).1.T := congrArg (fun k : JKey × JKey => k.1.T) k22
  have a4 : (p₂ 1).2.T = (qA₂ 1).2.T := congrArg (fun k : JKey × JKey => k.2.T) k21
  have b4 : (p₂ 2).2.T = (qA₂ 2).2.T := congrArg (fun k : JKey × JKey => k.2.T) k22
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, b1]
    exact n1
  · rw [a2, b2]
    exact n2
  · rw [a3, b3]
    exact n3
  · rw [a4, b4]
    exact n4

/-! ## Blocked re-formation, and a hidden guard under a coarser key -/

/-- A formed start whose passive junction allows references in `[5, 100]` only. -/
def xX : Junction × Junction := (solve βi 12, solve βX 6)

theorem xX_formed : thermal.conn.Φ xX :=
  pair_formed βi_inst βX_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (5 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num) event_values.1.symm

/-- **Blocked re-formation.**  The start is formed, the initiator's operation is available, and there is NO shared
event of `addCold 1` from it: the newly supplied temperature `4` is outside the passive junction's installed
range. -/
theorem blocked_reformation : thermal.conn.Φ xX ∧ (∃ y₁, OpRel op xX.1 y₁) ∧ ¬ ∃ y, thermal.conn.SEv op xX y := by
  refine ⟨xX_formed, ⟨_, op_intro one_pos ((thermal_Φ_iff xX).1 xX_formed).1⟩, thermal.blocked ?_⟩
  intro y₁ hop hsolv
  have hy : y₁ = solve (βi.add 1) 12 := op_det hop
  obtain ⟨y, hyf, hb, hr⟩ := hsolv
  have hb' : y.b = βX := hb
  have hr' : y.ref = y₁.T := hr
  have h5 : y.b.lo ≤ y.ref := hyf.2.1
  rw [hb', hr', hy, event_values.2.1] at h5
  have h6 : (5 : ℝ) ≤ 4 := h5
  norm_num at h6

/-- The coarser key: it drops the installed range. -/
def ckey (x : Junction) : ℝ × ℝ × ℝ × ℝ := (x.b.gh, x.b.G, x.ref, x.T)

/-- **A hidden guard under the coarser key.**  The witnessed start and the range-limited start are both formed and
have the same coarse joint key; the operation is witnessed at the first and has no shared event at the second.  So
the operation does not replay at the coarse key: the range test must be retained. -/
theorem coarse_key_hidden_guard :
    thermal.conn.Φ (pA₁ 1) ∧ thermal.conn.Φ xX ∧ pairKey ckey ckey xX = pairKey ckey ckey (pA₁ 1) ∧
      thermal.conn.SEv op (pA₁ 1) (pA₂ 1) ∧ (¬ ∃ y, thermal.conn.SEv op xX y) ∧
      ¬ OpFitAt thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) op := by
  have hk : pairKey ckey ckey xX = pairKey ckey ckey (pA₁ 1) := by
    rw [pA₁_one]
    rfl
  refine ⟨evA.pre, xX_formed, hk, evA, blocked_reformation.2.2, ?_⟩
  intro hfit
  obtain ⟨y', hy', -⟩ := hfit (pA₁ 1) (pA₂ 1) xX evA xX_formed hk
  exact blocked_reformation.2.2 ⟨y', hy'⟩

/-! ## Failure of the idle interleaving -/

/-- The supplied value changes across the event: `6` before, `4` after. -/
theorem sup_changes :
    thermal.sup (solve (βi.add 1) 12) ≠ thermal.sup (solve βi 12) := by
  show (solve (βi.add 1) 12).T ≠ (solve βi 12).T
  rw [event_values.1, event_values.2.1]
  norm_num

/-- **Failure of the idle interleaving** for `addCold 1` between `(solve βi 12, solve βA 6)` and
`(solve (βi.add 1) 12, solve βA 4)`.
1. Holding the old passive present while the initiator changes violates the connector.
2. Changing the passive present first while the initiator is held violates it too.
3. The inherited `pairDyn` has no event making the initiator's change with the passive present held.
4. No two separate idle-partner events join the two presents, in either order, even with the passive re-formation
   admitted as a passive event.
5. Along every zero-span idle-partner run from the start, the initiator's temperature stays `6`. -/
theorem idle_interleaving_fails :
    ¬ thermal.conn.Φ (solve (βi.add 1) 12, solve βA 6) ∧
      ¬ thermal.conn.Φ (solve βi 12, solve βA 4) ∧
      ¬ thermal.conn.pair.E (solve βi 12, solve βA 6) (solve (βi.add 1) 12, solve βA 6) ∧
      (¬ ∃ m, thermal.interleaved.E (solve βi 12, solve βA 6) m ∧
        thermal.interleaved.E m (solve (βi.add 1) 12, solve βA 4)) ∧
      ∀ y, Run thermal.interleaved 1 1 (solve βi 12, solve βA 6) y → y.1.T = 6 := by
  have h1 : ¬ thermal.conn.Φ (solve (βi.add 1) 12, solve βA 6) :=
    thermal.idle_violates (x := (solve βi 12, solve βA 6)) x1_formed sup_changes
  have h2 : ¬ thermal.conn.Φ (solve βi 12, solve βA 4) :=
    thermal.idle_violates (x := (solve (βi.add 1) 12, solve βA 4)) y1_formed (Ne.symm sup_changes)
  refine ⟨h1, h2, fun h => h1 h.2.2, thermal.no_interleaving sup_changes, ?_⟩
  intro y r
  have e : thermal.sup y.1 = thermal.sup (solve βi 12) := thermal.shared_value_fixed_at_an_instant r rfl
  have e' : y.1.T = (solve βi 12).T := e
  rw [e', event_values.1]

/-- **The passive step is not a member event.**  It is neither an event of the passive dynamics (which has none) nor
the identity, so the member-projection premise of `Connected.run_member` fails for this event. -/
theorem passive_step_not_member :
    ¬ (thermal.D₂.E (pA₁ 1).2 (pA₂ 1).2 ∨ (pA₂ 1).2 = (pA₁ 1).2) := by
  rintro (h | h)
  · exact h
  · exact passive_changed h

/-- **No zero-span run of the passive dynamics makes the passive step.** -/
theorem passive_step_not_instant_run : ¬ Run passDyn 1 1 (pA₁ 1).2 (pA₂ 1).2 :=
  fun r => passive_changed (passDyn_zero_span r rfl)

/-- **No idle route at the instant.**  No single event of the inherited `pairDyn`, and no zero-span idle-partner run
of any length (passive re-formation admitted as an event), joins the two event presents. -/
theorem no_idle_route_at_instant :
    ¬ thermal.conn.pair.E (solve βi 12, solve βA 6) (solve (βi.add 1) 12, solve βA 4) ∧
      ¬ Run thermal.interleaved 1 1 (solve βi 12, solve βA 6) (solve (βi.add 1) 12, solve βA 4) := by
  constructor
  · rintro ⟨hc, -, -⟩
    rcases hc with ⟨-, h2⟩ | ⟨-, h1⟩
    · have h2' : (4 : ℝ) = 6 := congrArg Junction.ref h2
      norm_num at h2'
    · have h1' : (solve (βi.add 1) 12).T = (solve βi 12).T := congrArg Junction.T h1
      rw [event_values.1, event_values.2.1] at h1'
      norm_num at h1'
  · intro r
    have h := idle_interleaving_fails.2.2.2.2 _ r
    have h' : (solve (βi.add 1) 12).T = 6 := h
    rw [event_values.2.1] at h'
    norm_num at h'

/-- **The supplied history needs the shared event.**  The inherited idle-partner `pairDyn` realizes the supplied
pieces (labels forgotten) from NO start to NO end: its event at `t = 1` would have to keep the supplied value, and
the supplied readouts there are `6` before and `4` after.  (Adopted from the reviewer's delta probe.) -/
theorem supplied_history_not_idle :
    ¬ ∃ x y, Realizes thermal.conn.pair thermal.conn.key
      ((sesWord 0 1 2 qA₁ qA₂ op).map OpPiece.forget) x y := by
  rintro ⟨x, y, p, -, -, -, -, z, hE, hk, hl, -⟩
  have hE' : thermal.interleaved.E (p 1) z := by
    obtain ⟨hc, hx, hz⟩ := hE
    refine ⟨?_, hx, hz⟩
    rcases hc with h | ⟨h, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h, e⟩
  have hs : z.1.T = (p 1).1.T := thermal.interleaved_event_keeps_sup hE'
  have a : (p 1).1.T = (qA₁ 1).1.T := congrArg (fun k : JKey × JKey => k.1.T) hk
  have b : z.1.T = (qA₂ 1).1.T := congrArg (fun k : JKey × JKey => k.1.T) hl
  rw [a, b, qA₁_T1, qA₂_T1] at hs
  norm_num at hs

/-! ## The Cascade forms, at the operation -/

/-- Replay of `addCold 1` at the joint key, as Cascade's `StepsLift` on formed joint presents. -/
theorem thermal_stepsLift :
    Cascade.Coarsening.StepsLift
      (fun x : {x : Junction × Junction // thermal.conn.dyn.Φ x} => thermal.conn.key x.1)
      (fun x y : {x : Junction × Junction // thermal.conn.dyn.Φ x} => thermal.conn.SEv op x.1 y.1) :=
  (Conn.opFitAt_iff_stepsLift thermal.conn op).1 (thermal_opFitAt op)

/-- The one-operation joint dynamics at Cascade's formed-relative interface. -/
theorem thermal_backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary thermal.conn.key)
      (RunRel (withEv thermal.conn.dyn (thermal.conn.SEv op) (thermal.conn.sev_formed op))) :=
  Conn.op_backAtTargets (S := thermal.conn) initDyn_segFit passDyn_segFit (thermal_opFitAt op)

end

end ASIInterp.Dynamics.Thermal
