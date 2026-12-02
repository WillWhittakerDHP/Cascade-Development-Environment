import ASIDyn.Dynamics13.Math.Finite

/-!
# ASIDyn.Dynamics13.Interp.Present — a panel read at one present: selector and lamp

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 case "Present observation".  An interpreted instance of the common interface
(`ASIDyn.Dynamics13.Math.Inquiry`, `Finite`).  File `History` is not used: a case here is one present, not a
history.

## The three inputs

* **Model.**  A `Panel` holds a selector position (`localPos`, `remotePos`) and a lamp value (`lit`, `unlit`).
  `allPanels : Model Panel` admits all four combinations; no law couples the selector to the lamp.  A case is
  `Case := At Moment.recorded Panel`, and the declared model is `panel := allPanels.atInstant Moment.recorded`.
* **Observations.**  `selectorProbe` and `lampProbe`, both built by `At.probe`: subject `Part.selector` /
  `Part.lamp`, stamp `Stamp.at Moment.recorded` (`selector_stamp`, `lamp_stamp`, `same_present`), resolution `id`.
* **Question.**  `lampIsLit c`: the lamp of the present of the case is lit.

## The three records and their findings

| record | definition | finding | rule | evidence |
|---|---|---|---|---|
| `recFull` | selector `localPos`, lamp `lit` | `DeterminedTrue` (`full_determinedTrue`) | `DeterminedTrue.intro` | survivor `localLit`; `lit_of_full` on every survivor |
| `recNoLamp` | selector `localPos` | `Mixed` (`noLamp_mixed`) | `Mixed.intro` | survivors `localLit` (yes) and `localUnlit` (no) |
| `recBothLamp` | selector `localPos`, lamp `lit`, lamp `unlit` | `Impossible` (`bothLamp_impossible`) | `impossible_of_conflicting_reports`, `Impossible.mono` | `lit_ne_unlit`; the model itself has a case (`panel_feasible`) |

`computed` gives the same three tags from the finite search (`verdict`, by `decide`).  Its completeness premise is
the `Fintype Panel` instance listing the four presents, carried to `Case` by the interface's `At.fintype`.

## What each record lacks

| record | what is lacking | stated by | status of the lacking item |
|---|---|---|---|
| `recFull` | nothing | — | — |
| `recNoLamp` | an observation: the lamp reading | `lamp_settles : Settles panel recNoLamp lampProbe.value lampIsLit` | reading `lit` gives record 1 (`recFull_eq`, determined true); reading `unlit` gives `noLamp_unlit_determinedFalse` |
| `recNoLamp` | (the proof premise of the determined-true rule) | `noLamp_pending` (`DeterminedTrue.pending`) | false in the declared model (`noLamp_pending_refuted`); not something left to prove |
| `recBothLamp` | a surviving case | `bothLamp_pending` (`DeterminedTrue.pendingCase`) | there is none (`bothLamp_pending_refuted`) |

## What "the same present" is in the mathematics

No rule in the interface reads a stamp or a subject.  Three separate facts:

* **Labels.**  `At` and `At.probe` make the stamps of the two probes agree as labels by construction
  (`same_present`).  That agreement is a premise of no finding.
* **The instant is a phantom index.**  `findings_any_instant`: the three findings hold on `At t Panel` for every
  instant `t` of every time type, each obtained from the finding at `Moment.recorded` along `toRecorded`.  A report
  at `t` is the report at `Moment.recorded` on the same present (`selector_report_any_instant`,
  `lamp_report_any_instant`).  Nothing in a finding depends on which instant the case type names.
* **What the findings do depend on.**  The two lamp reports of record 3 conflict because both read one field,
  `Panel.lamp`, of one present; `raw_probe_stamp_not_read` shows the conflict for every choice of subjects and
  stamps.  The two-present record is feasible (`two_presents_feasible`) because its two probes read different
  components of a pair (`Prod.fst`, `Prod.snd`); that their stamps differ (`two_stamps_differ`) is not a premise.

So "the selector and the lamp are read at the same present" is represented by the case being one `Panel`.  A record
about two presents needs a case type that holds two presents (`TwoCase`), or a history.

Scope.  Relative to the declared family `panel` and the declared reading maps.  Nothing here says a physical panel
admits all four combinations, that a physical lamp is two-valued, or that either instrument reads exactly.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Present

open ASIMath.Inquiry

/-! ## The model -/

/-- The selector positions.  (`local` is a Lean keyword, hence the suffix.) -/
inductive Selector : Type
  | localPos
  | remotePos
  deriving DecidableEq, Repr

/-- The lamp values. -/
inductive Lamp : Type
  | lit
  | unlit
  deriving DecidableEq, Repr

/-- The content of one present of the panel. -/
structure Panel : Type where
  selector : Selector
  lamp : Lamp
  deriving DecidableEq, Repr

/-- **Completeness of the search**: the four listed presents are every `Panel`.  With the interface's `At.fintype`
this is the `Fintype` premise of `verdict`. -/
instance : Fintype Panel :=
  ⟨{⟨Selector.localPos, Lamp.lit⟩, ⟨Selector.localPos, Lamp.unlit⟩,
      ⟨Selector.remotePos, Lamp.lit⟩, ⟨Selector.remotePos, Lamp.unlit⟩},
    fun ⟨s, v⟩ => by cases s <;> cases v <;> decide⟩

/-- Every combination of selector position and lamp value is admissible. -/
def allPanels : Model Panel := ⟨fun _ => True⟩

/-- The instant named by the record. -/
inductive Moment : Type
  | recorded
  deriving DecidableEq, Repr

/-- **A case**: a panel present, with `Moment.recorded` as the instant in its type. -/
abbrev Case : Type := At Moment.recorded Panel

/-- **The declared model**: all panels, as cases at `Moment.recorded`. -/
def panel : Model Case := allPanels.atInstant Moment.recorded

instance : DecidablePred panel.Adm := fun _ => inferInstanceAs (Decidable True)

theorem panel_adm (c : Case) : panel.Adm c := trivial

/-! ## The probes: subject, time, resolution -/

/-- What is read. -/
inductive Part : Type
  | selector
  | lamp
  deriving DecidableEq, Repr

/-- The selector reading: subject the selector, stamp the instant of the case type, resolution `id`. -/
def selectorProbe : Probe Case Part Moment Selector Selector :=
  At.probe Part.selector Panel.selector id

/-- The lamp reading: subject the lamp, stamp the instant of the case type, resolution `id`. -/
def lampProbe : Probe Case Part Moment Lamp Lamp :=
  At.probe Part.lamp Panel.lamp id

theorem selector_stamp : selectorProbe.stamp = Stamp.at Moment.recorded := At.probe_stamp _ _ _

theorem lamp_stamp : lampProbe.stamp = Stamp.at Moment.recorded := At.probe_stamp _ _ _

/-- The two probes carry the same stamp.  This is an equality of labels, given by `At.probe`.  No rule reads a
stamp, and no finding below has this equality as a premise. -/
theorem same_present : selectorProbe.stamp = lampProbe.stamp := selector_stamp.trans lamp_stamp.symm

/-- A selector report fixes the selector of the present. -/
theorem selector_report_iff (s : Selector) (c : Case) : selectorProbe.reports s c ↔ c.present.selector = s :=
  At.probe_reports_iff Part.selector Panel.selector id s c

/-- A lamp report fixes the lamp of the present. -/
theorem lamp_report_iff (v : Lamp) (c : Case) : lampProbe.reports v c ↔ c.present.lamp = v :=
  At.probe_reports_iff Part.lamp Panel.lamp id v c

/-! ## The observations and the three records -/

/-- The selector reported `localPos`. -/
abbrev selLocal : Obs Case := selectorProbe.reports Selector.localPos

/-- The lamp reported `lit`. -/
abbrev lampLitRep : Obs Case := lampProbe.reports Lamp.lit

/-- The lamp reported `unlit`. -/
abbrev lampUnlitRep : Obs Case := lampProbe.reports Lamp.unlit

/-- **Record 1**: selector `localPos` and lamp `lit`. -/
abbrev recFull : Obs Case := selLocal.and lampLitRep

/-- **Record 2**: record 1 without the lamp reading. -/
abbrev recNoLamp : Obs Case := selLocal

/-- **Record 3**: selector `localPos` and both lamp values. -/
abbrev recBothLamp : Obs Case := selLocal.and (lampLitRep.and lampUnlitRep)

/-- Record 1 is record 2 with the lamp reading `lit` added, in the form `Settles` speaks about. -/
theorem recFull_eq : recFull = recNoLamp.and (Obs.reading lampProbe.value Lamp.lit) := rfl

/-! ## The question -/

/-- **The question**: the lamp of the present of the case is lit. -/
def lampIsLit (c : Case) : Prop := c.present.lamp = Lamp.lit

instance : DecidablePred lampIsLit := fun c => inferInstanceAs (Decidable (c.present.lamp = Lamp.lit))

/-! ## The two named cases -/

/-- Selector local, lamp lit. -/
def localLit : Case := ⟨⟨Selector.localPos, Lamp.lit⟩⟩

/-- Selector local, lamp unlit. -/
def localUnlit : Case := ⟨⟨Selector.localPos, Lamp.unlit⟩⟩

theorem lit_ne_unlit : Lamp.lit ≠ Lamp.unlit := by decide

theorem localLit_lit : lampIsLit localLit := rfl

theorem localUnlit_not_lit : ¬ lampIsLit localUnlit := by decide

/-- The declared model has a case: an impossible record below is about the record, not about a vacant model. -/
theorem panel_feasible : Feasible panel Obs.none := Feasible.intro localLit trivial trivial

/-! ## Record 1: selector local, lamp lit — determined true -/

/-- The surviving case. -/
theorem localLit_full : recFull localLit := ⟨rfl, rfl⟩

/-- **Case-specific step.**  On every case compatible with record 1 the lamp is lit: the lamp report at resolution
`id` is the question.  The selector report and admissibility are not used. -/
theorem lit_of_full (c : Case) (h : recFull c) : lampIsLit c :=
  (lamp_report_iff Lamp.lit c).1 h.2

/-- **Finding for record 1.** -/
theorem full_determinedTrue : DeterminedTrue panel recFull lampIsLit :=
  DeterminedTrue.intro localLit trivial localLit_full fun c _ h => lit_of_full c h

theorem full_finding : Finding panel recFull lampIsLit Verdict.yes :=
  Finding.yes full_determinedTrue

/-- The witness, written out: an admissible case compatible with record 1 where the lamp is lit. -/
theorem full_witness : panel.Adm localLit ∧ recFull localLit ∧ lampIsLit localLit :=
  ⟨trivial, localLit_full, localLit_lit⟩

/-! ## Record 2: selector local only — mixed -/

/-- **Finding for record 2.**  Two surviving cases with opposite answers. -/
theorem noLamp_mixed : Mixed panel recNoLamp lampIsLit :=
  Mixed.intro localLit localUnlit trivial rfl localLit_lit trivial rfl localUnlit_not_lit

theorem noLamp_finding : Finding panel recNoLamp lampIsLit Verdict.mixed :=
  Finding.mixed noLamp_mixed

/-- The two witnesses, written out. -/
theorem noLamp_witnesses :
    (panel.Adm localLit ∧ recNoLamp localLit ∧ lampIsLit localLit) ∧
      (panel.Adm localUnlit ∧ recNoLamp localUnlit ∧ ¬ lampIsLit localUnlit) :=
  ⟨⟨trivial, rfl, localLit_lit⟩, ⟨trivial, rfl, localUnlit_not_lit⟩⟩

theorem noLamp_not_determinedTrue : ¬ DeterminedTrue panel recNoLamp lampIsLit :=
  not_determinedTrue_of_counter localUnlit trivial rfl localUnlit_not_lit

theorem noLamp_not_determinedFalse : ¬ DeterminedFalse panel recNoLamp lampIsLit :=
  not_determinedFalse_of_counter localLit trivial rfl localLit_lit

/-- **Case-specific step.**  Two cases with the same lamp value answer the question alike. -/
theorem lit_of_same_lamp {c₁ c₂ : Case} {b : Lamp} (e₁ : lampProbe.value c₁ = b) (e₂ : lampProbe.value c₂ = b)
    (p : lampIsLit c₁) : lampIsLit c₂ :=
  e₂.trans (e₁.symm.trans p)

/-- **The missing observation.**  On top of record 2, a lamp reading leaves no mixed fiber: the lamp reading is
what record 2 lacks. -/
theorem lamp_settles : Settles panel recNoLamp lampProbe.value lampIsLit := fun _ h => by
  obtain ⟨⟨c₁, -, o₁, p₁⟩, ⟨c₂, -, o₂, p₂⟩⟩ := mixed_iff.1 h
  exact p₂ (lit_of_same_lamp o₁.2 o₂.2 p₁)

/-- The same, as determination on the cases surviving record 2 (interface `settles_iff_determines`). -/
theorem lamp_determines_after_selector :
    Cascade.Determination.Determines (panel.restrict recNoLamp).family lampProbe.value lampIsLit :=
  (settles_iff_determines panel recNoLamp lampProbe.value lampIsLit).1 lamp_settles

/-- The other value of the settling reading: with lamp `unlit` added, record 2 is determined false. -/
theorem noLamp_unlit_determinedFalse : DeterminedFalse panel (recNoLamp.and lampUnlitRep) lampIsLit :=
  DeterminedFalse.intro localUnlit trivial ⟨rfl, rfl⟩ fun c _ h hl =>
    lit_ne_unlit (hl.symm.trans ((lamp_report_iff Lamp.unlit c).1 h.2))

/-- The determined-true rule on record 2, with the survivor `localLit` in hand. -/
def noLamp_pending : Pending (DeterminedTrue panel recNoLamp lampIsLit) :=
  DeterminedTrue.pending localLit trivial rfl

/-- Its missing premise, exactly: every admissible selector-local case has the lamp lit. -/
theorem noLamp_pending_missing :
    noLamp_pending.Missing = ∀ c, panel.Adm c → recNoLamp c → lampIsLit c := rfl

/-- The declared model refutes that premise: `localUnlit` is admissible, selector-local and not lit. -/
theorem noLamp_pending_refuted : ¬ noLamp_pending.Missing :=
  fun h => localUnlit_not_lit (h localUnlit trivial rfl)

/-- Across cases: the selector reading conflates `localLit` and `localUnlit` on the question. -/
theorem selector_conflates :
    Cascade.Determination.Conflates panel.family selectorProbe.value lampIsLit :=
  noLamp_mixed.conflates

/-- So the selector reading does not determine the question on the declared family. -/
theorem selector_not_determines :
    ¬ Cascade.Determination.Determines panel.family selectorProbe.value lampIsLit :=
  noLamp_mixed.not_determines

/-! ## Record 3: both lamp values — impossible -/

/-- The two lamp reports alone are an impossible record, in this model and in any other on `Case`. -/
theorem lamp_conflict_impossible : Impossible panel (lampLitRep.and lampUnlitRep) :=
  impossible_of_conflicting_reports panel lampProbe lit_ne_unlit

/-- **Finding for record 3.**  Adding the selector report keeps it impossible. -/
theorem bothLamp_impossible : Impossible panel recBothLamp :=
  Impossible.mono (fun _ hc ho => ⟨hc, ho.2⟩) lamp_conflict_impossible

theorem bothLamp_finding : Finding panel recBothLamp lampIsLit Verdict.impossible :=
  Finding.impossible bothLamp_impossible

/-- Record 3 does not determine the question true. -/
theorem bothLamp_not_determinedTrue : ¬ DeterminedTrue panel recBothLamp lampIsLit :=
  fun h => h.feasible.not_impossible bothLamp_impossible

/-- Nor false. -/
theorem bothLamp_not_determinedFalse : ¬ DeterminedFalse panel recBothLamp lampIsLit :=
  fun h => h.feasible.not_impossible bothLamp_impossible

/-- The universal premise of the determined-true rule holds on record 3 (from the `lit` report). -/
theorem bothLamp_all_lit : ∀ c, panel.Adm c → recBothLamp c → lampIsLit c :=
  fun c _ h => (lamp_report_iff Lamp.lit c).1 h.2.1

/-- The universal premise of the determined-false rule holds on record 3 as well (from the `unlit` report). -/
theorem bothLamp_all_unlit : ∀ c, panel.Adm c → recBothLamp c → ¬ lampIsLit c :=
  fun c _ h hl => lit_ne_unlit (hl.symm.trans ((lamp_report_iff Lamp.unlit c).1 h.2.2))

/-- The determined-true rule on record 3 with its universal premise in hand (interface
`DeterminedTrue.pendingCase`). -/
def bothLamp_pending : Pending (DeterminedTrue panel recBothLamp lampIsLit) :=
  DeterminedTrue.pendingCase bothLamp_all_lit

/-- **The missing premise**, exactly: a surviving case, that is, feasibility of record 3. -/
theorem bothLamp_pending_missing : bothLamp_pending.Missing = Feasible panel recBothLamp := rfl

/-- There is none. -/
theorem bothLamp_pending_refuted : ¬ bothLamp_pending.Missing :=
  fun h => Feasible.not_impossible (M := panel) (o := recBothLamp) h bothLamp_impossible

/-! ## The same three findings by computation -/

/-- The finite search over the four cases returns the three tags. -/
theorem computed :
    verdict panel recFull lampIsLit = Verdict.yes ∧
      verdict panel recNoLamp lampIsLit = Verdict.mixed ∧
      verdict panel recBothLamp lampIsLit = Verdict.impossible := by
  decide

/-! ## The instant of the case type is a phantom index -/

/-- The present of a case at any instant, as a case at `Moment.recorded`. -/
def toRecorded {T : Type} {t : T} (c : At t Panel) : Case := ⟨c.present⟩

/-- A selector report at any instant `t` is the report of `selectorProbe` on the same present. -/
theorem selector_report_any_instant {T : Type} (t : T) (s : Selector) (c : At t Panel) :
    (At.probe (t := t) Part.selector Panel.selector id).reports s c ↔ selectorProbe.reports s (toRecorded c) :=
  Iff.rfl

/-- A lamp report at any instant `t` is the report of `lampProbe` on the same present. -/
theorem lamp_report_any_instant {T : Type} (t : T) (v : Lamp) (c : At t Panel) :
    (At.probe (t := t) Part.lamp Panel.lamp id).reports v c ↔ lampProbe.reports v (toRecorded c) :=
  Iff.rfl

/-- **The three findings at every instant.**  For any instant `t` of any time type, the three records read on
`At t Panel` have the same three findings; each follows from the finding at `Moment.recorded` along `toRecorded`.
The instant named by the case type is a premise of none of them. -/
theorem findings_any_instant {T : Type} (t : T) :
    DeterminedTrue (allPanels.atInstant t) (fun c => recFull (toRecorded c)) (fun c => lampIsLit (toRecorded c)) ∧
      Mixed (allPanels.atInstant t) (fun c => recNoLamp (toRecorded c)) (fun c => lampIsLit (toRecorded c)) ∧
      Impossible (allPanels.atInstant t) (fun c => recBothLamp (toRecorded c)) :=
  ⟨full_determinedTrue.pull toRecorded (fun _ hc ho => ⟨hc, ho⟩) ⟨localLit.present⟩ trivial localLit_full,
    noLamp_mixed.lift toRecorded (fun c' hc ho => ⟨⟨c'.present⟩, hc, ho, rfl⟩),
    bothLamp_impossible.pull toRecorded (fun _ hc ho => ⟨hc, ho⟩)⟩

/-! ## A record about two presents needs a case that holds two presents (contrast; not one of the three records) -/

/-- Two instants. -/
inductive Tick : Type
  | earlier
  | later

/-- **A two-present case**: a pair of panel presents, typed at `Tick.earlier` and `Tick.later`. -/
abbrev TwoCase : Type := At Tick.earlier Panel × At Tick.later Panel

/-- All pairs are admissible; no condition joins the two presents. -/
def twoPresents : Model TwoCase := (allPanels.atInstant Tick.earlier).prod (allPanels.atInstant Tick.later)

/-- The lamp of the first component of the pair. -/
def lampEarlier : Probe TwoCase Part Tick Lamp Lamp :=
  (At.probe (t := Tick.earlier) Part.lamp Panel.lamp id).comap Prod.fst

/-- The lamp of the second component of the pair. -/
def lampLater : Probe TwoCase Part Tick Lamp Lamp :=
  (At.probe (t := Tick.later) Part.lamp Panel.lamp id).comap Prod.snd

/-- The two probes carry different stamps.  This is an inequality of labels.  It is not a premise of
`two_presents_feasible`. -/
theorem two_stamps_differ : lampEarlier.stamp ≠ lampLater.stamp := fun h => by
  have h' : Tick.earlier = Tick.later := Stamp.at.inj h
  cases h'

/-- **Readings of different components do not conflict.**  `lit` on the first component and `unlit` on the second
have a surviving pair.  The reason is that `lampEarlier` reads `Prod.fst` and `lampLater` reads `Prod.snd`. -/
theorem two_presents_feasible :
    Feasible twoPresents ((lampEarlier.reports Lamp.lit).and (lampLater.reports Lamp.unlit)) :=
  Feasible.intro (⟨⟨Selector.localPos, Lamp.lit⟩⟩, ⟨⟨Selector.localPos, Lamp.unlit⟩⟩) ⟨trivial, trivial⟩
    ⟨rfl, rfl⟩

theorem two_presents_not_impossible :
    ¬ Impossible twoPresents ((lampEarlier.reports Lamp.lit).and (lampLater.reports Lamp.unlit)) :=
  two_presents_feasible.not_impossible

/-- **Neither stamp nor subject is read.**  Two probes on `Case` that read the lamp of the present, with any
subjects `u`, `u'` and any stamps `s`, `s'`, conflict on `lit` and `unlit`: both read one field of one present.
With `u = u' = Part.lamp` and `s = s' = Stamp.at Moment.recorded` these are the two reports of `lampProbe`. -/
theorem raw_probe_stamp_not_read {S T : Type} (u u' : S) (s s' : Stamp T) :
    Impossible panel
      (((Probe.exact u s fun c : Case => c.present.lamp).reports Lamp.lit).and
        ((Probe.exact u' s' fun c : Case => c.present.lamp).reports Lamp.unlit)) :=
  Impossible.intro fun c _ h => Obs.reading_conflict (fun c : Case => c.present.lamp) lit_ne_unlit c h

end ASIInterp.Dynamics13.Present
