import Cascade

/-!
# ASIDyn.Dynamics13.Math.Inquiry — model, observations, question, proof-bearing findings

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 construction.  Generic over the type of cases.  No case-specific branch: no definition or statement here
names a furnace, a basin or any particular model.  A few comments point to downstream uses in the case files.

## The three inputs

* **Model.**  `Model C` is a declared family of cases: a type `C` of alternatives and an admissibility predicate
  `Adm`.  A case may be a present, an endpoint pair, or an actual history witness (file `History`).
* **Observations.**  `Obs C` is a predicate on cases.  `Obs.reading r v` says the readout `r` has the value `v`;
  `Obs.and`, `Obs.all` conjoin; `Obs.none` is the empty record.  A `Probe` is a reading that carries its subject,
  its time stamp and its resolution map; `Probe.reports` is the observation "the probe reported `r`".
* **Question.**  A fixed proposition `φ : C → Prop` on cases.

`M.fiber o` is the set of admissible cases compatible with the record `o`: the cases that survive.

## The four findings (inherited statuses, read on the fiber)

| finding | definition | evidence required |
|---|---|---|
| `Impossible M o` | `Cascade.QuestionStatus.Inconsistent (M.fiber o)` | a refutation of every admissible compatible case |
| `DeterminedTrue M o φ` | `Cascade.QuestionStatus.Entailed (M.fiber o) φ` | one admissible compatible case, and `φ` on all of them |
| `DeterminedFalse M o φ` | `Cascade.QuestionStatus.Excluded (M.fiber o) φ` | one admissible compatible case, and `¬ φ` on all of them |
| `Mixed M o φ` | `Cascade.QuestionStatus.MixedAnswers (M.fiber o) φ` | two admissible compatible cases with opposite answers |

`Finding M o φ v` packages a finding with its tag `v : Verdict`.  `Finding.unique` (from the inherited
`exclusive`) says the tag is determined by the model, record and question.  `Finding.some_tag` (from the inherited
`exhaustive`, classical) says some tag is correct; it does not say which.

## Records across cases

With a record map `ρ : C → B`, `Mixed M (Obs.reading ρ b) φ` gives `Cascade.Determination.Conflates` on the
family of admissible cases (`Mixed.conflates`), and determination of `φ` by `ρ` on that family is exactly the
absence of a mixed fiber (`determines_iff_no_mixed`, the inherited `determines_iff_no_mixed_fiber`).  A fiber with
no case is `Impossible`; it is not mixed and it does not obstruct determination.

## Existence, and an empty model

`Feasible M o` is the positive existence statement (the negation of `Impossible`).  `Model.Vacant` marks a model
with no case; on such a model every record is impossible, so an impossible finding there is about the model.

## Changing the input

`Impossible.mono`, `DeterminedTrue.refine`, `DeterminedFalse.refine` (more observations or a smaller model keep the
finding, the determined ones given a surviving case); `Mixed.weaken` (fewer observations or a larger model keep a
mixed finding).  `Mixed.push`, `DeterminedTrue.pull` and their companions move a finding along an explicit map of
cases (a correspondence); each states the direction it needs.  `Probe.comap` carries a probe along such a map.
`DeterminedFalse.impossible_restrict` and `DeterminedTrue.feasible_restrict` pass from a connector asked as a
question to the model with the connector imposed (`Model.restrict`).

## Unresolved

`Pending G` records a rule application to a goal `G` whose premise `Missing` has not been proved, together with the
checked step `settle : Missing → G`.  It is a report on the evidence in hand.  It is not a status: every goal, true
or false, has a `Pending` (`Pending.uninformative`), so holding one says nothing about `G`, about impossibility or about
mixed answers.  `Pending.close` discharges it when the premise is supplied.  `DeterminedTrue.pending`,
`DeterminedFalse.pending`, `Mixed.pendingNo`, `Mixed.pendingYes`, `Impossible.pending` are the rule-shaped ones.
`DeterminedTrue.pendingCase` / `DeterminedFalse.pendingCase` hold the universal proof and name the missing surviving
case.  A missing *observation* is named differently: `Settles M o ρ φ` says a reading of `ρ` added to `o` leaves no
mixed fiber (`settles_iff_determines`, `Settles.finding`).

Scope.  Everything is relative to the declared family `M` and the declared reading maps.  Nothing here says a
declared model is the physical system, or that an instrument has the declared resolution.
-/

set_option autoImplicit false

namespace ASIMath.Inquiry

open Cascade.QuestionStatus

universe u v w x y z

/-! ## Model and observations -/

/-- **A declared model**: a family of cases, given by an admissibility predicate on a type of alternatives. -/
structure Model (C : Type u) where
  /-- The admissible cases. -/
  Adm : C → Prop

/-- **An observation**: a predicate on cases.  A case is compatible with the observation when it holds. -/
abbrev Obs (C : Type u) : Type u := C → Prop

namespace Obs
variable {C : Type u}

/-- The empty record: every case is compatible. -/
def none : Obs C := fun _ => True

/-- Both observations. -/
def and (o₁ o₂ : Obs C) : Obs C := fun c => o₁ c ∧ o₂ c

/-- Every observation of a list. -/
def all (os : List (Obs C)) : Obs C := fun c => ∀ o, o ∈ os → o c

/-- **A reading with its reported value**: the readout `r` has the value `v`. -/
def reading {B : Type v} (r : C → B) (v : B) : Obs C := fun c => r c = v

theorem and_iff {o₁ o₂ : Obs C} {c : C} : (o₁.and o₂) c ↔ o₁ c ∧ o₂ c := Iff.rfl

theorem and_left {o₁ o₂ : Obs C} {c : C} (h : (o₁.and o₂) c) : o₁ c := h.1
theorem and_right {o₁ o₂ : Obs C} {c : C} (h : (o₁.and o₂) c) : o₂ c := h.2

theorem all_nil (c : C) : (all ([] : List (Obs C))) c := fun _ h => absurd h List.not_mem_nil

theorem all_cons {o : Obs C} {os : List (Obs C)} {c : C} : (all (o :: os)) c ↔ o c ∧ (all os) c := by
  constructor
  · intro h
    exact ⟨h o List.mem_cons_self, fun o' ho' => h o' (List.mem_cons_of_mem _ ho')⟩
  · intro h o' ho'
    rcases List.mem_cons.1 ho' with e | e
    · rw [e]; exact h.1
    · exact h.2 o' e

/-- Two different reported values of one readout are never both compatible with a case. -/
theorem reading_conflict {B : Type v} (r : C → B) {v v' : B} (hne : v ≠ v') (c : C) :
    ¬ ((reading r v).and (reading r v')) c :=
  fun h => hne (h.1.symm.trans h.2)

end Obs

/-! ## Probes: subject, time, resolution -/

/-- When a reading is taken: at an instant, over a closed span, or with no time in the case data. -/
inductive Stamp (T : Type w) : Type w
  | at (t : T) : Stamp T
  | over (a b : T) : Stamp T
  | untimed : Stamp T

/-- **A probe.**  `subject` says what is read, `stamp` when, `quantity` is the value the case has there, and
`resolve` is what the instrument reports for a value: its resolution.  The reported value of a case is
`resolve (quantity c)`.  `subject` and `stamp` are labels kept with the reading; the mathematics reads `quantity`
and `resolve`.  Constructors that tie the stamp to the quantity for history cases are in file `History`. -/
structure Probe (C : Type u) (S : Type v) (T : Type w) (X : Type x) (R : Type y) where
  subject : S
  stamp : Stamp T
  quantity : C → X
  resolve : X → R

namespace Probe
variable {C : Type u} {S : Type v} {T : Type w} {X : Type x} {R : Type y}

/-- What the probe reports on a case. -/
def value (P : Probe C S T X R) (c : C) : R := P.resolve (P.quantity c)

/-- **The observation "the probe reported `r`".** -/
def reports (P : Probe C S T X R) (r : R) : Obs C := Obs.reading P.value r

/-- A probe at full resolution: it reports the quantity itself. -/
def exact (subject : S) (stamp : Stamp T) (quantity : C → X) : Probe C S T X X :=
  ⟨subject, stamp, quantity, id⟩

/-- The same probe read at a coarser resolution. -/
def coarsen {R' : Type z} (P : Probe C S T X R) (g : R → R') : Probe C S T X R' :=
  ⟨P.subject, P.stamp, P.quantity, fun x => g (P.resolve x)⟩

theorem reports_iff (P : Probe C S T X R) (r : R) (c : C) : P.reports r c ↔ P.resolve (P.quantity c) = r :=
  Iff.rfl

/-- A case whose quantity is `x` is compatible with the report `resolve x`. -/
theorem reports_of_quantity (P : Probe C S T X R) {c : C} {x : X} (h : P.quantity c = x) :
    P.reports (P.resolve x) c := by
  show P.resolve (P.quantity c) = P.resolve x
  rw [h]

/-- **Coarsening weakens the record**: a case compatible with a report is compatible with its coarsened
report.  The converse needs `g` injective on the reported values that occur. -/
theorem reports_coarsen {R' : Type z} (P : Probe C S T X R) (g : R → R') (r : R) (c : C)
    (h : P.reports r c) : (P.coarsen g).reports (g r) c :=
  congrArg g h

/-- **Conflicting reports of one probe** are compatible with no case, in any model. -/
theorem reports_conflict (P : Probe C S T X R) {r r' : R} (hne : r ≠ r') (c : C) :
    ¬ ((P.reports r).and (P.reports r')) c :=
  Obs.reading_conflict P.value hne c

/-- **Transport of a probe along a map of cases**: the same subject, stamp and resolution, read on the image.
Use it to read a component of a paired case (`Prod.fst`, `Prod.snd`) or the image under a correspondence. -/
def comap {C' : Type z} (P : Probe C S T X R) (f : C' → C) : Probe C' S T X R :=
  ⟨P.subject, P.stamp, fun c => P.quantity (f c), P.resolve⟩

theorem reports_comap {C' : Type z} (P : Probe C S T X R) (f : C' → C) (r : R) (c' : C') :
    (P.comap f).reports r c' ↔ P.reports r (f c') := Iff.rfl

/-- At full resolution a report fixes the quantity. -/
theorem exact_reports {subject : S} {stamp : Stamp T} {quantity : C → X} {x : X} {c : C} :
    (exact subject stamp quantity).reports x c ↔ quantity c = x :=
  Iff.rfl

end Probe

/-! ## Cases that are one present at a declared instant -/

/-- **A present at the declared instant `t`.**  The instant is an index of the case type.  Probes built with
`At.probe` on cases of this type all carry the stamp `Stamp.at t`, so their labels agree by construction.  That is
all the index does: no rule reads it, and every finding on `At t V` is the same finding on `At t' V`
(`At.reindex`, `finding_reindex`).  What makes two readings "of the same present" in the mathematics is
that both read one case, and a case of this type is one present.  If time is to matter mathematically the case
type has to hold it: a pair of presents, or a history (file `History`). -/
structure At {T : Type w} (t : T) (V : Type u) where
  present : V

/-- A reading of a present at the declared instant; its stamp is that instant. -/
def At.probe {T : Type w} {t : T} {V : Type u} {S : Type v} {X : Type x} {R : Type y} (subject : S)
    (ch : V → X) (res : X → R) : Probe (At t V) S T X R :=
  ⟨subject, Stamp.at t, fun c => ch c.present, res⟩

theorem At.probe_stamp {T : Type w} {t : T} {V : Type u} {S : Type v} {X : Type x} {R : Type y} (subject : S)
    (ch : V → X) (res : X → R) : (At.probe (t := t) subject ch res).stamp = Stamp.at t := rfl

/-- A report of an `At.probe` is the resolved channel value of the present. -/
theorem At.probe_reports_iff {T : Type w} {t : T} {V : Type u} {S : Type v} {X : Type x} {R : Type y}
    (subject : S) (ch : V → X) (res : X → R) (r : R) (c : At t V) :
    (At.probe (t := t) subject ch res).reports r c ↔ res (ch c.present) = r := Iff.rfl

/-- A model of presents, placed at the declared instant `t`. -/
def Model.atInstant {T : Type w} (t : T) {V : Type u} (M : Model V) : Model (At t V) :=
  ⟨fun c => M.Adm c.present⟩

/-- The same present, re-indexed at another instant. -/
def At.reindex {T : Type w} {t : T} (t' : T) {V : Type u} (c : At t V) : At t' V := ⟨c.present⟩

/-- A report of an `At.probe` does not depend on the instant: it is the same report on the re-indexed case. -/
theorem At.probe_reports_reindex {T : Type w} {t : T} (t' : T) {V : Type u} {S : Type v} {X : Type x}
    {R : Type y} (subject : S) (ch : V → X) (res : X → R) (r : R) (c : At t V) :
    (At.probe (t := t) subject ch res).reports r c ↔
      (At.probe (t := t') subject ch res).reports r (c.reindex t') := Iff.rfl

/-! ## The surviving cases and the four findings -/

section Findings
variable {C : Type u}

/-- **The surviving cases**: admissible and compatible with the record. -/
def Model.fiber (M : Model C) (o : Obs C) : C → Prop := fun c => M.Adm c ∧ o c

/-- The fiber is the meet of the family and the observation, as in Cascade's observation restriction. -/
theorem Model.fiber_eq_inf (M : Model C) (o : Obs C) : M.fiber o = M.Adm ⊓ o := rfl

/-- The model with a further law imposed. -/
def Model.restrict (M : Model C) (P : C → Prop) : Model C := ⟨fun c => M.Adm c ∧ P c⟩

theorem Model.fiber_restrict (M : Model C) (P : C → Prop) (o : Obs C) :
    (M.restrict P).fiber o = M.fiber (Obs.and P o) := by
  funext c
  exact propext ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **Paired cases**: the family of pairs of admissible cases of two models, with no condition between them.
A connector between the components is imposed afterwards by `Model.restrict`. -/
def Model.prod {C' : Type v} (M : Model C) (M' : Model C') : Model (C × C') :=
  ⟨fun c => M.Adm c.1 ∧ M'.Adm c.2⟩

/-- **Impossible record**: no admissible case is compatible with it. -/
def Impossible (M : Model C) (o : Obs C) : Prop := Inconsistent (M.fiber o)

/-- **Determined true**: some admissible compatible case exists and the question holds on all of them. -/
def DeterminedTrue (M : Model C) (o : Obs C) (φ : C → Prop) : Prop := Entailed (M.fiber o) φ

/-- **Determined false**: some admissible compatible case exists and the question fails on all of them. -/
def DeterminedFalse (M : Model C) (o : Obs C) (φ : C → Prop) : Prop := Excluded (M.fiber o) φ

/-- **Mixed**: two admissible compatible cases, one where the question holds and one where it fails. -/
def Mixed (M : Model C) (o : Obs C) (φ : C → Prop) : Prop := MixedAnswers (M.fiber o) φ

variable {M : Model C} {o : Obs C} {φ : C → Prop}

/-! ### Introduction rules and their converses -/

theorem Impossible.intro (h : ∀ c, M.Adm c → o c → False) : Impossible M o :=
  fun ⟨c, hc⟩ => h c hc.1 hc.2

theorem impossible_iff : Impossible M o ↔ ∀ c, M.Adm c → o c → False :=
  ⟨fun h c hc ho => h ⟨c, hc, ho⟩, Impossible.intro⟩

theorem DeterminedTrue.intro (c : C) (hc : M.Adm c) (ho : o c) (h : ∀ c, M.Adm c → o c → φ c) :
    DeterminedTrue M o φ :=
  ⟨⟨c, hc, ho⟩, fun c hc => h c hc.1 hc.2⟩

theorem determinedTrue_iff :
    DeterminedTrue M o φ ↔ (∃ c, M.Adm c ∧ o c) ∧ ∀ c, M.Adm c → o c → φ c :=
  ⟨fun h => ⟨h.1, fun c hc ho => h.2 c ⟨hc, ho⟩⟩, fun h => ⟨h.1, fun c hc => h.2 c hc.1 hc.2⟩⟩

theorem DeterminedFalse.intro (c : C) (hc : M.Adm c) (ho : o c) (h : ∀ c, M.Adm c → o c → ¬ φ c) :
    DeterminedFalse M o φ :=
  ⟨⟨c, hc, ho⟩, fun c hc => h c hc.1 hc.2⟩

theorem determinedFalse_iff :
    DeterminedFalse M o φ ↔ (∃ c, M.Adm c ∧ o c) ∧ ∀ c, M.Adm c → o c → ¬ φ c :=
  ⟨fun h => ⟨h.1, fun c hc ho => h.2 c ⟨hc, ho⟩⟩, fun h => ⟨h.1, fun c hc => h.2 c hc.1 hc.2⟩⟩

theorem Mixed.intro (c₁ c₂ : C) (h₁ : M.Adm c₁) (o₁ : o c₁) (p₁ : φ c₁) (h₂ : M.Adm c₂) (o₂ : o c₂)
    (p₂ : ¬ φ c₂) : Mixed M o φ :=
  ⟨⟨c₁, ⟨h₁, o₁⟩, p₁⟩, ⟨c₂, ⟨h₂, o₂⟩, p₂⟩⟩

theorem mixed_iff :
    Mixed M o φ ↔ (∃ c, M.Adm c ∧ o c ∧ φ c) ∧ ∃ c, M.Adm c ∧ o c ∧ ¬ φ c :=
  ⟨fun ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩ => ⟨⟨c₁, h₁.1, h₁.2, p₁⟩, ⟨c₂, h₂.1, h₂.2, p₂⟩⟩,
    fun ⟨⟨c₁, a₁, b₁, p₁⟩, ⟨c₂, a₂, b₂, p₂⟩⟩ => Mixed.intro c₁ c₂ a₁ b₁ p₁ a₂ b₂ p₂⟩

/-- A determined-true finding has a witness: an admissible compatible case where the question holds. -/
theorem DeterminedTrue.witness (h : DeterminedTrue M o φ) : ∃ c, M.Adm c ∧ o c ∧ φ c := by
  obtain ⟨c, hc⟩ := h.1
  exact ⟨c, hc.1, hc.2, h.2 c hc⟩

theorem DeterminedFalse.witness (h : DeterminedFalse M o φ) : ∃ c, M.Adm c ∧ o c ∧ ¬ φ c := by
  obtain ⟨c, hc⟩ := h.1
  exact ⟨c, hc.1, hc.2, h.2 c hc⟩

/-! ### Existence of a surviving case; an empty model -/

/-- **Feasible record**: some admissible case is compatible with it.  This is the positive answer to "is there a
compatible case"; it is the negation of `Impossible` (`feasible_iff_not_impossible`) and it is implied by each of
the three other findings. -/
def Feasible (M : Model C) (o : Obs C) : Prop := ∃ c, M.Adm c ∧ o c

theorem Feasible.intro (c : C) (hc : M.Adm c) (ho : o c) : Feasible M o := ⟨c, hc, ho⟩

theorem Feasible.not_impossible (h : Feasible M o) : ¬ Impossible M o := fun hi => hi h

theorem feasible_iff_not_impossible : Feasible M o ↔ ¬ Impossible M o :=
  ⟨Feasible.not_impossible, fun h => Classical.byContradiction h⟩

theorem DeterminedTrue.feasible (h : DeterminedTrue M o φ) : Feasible M o := h.1

theorem DeterminedFalse.feasible (h : DeterminedFalse M o φ) : Feasible M o := h.1

theorem Mixed.feasible (h : Mixed M o φ) : Feasible M o := by
  obtain ⟨⟨c, hc, -⟩, -⟩ := h
  exact ⟨c, hc⟩

/-- **A model with no admissible case.**  Every record is impossible for it (`Impossible.of_vacant`), so an
impossible finding on a vacant model says nothing about the record.  To say that a record conflicts with a model,
state `Feasible M Obs.none` beside `Impossible M o`. -/
def Model.Vacant (M : Model C) : Prop := ∀ c, ¬ M.Adm c

theorem Impossible.of_vacant (h : M.Vacant) (o : Obs C) : Impossible M o :=
  Impossible.intro fun c hc _ => h c hc

theorem vacant_iff_impossible_none : M.Vacant ↔ Impossible M Obs.none :=
  ⟨fun h => Impossible.of_vacant h _, fun h c hc => h ⟨c, hc, trivial⟩⟩

/-- **Asking a connector before imposing it.**  If the question is determined false on a record, the model
restricted by the question has no case compatible with that record. -/
theorem DeterminedFalse.impossible_restrict (h : DeterminedFalse M o φ) : Impossible (M.restrict φ) o :=
  Impossible.intro fun c hc ho => h.2 c ⟨hc.1, ho⟩ hc.2

/-- If the question is determined true on a record, the restricted model keeps a compatible case. -/
theorem DeterminedTrue.feasible_restrict (h : DeterminedTrue M o φ) : Feasible (M.restrict φ) o := by
  obtain ⟨c, hc, ho, hφ⟩ := h.witness
  exact ⟨c, ⟨hc, hφ⟩, ho⟩

/-- If the question is mixed on a record, the restricted model keeps a compatible case. -/
theorem Mixed.feasible_restrict (h : Mixed M o φ) : Feasible (M.restrict φ) o := by
  obtain ⟨⟨c, hc, hφ⟩, -⟩ := h
  exact ⟨c, ⟨hc.1, hφ⟩, hc.2⟩

/-! ### Exclusivity and exhaustiveness (inherited) -/

/-- No two findings hold together: the inherited `Cascade.QuestionStatus.exclusive` on the fiber. -/
theorem findings_exclusive (M : Model C) (o : Obs C) (φ : C → Prop) :
    ¬ (Impossible M o ∧ DeterminedTrue M o φ) ∧ ¬ (Impossible M o ∧ DeterminedFalse M o φ) ∧
    ¬ (Impossible M o ∧ Mixed M o φ) ∧ ¬ (DeterminedTrue M o φ ∧ DeterminedFalse M o φ) ∧
    ¬ (DeterminedTrue M o φ ∧ Mixed M o φ) ∧ ¬ (DeterminedFalse M o φ ∧ Mixed M o φ) :=
  exclusive (M.fiber o) φ

/-- One of the four findings holds: the inherited `Cascade.QuestionStatus.exhaustive`.  Classical; it gives no
evidence for any one of them. -/
theorem findings_exhaustive (M : Model C) (o : Obs C) (φ : C → Prop) :
    Impossible M o ∨ DeterminedTrue M o φ ∨ DeterminedFalse M o φ ∨ Mixed M o φ :=
  exhaustive (M.fiber o) φ

/-- The tag of a finding. -/
inductive Verdict : Type
  | impossible
  | yes
  | no
  | mixed
  deriving DecidableEq, Repr

/-- **A proof-bearing finding**: the tag together with the inherited status it stands for. -/
inductive Finding (M : Model C) (o : Obs C) (φ : C → Prop) : Verdict → Prop
  | impossible : Impossible M o → Finding M o φ Verdict.impossible
  | yes : DeterminedTrue M o φ → Finding M o φ Verdict.yes
  | no : DeterminedFalse M o φ → Finding M o φ Verdict.no
  | mixed : Mixed M o φ → Finding M o φ Verdict.mixed

theorem finding_impossible_iff : Finding M o φ Verdict.impossible ↔ Impossible M o :=
  ⟨fun h => by cases h; assumption, Finding.impossible⟩

theorem finding_yes_iff : Finding M o φ Verdict.yes ↔ DeterminedTrue M o φ :=
  ⟨fun h => by cases h; assumption, Finding.yes⟩

theorem finding_no_iff : Finding M o φ Verdict.no ↔ DeterminedFalse M o φ :=
  ⟨fun h => by cases h; assumption, Finding.no⟩

theorem finding_mixed_iff : Finding M o φ Verdict.mixed ↔ Mixed M o φ :=
  ⟨fun h => by cases h; assumption, Finding.mixed⟩

/-- **The tag is unique.**  Two findings for one model, record and question carry the same tag. -/
theorem Finding.unique {v v' : Verdict} (h : Finding M o φ v) (h' : Finding M o φ v') : v = v' := by
  have ex := findings_exclusive M o φ
  cases h <;> cases h' <;> first
    | rfl
    | exact absurd ⟨‹Impossible M o›, ‹DeterminedTrue M o φ›⟩ ex.1
    | exact absurd ⟨‹Impossible M o›, ‹DeterminedFalse M o φ›⟩ ex.2.1
    | exact absurd ⟨‹Impossible M o›, ‹Mixed M o φ›⟩ ex.2.2.1
    | exact absurd ⟨‹DeterminedTrue M o φ›, ‹DeterminedFalse M o φ›⟩ ex.2.2.2.1
    | exact absurd ⟨‹DeterminedTrue M o φ›, ‹Mixed M o φ›⟩ ex.2.2.2.2.1
    | exact absurd ⟨‹DeterminedFalse M o φ›, ‹Mixed M o φ›⟩ ex.2.2.2.2.2

/-- Some tag is correct (classical, from `findings_exhaustive`).  This is not evidence for a particular tag. -/
theorem Finding.some_tag (M : Model C) (o : Obs C) (φ : C → Prop) : ∃ v, Finding M o φ v := by
  rcases findings_exhaustive M o φ with h | h | h | h
  · exact ⟨_, Finding.impossible h⟩
  · exact ⟨_, Finding.yes h⟩
  · exact ⟨_, Finding.no h⟩
  · exact ⟨_, Finding.mixed h⟩

/-! ### Changing the record or the model -/

/-- More observations, or a smaller model, keep an impossible record impossible. -/
theorem Impossible.mono {M' : Model C} {o' : Obs C} (hsub : ∀ c, M'.Adm c → o' c → M.Adm c ∧ o c)
    (h : Impossible M o) : Impossible M' o' :=
  fun ⟨c, hc⟩ => h ⟨c, hsub c hc.1 hc.2⟩

/-- **Refinement keeps a determined-true finding**, given a surviving case (inherited `entailed_restrict`).
Without the surviving case the refined record may be impossible. -/
theorem DeterminedTrue.refine {M' : Model C} {o' : Obs C} (hsub : ∀ c, M'.Adm c → o' c → M.Adm c ∧ o c)
    (c : C) (hc : M'.Adm c) (ho : o' c) (h : DeterminedTrue M o φ) : DeterminedTrue M' o' φ :=
  entailed_restrict (fun s hs => hsub s hs.1 hs.2) ⟨c, hc, ho⟩ h

/-- **Refinement keeps a determined-false finding**, given a surviving case (inherited `excluded_restrict`). -/
theorem DeterminedFalse.refine {M' : Model C} {o' : Obs C} (hsub : ∀ c, M'.Adm c → o' c → M.Adm c ∧ o c)
    (c : C) (hc : M'.Adm c) (ho : o' c) (h : DeterminedFalse M o φ) : DeterminedFalse M' o' φ :=
  excluded_restrict (fun s hs => hsub s hs.1 hs.2) ⟨c, hc, ho⟩ h

/-- **Weakening keeps a mixed finding**: fewer observations or a larger model keep both witnesses. -/
theorem Mixed.weaken {M' : Model C} {o' : Obs C} (hsub : ∀ c, M.Adm c → o c → M'.Adm c ∧ o' c)
    (h : Mixed M o φ) : Mixed M' o' φ := by
  obtain ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩ := h
  exact ⟨⟨c₁, hsub c₁ h₁.1 h₁.2, p₁⟩, ⟨c₂, hsub c₂ h₂.1 h₂.2, p₂⟩⟩

/-- Dropping an observation of a conjunction keeps a mixed finding. -/
theorem Mixed.drop_right {o₂ : Obs C} (h : Mixed M (o.and o₂) φ) : Mixed M o φ :=
  h.weaken fun _ hc ho => ⟨hc, ho.1⟩

theorem Mixed.drop_left {o₂ : Obs C} (h : Mixed M (o₂.and o) φ) : Mixed M o φ :=
  h.weaken fun _ hc ho => ⟨hc, ho.2⟩

/-- An impossible record stays impossible when an observation is added. -/
theorem Impossible.and_right (o₂ : Obs C) (h : Impossible M o) : Impossible M (o.and o₂) :=
  h.mono fun _ hc ho => ⟨hc, ho.1⟩

/-- **Two conflicting reports of one probe make the record impossible in every model.** -/
theorem impossible_of_conflicting_reports {S : Type v} {T : Type w} {X : Type x} {R : Type y}
    (M : Model C) (P : Probe C S T X R) {r r' : R} (hne : r ≠ r') :
    Impossible M ((P.reports r).and (P.reports r')) :=
  Impossible.intro fun c _ h => P.reports_conflict hne c h

end Findings

/-! ## Records across cases: conflation and determination (inherited) -/

section Records
variable {C : Type u} {B : Type v}

open Cascade.Determination

/-- **The family of admissible cases**, as a Cascade family. -/
abbrev Model.family (M : Model C) : {c : C // M.Adm c} → C := Subtype.val

variable {M : Model C} {φ : C → Prop}

/-- **A mixed fiber is a conflated pair.**  If the record `ρ` is constant on the cases compatible with `o`, the
two witnesses of `Mixed M o φ` are a `Cascade.Determination.Conflates` pair for `ρ` and `φ` on the family of
admissible cases. -/
theorem Mixed.conflates_of_record {o : Obs C} (ρ : C → B)
    (hρ : ∀ c c', M.Adm c → o c → M.Adm c' → o c' → ρ c = ρ c') (h : Mixed M o φ) :
    Conflates M.family ρ φ := by
  obtain ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩ := h
  exact ⟨⟨c₁, h₁.1⟩, ⟨c₂, h₂.1⟩, fun e => p₂ (e ▸ p₁), hρ c₁ c₂ h₁.1 h₁.2 h₂.1 h₂.2⟩

/-- The record-value form: a mixed finding on the fiber `ρ = b` is a conflated pair. -/
theorem Mixed.conflates {ρ : C → B} {b : B} (h : Mixed M (Obs.reading ρ b) φ) : Conflates M.family ρ φ :=
  h.conflates_of_record ρ fun _ _ _ ho _ ho' => ho.trans ho'.symm

/-- A mixed fiber refutes determination of the question by the record on the admissible cases (inherited
`not_determines_of_conflates`). -/
theorem Mixed.not_determines {ρ : C → B} {b : B} (h : Mixed M (Obs.reading ρ b) φ) :
    ¬ Determines M.family ρ φ :=
  not_determines_of_conflates h.conflates

/-- A conflated pair is a mixed fiber at the common record value (classical: one of the two answers holds). -/
theorem mixed_of_conflates {ρ : C → B} (h : Conflates M.family ρ φ) : ∃ b, Mixed M (Obs.reading ρ b) φ := by
  obtain ⟨i, j, hne, hρ⟩ := h
  by_cases hi : φ i.1
  · have hj : ¬ φ j.1 := fun hj => hne (propext ⟨fun _ => hj, fun _ => hi⟩)
    exact ⟨ρ j.1, Mixed.intro i.1 j.1 i.2 hρ hi j.2 rfl hj⟩
  · have hj : φ j.1 := Classical.byContradiction fun hj =>
      hne (propext ⟨fun h => absurd h hi, fun h => absurd h hj⟩)
    exact ⟨ρ i.1, Mixed.intro j.1 i.1 j.2 hρ.symm hj i.2 rfl hi⟩

theorem conflates_iff_exists_mixed {ρ : C → B} :
    Conflates M.family ρ φ ↔ ∃ b, Mixed M (Obs.reading ρ b) φ :=
  ⟨mixed_of_conflates, fun ⟨_, h⟩ => h.conflates⟩

/-- **Family-level determination is the absence of a mixed fiber**: the inherited
`Cascade.QuestionStatus.determines_iff_no_mixed_fiber`, read on the admissible cases.  A record value with no
admissible case is `Impossible`, not mixed, and does not obstruct determination. -/
theorem determines_iff_no_mixed (M : Model C) (φ : C → Prop) (ρ : C → B) :
    Determines M.family ρ φ ↔ ∀ b, ¬ Mixed M (Obs.reading ρ b) φ :=
  determines_iff_no_mixed_fiber M.Adm φ ρ

/-- The same with the three other findings written out (inherited `determines_iff_fiber_statuses`). -/
theorem determines_iff_findings (M : Model C) (φ : C → Prop) (ρ : C → B) :
    Determines M.family ρ φ ↔
      ∀ b, Impossible M (Obs.reading ρ b) ∨ DeterminedTrue M (Obs.reading ρ b) φ ∨
        DeterminedFalse M (Obs.reading ρ b) φ :=
  determines_iff_fiber_statuses M.Adm φ ρ

/-- On a model with no admissible case every record is impossible and every question is determined by every
record: a positive determination verdict on an empty family says nothing about the question. -/
theorem empty_model (M : Model C) (hM : ∀ c, ¬ M.Adm c) (φ : C → Prop) (ρ : C → B) :
    (∀ o : Obs C, Impossible M o) ∧ Determines M.family ρ φ :=
  ⟨fun _ => Impossible.intro fun c hc _ => hM c hc, fun i => absurd i.2 (hM i.1)⟩

/-- A mixed finding in a restricted model is a mixed finding with the restriction entered as an observation. -/
theorem mixed_restrict (M : Model C) (P : C → Prop) (o : Obs C) (φ : C → Prop) :
    Mixed (M.restrict P) o φ ↔ Mixed M (Obs.and P o) φ := by
  unfold Mixed
  rw [Model.fiber_restrict]

/-- **A reading that would settle the question.**  On top of the record `o`, no reported value of the readout
`ρ` leaves the question mixed.  This is how a missing observation is named: when `Mixed M o φ` holds and
`Settles M o ρ φ` holds, a reading of `ρ` is what the record lacks.  It is a statement about the declared family,
not a status of the question. -/
def Settles (M : Model C) (o : Obs C) (ρ : C → B) (φ : C → Prop) : Prop :=
  ∀ b, ¬ Mixed M (o.and (Obs.reading ρ b)) φ

/-- A reading settles the question on a record exactly when it determines the question on the cases surviving
that record (inherited `Cascade.Determination.Determines`). -/
theorem settles_iff_determines (M : Model C) (o : Obs C) (ρ : C → B) (φ : C → Prop) :
    Settles M o ρ φ ↔ Determines (M.restrict o).family ρ φ := by
  rw [determines_iff_no_mixed]
  exact forall_congr' fun b => not_congr (mixed_restrict M o (Obs.reading ρ b) φ).symm

/-- With a settling reading in hand, each reported value gives one of the three other findings. -/
theorem Settles.finding {M : Model C} {o : Obs C} {ρ : C → B} {φ : C → Prop} (h : Settles M o ρ φ) (b : B) :
    Impossible M (o.and (Obs.reading ρ b)) ∨ DeterminedTrue M (o.and (Obs.reading ρ b)) φ ∨
      DeterminedFalse M (o.and (Obs.reading ρ b)) φ := by
  rcases findings_exhaustive M (o.and (Obs.reading ρ b)) φ with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  · exact absurd h1 (h b)

end Records

/-! ## Moving a finding along a correspondence of cases

"Forward" and "Backward" below name the premise used (`f` sends survivors to survivors; every survivor downstairs is
covered).  The names `push` and `pull` name the direction the finding moves (to the codomain of `f`; to its domain). -/

section Correspondence
variable {C : Type u} {C' : Type v} {M : Model C} {o : Obs C} {M' : Model C'} {o' : Obs C'} {φ' : C' → Prop}

/-- **Forward.**  If `f` sends surviving cases to surviving cases, a mixed finding for the pulled-back question
is a mixed finding downstairs. -/
theorem Mixed.push (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (h : Mixed M o (fun c => φ' (f c))) : Mixed M' o' φ' := by
  obtain ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩ := h
  exact ⟨⟨f c₁, hf c₁ h₁.1 h₁.2, p₁⟩, ⟨f c₂, hf c₂ h₂.1 h₂.2, p₂⟩⟩

/-- **Forward.**  A determined-true finding downstairs pulls back along such an `f`, given a surviving case
upstairs. -/
theorem DeterminedTrue.pull (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (c : C) (hc : M.Adm c) (ho : o c) (h : DeterminedTrue M' o' φ') :
    DeterminedTrue M o (fun c => φ' (f c)) :=
  DeterminedTrue.intro c hc ho fun c hc ho => h.2 (f c) (hf c hc ho)

theorem DeterminedFalse.pull (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (c : C) (hc : M.Adm c) (ho : o c) (h : DeterminedFalse M' o' φ') :
    DeterminedFalse M o (fun c => φ' (f c)) :=
  DeterminedFalse.intro c hc ho fun c hc ho => h.2 (f c) (hf c hc ho)

/-- **Forward.**  An impossible record downstairs is impossible upstairs along such an `f`. -/
theorem Impossible.pull (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (h : Impossible M' o') : Impossible M o :=
  fun ⟨c, hc⟩ => h ⟨f c, hf c hc.1 hc.2⟩

/-- **Forward.**  A feasible record upstairs is feasible downstairs along such an `f`. -/
theorem Feasible.push (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (h : Feasible M o) : Feasible M' o' := by
  obtain ⟨c, hc, ho⟩ := h
  exact ⟨f c, hf c hc ho⟩

/-- **Backward.**  If every surviving case downstairs is the image of a surviving case upstairs, a mixed finding
downstairs lifts. -/
theorem Mixed.lift (f : C → C') (hsurj : ∀ c', M'.Adm c' → o' c' → ∃ c, M.Adm c ∧ o c ∧ f c = c')
    (h : Mixed M' o' φ') : Mixed M o (fun c => φ' (f c)) := by
  obtain ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩ := h
  obtain ⟨d₁, a₁, b₁, e₁⟩ := hsurj c₁ h₁.1 h₁.2
  obtain ⟨d₂, a₂, b₂, e₂⟩ := hsurj c₂ h₂.1 h₂.2
  exact Mixed.intro d₁ d₂ a₁ b₁ (by show φ' (f d₁); rw [e₁]; exact p₁) a₂ b₂
    (by show ¬ φ' (f d₂); rw [e₂]; exact p₂)

/-- **Backward.**  Under the same covering premise an impossible record upstairs is impossible downstairs. -/
theorem Impossible.push (f : C → C') (hsurj : ∀ c', M'.Adm c' → o' c' → ∃ c, M.Adm c ∧ o c ∧ f c = c')
    (h : Impossible M o) : Impossible M' o' :=
  fun ⟨c', hc'⟩ => by
    obtain ⟨c, hc, ho, -⟩ := hsurj c' hc'.1 hc'.2
    exact h ⟨c, hc, ho⟩

/-- **Backward.**  Under the covering premise, a determined-true finding for the pulled-back question holds
downstairs.  The forward premise `hf` is used once, to carry the surviving case downstairs. -/
theorem DeterminedTrue.push (f : C → C') (hf : ∀ c, M.Adm c → o c → M'.Adm (f c) ∧ o' (f c))
    (hsurj : ∀ c', M'.Adm c' → o' c' → ∃ c, M.Adm c ∧ o c ∧ f c = c')
    (h : DeterminedTrue M o (fun c => φ' (f c))) : DeterminedTrue M' o' φ' := by
  obtain ⟨c, hc⟩ := h.1
  refine ⟨⟨f c, hf c hc.1 hc.2⟩, fun c' hc' => ?_⟩
  obtain ⟨d, hd, ho, e⟩ := hsurj c' hc'.1 hc'.2
  have hd' : φ' (f d) := h.2 d ⟨hd, ho⟩
  rw [e] at hd'
  exact hd'

/-- One direction of `finding_reindex`. -/
theorem finding_reindex_mp {T : Type w} (t t' : T) {V : Type u} (M : Model V) (o : Obs V) (φ : V → Prop)
    {v : Verdict}
    (h : Finding (M.atInstant t) (fun c => o c.present) (fun c => φ c.present) v) :
    Finding (M.atInstant t') (fun c => o c.present) (fun c => φ c.present) v := by
  cases h with
  | impossible h =>
    exact Finding.impossible (Impossible.pull (M := M.atInstant t') (o := fun c => o c.present)
      (M' := M.atInstant t) (o' := fun c => o c.present) (At.reindex t) (fun _ hc ho => ⟨hc, ho⟩) h)
  | yes h =>
    exact Finding.yes (DeterminedTrue.intro ⟨h.1.choose.present⟩ h.1.choose_spec.1 h.1.choose_spec.2
      fun c hc ho => h.2 ⟨c.present⟩ ⟨hc, ho⟩)
  | no h =>
    exact Finding.no (DeterminedFalse.intro ⟨h.1.choose.present⟩ h.1.choose_spec.1 h.1.choose_spec.2
      fun c hc ho => h.2 ⟨c.present⟩ ⟨hc, ho⟩)
  | mixed h =>
    exact Finding.mixed (Mixed.push (M := M.atInstant t) (o := fun c => o c.present)
      (M' := M.atInstant t') (o' := fun c => o c.present) (φ' := fun c => φ c.present)
      (At.reindex t') (fun _ hc ho => ⟨hc, ho⟩) h)

/-- **The instant of `At` is not read by any finding.**  For records and questions that read the present, a
finding on the presents placed at `t` is the same finding on the presents placed at `t'`, with the same tag. -/
theorem finding_reindex {T : Type w} (t t' : T) {V : Type u} (M : Model V) (o : Obs V) (φ : V → Prop)
    (v : Verdict) :
    Finding (M.atInstant t) (fun c => o c.present) (fun c => φ c.present) v ↔
      Finding (M.atInstant t') (fun c => o c.present) (fun c => φ c.present) v :=
  ⟨finding_reindex_mp t t' M o φ, finding_reindex_mp t' t M o φ⟩

end Correspondence

/-! ## Unresolved applications -/

/-- **A pending rule application.**  The goal `G` would follow by the checked step `settle` from the premise
`Missing`, which has not been supplied.  This reports the evidence in hand; it is not a status of `G`.  That
`Missing` is the premise actually lacking is a convention of the one who writes it: the type does not enforce it
(`Pending.uninformative`).  For the rule-shaped constructors below, whose rule has one remaining premise, `Missing`
is equivalent to the goal given what is in hand; they say which rule was tried and what it still needs.  A pending
application carries real information when its premise is a separate statement about the model, as in the cases'
own (`Basin.dump_pending`, `Event.one_per_instant_pending`, `Guard.liftPending`). -/
structure Pending (G : Prop) where
  /-- The exact premise that has not been proved. -/
  Missing : Prop
  /-- The checked step from the premise to the goal. -/
  settle : Missing → G

namespace Pending

/-- Supplying the missing premise closes the application. -/
theorem close {G : Prop} (p : Pending G) (h : p.Missing) : G := p.settle h

/-- **Holding a pending application says nothing about the goal**: every proposition has one, with the goal
itself as the missing premise. -/
theorem uninformative (G : Prop) : ∃ p : Pending G, p.Missing = G := ⟨⟨G, id⟩, rfl⟩

end Pending

section PendingRules
variable {C : Type u} {M : Model C} {o : Obs C} {φ : C → Prop}

/-- A surviving case is in hand; the universal proof on the fiber is missing. -/
def DeterminedTrue.pending (c : C) (hc : M.Adm c) (ho : o c) : Pending (DeterminedTrue M o φ) :=
  ⟨∀ c, M.Adm c → o c → φ c, DeterminedTrue.intro c hc ho⟩

def DeterminedFalse.pending (c : C) (hc : M.Adm c) (ho : o c) : Pending (DeterminedFalse M o φ) :=
  ⟨∀ c, M.Adm c → o c → ¬ φ c, DeterminedFalse.intro c hc ho⟩

/-- A surviving yes-case is in hand; a surviving no-case is missing. -/
def Mixed.pendingNo (c : C) (hc : M.Adm c) (ho : o c) (hφ : φ c) : Pending (Mixed M o φ) :=
  ⟨∃ c', M.Adm c' ∧ o c' ∧ ¬ φ c', fun ⟨c', h₁, h₂, h₃⟩ => Mixed.intro c c' hc ho hφ h₁ h₂ h₃⟩

/-- A surviving no-case is in hand; a surviving yes-case is missing. -/
def Mixed.pendingYes (c : C) (hc : M.Adm c) (ho : o c) (hφ : ¬ φ c) : Pending (Mixed M o φ) :=
  ⟨∃ c', M.Adm c' ∧ o c' ∧ φ c', fun ⟨c', h₁, h₂, h₃⟩ => Mixed.intro c' c h₁ h₂ h₃ hc ho hφ⟩

/-- The universal proof is in hand; a surviving case is missing. -/
def DeterminedTrue.pendingCase (h : ∀ c, M.Adm c → o c → φ c) : Pending (DeterminedTrue M o φ) :=
  ⟨∃ c, M.Adm c ∧ o c, fun ⟨c, hc, ho⟩ => DeterminedTrue.intro c hc ho h⟩

def DeterminedFalse.pendingCase (h : ∀ c, M.Adm c → o c → ¬ φ c) : Pending (DeterminedFalse M o φ) :=
  ⟨∃ c, M.Adm c ∧ o c, fun ⟨c, hc, ho⟩ => DeterminedFalse.intro c hc ho h⟩

/-- Nothing is in hand; the refutation of every surviving case is missing. -/
def Impossible.pending : Pending (Impossible M o) :=
  ⟨∀ c, M.Adm c → o c → False, Impossible.intro⟩

/-- **What a refuted premise does and does not give.**  If the universal premise of the determined-true rule is
refuted by a surviving no-case, the finding is not determined true; with a surviving yes-case in hand it is
mixed.  Refuting the premise alone does not give mixed. -/
theorem not_determinedTrue_of_counter (c : C) (hc : M.Adm c) (ho : o c) (hφ : ¬ φ c) :
    ¬ DeterminedTrue M o φ :=
  fun h => hφ (h.2 c ⟨hc, ho⟩)

theorem not_determinedFalse_of_counter (c : C) (hc : M.Adm c) (ho : o c) (hφ : φ c) :
    ¬ DeterminedFalse M o φ :=
  fun h => h.2 c ⟨hc, ho⟩ hφ

end PendingRules

end ASIMath.Inquiry
