import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».Cascade

/-!
# Book I · Records, qualifications, inquiries and verdicts (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated.

## Question (I01, I08 fixed-meaning part, I09)

What does an observation record contribute to an inquiry, and what does the inherited four-status
verdict say about the result?

## Account

* **Accounts.** `σ` is a type of candidate accounts (compatible physical situations at a stated
  grain). Nothing about `σ` is assumed.
* **Record qualification.** An observation occurrence with its preserved content, read under its
  stated observation conditions and interpretive premise, supplies a *qualification*: a predicate
  `q : σ → Prop` that an account must satisfy to be compatible with the record. The qualification is
  a premise of the model (its warrant is the interpretive premise), not derived from the content.
* **The observed-value fiber is a special case.** When the interpretation is "the account's readout
  `obs` takes the recorded value `c`", the qualification is the fiber `fun s => obs s = c`
  (`fiber_qualification`), and qualifying is the inherited `restrictByObservation_sub`.
* **Inquiry.** An inquiry is either unopened, or opened on a beginning family `F`. Qualifying an
  opened inquiry intersects its family (`qualify`). Qualifying never adds an account
  (`qualify_le`), qualifications at fixed meaning commute (`qualify_comm`), and a qualification that
  every account of the family already satisfies changes nothing (`qualify_of_not_discriminates`).
* **Verdicts.** On an opened inquiry the verdict on a yes/no query is exactly one of the inherited
  `Cascade.QuestionStatus.Inconsistent`, `Entailed`, `Excluded`, `MixedAnswers`. An unopened inquiry
  has none of these (`InquiryVerdict`), and is distinct from an inconsistent opened one.
* **Negation** exchanges `Entailed` and `Excluded` and fixes the other two (`negate_*`).
* **The four labels are not compositional.** Two pairs of queries can carry the same pair of labels
  while their conjunctions carry different labels (`labels_not_compositional_and`), and similarly
  for disjunction. Combining verdicts on separate queries is therefore unsound without the joint
  family.
* **Controls.** Several warranted readings combine by disjunction (`readings_join`), which can turn
  two settled verdicts into mixed answers (`two_readings_mix`). A visibility-limited negative ("not
  seen, where it would have been visible") excludes the query only under the premise that the
  feature would be visible throughout the family (`visibility_negative_excludes`), and fails without
  it (`visibility_negative_not_excluded`).
* **Condition-indexed records (repair r1).** A record qualifies the state under its observation
  condition. Carrying it to another condition (event time, another operating condition) needs a
  persistence premise (`transfer_of_persistence`) and fails without it
  (`no_transfer_without_persistence`).
* **Interval persistence and onset (repair r2, 1March04 development; case refs F1/F3).**
  `atCondition` now takes the condition type `κ` and the state type `State` in separate universes.
  A persistence premise over a set `I` of conditions carries a record to every condition of `I`
  (`transfer_of_persistence_on`). Persistence on `I` says nothing about a condition outside `I`,
  such as the onset or initial state: `persistence_on_not_onset` gives MixedAnswers there.
* **Typed range readings (repair r2, 1March04 development; case refs F1/F3).** A toleranced or
  bounded reading qualifies by a range `within obs lo hi` instead of the exact fiber. With a
  monotone derived readout `g` and a threshold `θ`, the range settles the threshold query when it
  lies wholly above (`threshold_entailed_of_range_above`) or wholly at-or-below
  (`threshold_excluded_of_range_below`) the threshold, and gives MixedAnswers when accounts of the
  qualified family realize values on both sides (`threshold_mixed_of_straddle`). Reading a
  toleranced record as its nominal value can turn MixedAnswers into Entailed (`nominal_vs_range`).
  Given a monotone law assumed throughout the family, a record excluding "outcome above `θ`"
  excludes every input lower bound `x` with `θ < g x` (`monotone_law_excludes_input`). This uses
  the law; it does not test or exclude the law, and it does not establish the sign of a dependence.
  Excluding a monotone-law account by an order reversal across two conditions is a different shape,
  carried by `law_excludes_antecedent` plus one local `Monotone` step. (Revision r3, pre-freeze;
  case R4: the r2 wording "sign of a dependence" overstated the lemma.)
  *Provenance.* A qualification carries no provenance tag by design: `within obs lo hi` is the same
  object whether the bounds were measured, come from an instrument tolerance, or were stipulated.
  Whole-case modules must record, beside each qualification, whether its bounds are observed,
  toleranced or stipulated, and with what warrant. Provenance is not formalized in Book I.
* **One-directional laws.** A record of a law's consequent leaves the antecedent open
  (`consequent_not_antecedent`); the contrapositive use is sound (`law_excludes_antecedent`).
* **Circularity control.** Qualifying by the query itself entails the query whenever the result is
  inhabited (`entailed_of_qualify_by_query`). The theorem is valid; it is listed so that an audit can
  name the warrant of a qualification and reject one whose only warrant is the conclusion.

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Records

open Cascade.QuestionStatus

universe u v w₁ w₂

variable {σ : Type u}

/-! ## §1 Qualifications and inquiries -/

/-- A record qualification on accounts. -/
abbrev Qualification (σ : Type u) := σ → Prop

/-- Qualifying a family by a record. -/
def qualify (F : σ → Prop) (q : Qualification σ) : σ → Prop := F ⊓ q

/-- The observed-value fiber of a readout, as a qualification. -/
def fiber {β : Type v} (obs : σ → β) (c : β) : Qualification σ := fun s => obs s = c

/-- **The fiber specialization.** Qualifying by an observed value is the inherited restriction by
an observation. -/
theorem fiber_qualification {β : Type v} (obs : σ → β) (c : β) (F : σ → Prop) :
    qualify F (fiber obs c) = (F ⊓ fun s => obs s = c) := rfl

/-- Qualifying never adds an account (inherited `restrictByObservation_sub` in general form). -/
theorem qualify_le (F : σ → Prop) (q : Qualification σ) : qualify F q ≤ F := fun _ h => h.1

/-- Qualifications at fixed meaning commute. -/
theorem qualify_comm (F : σ → Prop) (q q' : Qualification σ) :
    qualify (qualify F q) q' = qualify (qualify F q') q := by
  funext s; simp only [qualify, Pi.inf_apply]; exact propext ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩,
    fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- A qualification discriminates on a family when some account of the family fails it. -/
def Discriminates (F : σ → Prop) (q : Qualification σ) : Prop := ∃ s, F s ∧ ¬ q s

/-- A non-discriminating qualification changes nothing. -/
theorem qualify_of_not_discriminates {F : σ → Prop} {q : Qualification σ}
    (h : ¬ Discriminates F q) : qualify F q = F := by
  funext s
  apply propext
  constructor
  · exact fun h' => h'.1
  · intro hs
    exact ⟨hs, by_contra fun hn => h ⟨s, hs, hn⟩⟩

/-- **Holding the record fixed, a qualification discriminates exactly when it removes an
account.** -/
theorem discriminates_iff_ne {F : σ → Prop} {q : Qualification σ} :
    Discriminates F q ↔ qualify F q ≠ F := by
  constructor
  · rintro ⟨s, hs, hn⟩ he
    have : qualify F q s := by rw [he]; exact hs
    exact hn this.2
  · intro hne
    by_contra h
    exact hne (qualify_of_not_discriminates h)

/-- An inquiry is unopened, or opened on a family. -/
inductive Inquiry (σ : Type u)
  | unopened : Inquiry σ
  | opened : (σ → Prop) → Inquiry σ

/-- Qualifying an inquiry; an unopened inquiry stays unopened (a record does not open an inquiry by
itself: it needs an admissible beginning family). -/
def Inquiry.qualify : Inquiry σ → Qualification σ → Inquiry σ
  | .unopened, _ => .unopened
  | .opened F, q => .opened (Records.qualify F q)

/-- Opening an inquiry on a beginning family and applying a record. -/
def Inquiry.openWith (F : σ → Prop) (q : Qualification σ) : Inquiry σ := .opened (Records.qualify F q)

/-- The verdict on a query, including the unopened case. -/
inductive InquiryVerdict
  | unopened | inconsistent | entailed | excluded | mixed
  deriving DecidableEq

/-- The verdict predicate: which verdict an inquiry has on a query. -/
def HasVerdict : Inquiry σ → (σ → Prop) → InquiryVerdict → Prop
  | .unopened, _, v => v = .unopened
  | .opened F, _, .inconsistent => Inconsistent F
  | .opened F, φ, .entailed => Entailed F φ
  | .opened F, φ, .excluded => Excluded F φ
  | .opened F, φ, .mixed => MixedAnswers F φ
  | .opened _, _, .unopened => False

/-- Every inquiry has exactly one verdict on each query (exhaustive part). -/
theorem hasVerdict_exists (I : Inquiry σ) (φ : σ → Prop) : ∃ v, HasVerdict I φ v := by
  cases I with
  | unopened => exact ⟨.unopened, rfl⟩
  | opened F =>
    rcases exhaustive F φ with h | h | h | h
    · exact ⟨.inconsistent, h⟩
    · exact ⟨.entailed, h⟩
    · exact ⟨.excluded, h⟩
    · exact ⟨.mixed, h⟩

/-- Every inquiry has exactly one verdict on each query (exclusive part). -/
theorem hasVerdict_unique (I : Inquiry σ) (φ : σ → Prop) {v w : InquiryVerdict}
    (hv : HasVerdict I φ v) (hw : HasVerdict I φ w) : v = w := by
  cases I with
  | unopened => exact hv.trans hw.symm
  | opened F =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exclusive F φ
    cases v <;> cases w <;> simp only [HasVerdict] at hv hw <;> first | rfl | (exfalso; tauto)

/-- An unopened inquiry is not an inconsistent one: the empty opened family is inconsistent, and
the unopened inquiry has no family. -/
theorem unopened_ne_inconsistent (φ : σ → Prop) :
    HasVerdict (Inquiry.unopened : Inquiry σ) φ .unopened ∧
      HasVerdict (Inquiry.opened (fun _ : σ => False)) φ .inconsistent :=
  ⟨rfl, fun ⟨_, h⟩ => h⟩

/-! ## §2 Negation -/

theorem negate_entailed {F φ : σ → Prop} : Entailed F (fun s => ¬ φ s) ↔ Excluded F φ := Iff.rfl

theorem negate_excluded {F φ : σ → Prop} : Excluded F (fun s => ¬ φ s) ↔ Entailed F φ :=
  ⟨fun ⟨h, k⟩ => ⟨h, fun s hs => by_contra (k s hs)⟩, fun ⟨h, k⟩ => ⟨h, fun s hs hn => hn (k s hs)⟩⟩

theorem negate_mixed {F φ : σ → Prop} : MixedAnswers F (fun s => ¬ φ s) ↔ MixedAnswers F φ :=
  ⟨fun ⟨⟨s, hs, h⟩, ⟨t, ht, k⟩⟩ => ⟨⟨t, ht, by_contra k⟩, ⟨s, hs, h⟩⟩,
   fun ⟨⟨s, hs, h⟩, ⟨t, ht, k⟩⟩ => ⟨⟨t, ht, k⟩, ⟨s, hs, fun hn => hn h⟩⟩⟩

/-! ## §3 Labels on separate queries are not compositional -/

/-- **Four labels lose joint information (conjunction).** On the four accounts `Bool × Bool`, the
pairs of queries `(fst, snd)` and `(fst, ¬fst)` both carry the labels (mixed, mixed), but the
conjunction has mixed answers in the first case and is excluded in the second. -/
theorem labels_not_compositional_and :
    let F : Bool × Bool → Prop := fun _ => True
    let φ : Bool × Bool → Prop := fun s => s.1 = true
    let ψ : Bool × Bool → Prop := fun s => s.2 = true
    let ψ' : Bool × Bool → Prop := fun s => s.1 = false
    MixedAnswers F φ ∧ MixedAnswers F ψ ∧ MixedAnswers F ψ' ∧
      MixedAnswers F (fun s => φ s ∧ ψ s) ∧ Excluded F (fun s => φ s ∧ ψ' s) := by
  intro F φ ψ ψ'
  refine ⟨⟨⟨(true, true), trivial, rfl⟩, ⟨(false, true), trivial, by decide⟩⟩,
    ⟨⟨(true, true), trivial, rfl⟩, ⟨(true, false), trivial, by decide⟩⟩,
    ⟨⟨(false, true), trivial, rfl⟩, ⟨(true, true), trivial, by decide⟩⟩,
    ⟨⟨(true, true), trivial, rfl, rfl⟩, ⟨(false, true), trivial, fun h => by cases h.1⟩⟩,
    ⟨⟨(true, true), trivial⟩, fun s _ h => ?_⟩⟩
  have h1 := h.1; have h2 := h.2
  simp only [φ, ψ'] at h1 h2; rw [h1] at h2; cases h2

/-- **Four labels lose joint information (disjunction).** Same pairs: the disjunction of
`(fst, snd)` has mixed answers, of `(fst, ¬fst)` is entailed. -/
theorem labels_not_compositional_or :
    let F : Bool × Bool → Prop := fun _ => True
    let φ : Bool × Bool → Prop := fun s => s.1 = true
    let ψ : Bool × Bool → Prop := fun s => s.2 = true
    let ψ' : Bool × Bool → Prop := fun s => s.1 = false
    MixedAnswers F (fun s => φ s ∨ ψ s) ∧ Entailed F (fun s => φ s ∨ ψ' s) := by
  intro F φ ψ ψ'
  refine ⟨⟨⟨(true, true), trivial, Or.inl rfl⟩, ⟨(false, false), trivial, ?_⟩⟩,
    ⟨⟨(true, true), trivial⟩, fun s _ => ?_⟩⟩
  · rintro (h | h) <;> cases h
  · cases s.1 <;> simp [φ, ψ']

/-! ## §4 Restriction, readings, visibility, circularity -/

/-- Several warranted readings of one record: the record warrants that one of them holds. -/
def readings (q₁ q₂ : Qualification σ) : Qualification σ := q₁ ⊔ q₂

/-- Qualifying by the join of readings keeps the accounts of either reading. -/
theorem readings_join (F : σ → Prop) (q₁ q₂ : Qualification σ) :
    qualify F (readings q₁ q₂) = qualify F q₁ ⊔ qualify F q₂ := by
  funext s; simp only [qualify, readings, Pi.inf_apply, Pi.sup_apply]
  exact propext ⟨fun ⟨h, k⟩ => k.elim (fun k => Or.inl ⟨h, k⟩) (fun k => Or.inr ⟨h, k⟩),
    fun k => k.elim (fun ⟨h, k⟩ => ⟨h, Or.inl k⟩) (fun ⟨h, k⟩ => ⟨h, Or.inr k⟩)⟩

/-- **Two warranted readings with opposite settled verdicts give mixed answers.** -/
theorem two_readings_mix {F φ : σ → Prop} {q₁ q₂ : Qualification σ}
    (h₁ : Entailed (qualify F q₁) φ) (h₂ : Excluded (qualify F q₂) φ) :
    MixedAnswers (qualify F (readings q₁ q₂)) φ := by
  obtain ⟨⟨s, hs⟩, k₁⟩ := h₁
  obtain ⟨⟨t, ht⟩, k₂⟩ := h₂
  exact ⟨⟨s, ⟨hs.1, Or.inl hs.2⟩, k₁ s hs⟩, ⟨t, ⟨ht.1, Or.inr ht.2⟩, k₂ t ht⟩⟩

/-- A visibility-limited negative record: the feature was not seen, where seeing requires the
feature to be visible in the account. -/
def notSeen (visible φ : σ → Prop) : Qualification σ := fun s => ¬ (visible s ∧ φ s)

/-- **With visibility throughout the family, a negative record excludes the feature.** -/
theorem visibility_negative_excludes {F visible φ : σ → Prop}
    (hvis : ∀ s, F s → visible s) (hne : ∃ s, qualify F (notSeen visible φ) s) :
    Excluded (qualify F (notSeen visible φ)) φ :=
  ⟨hne, fun s hs h => hs.2 ⟨hvis s hs.1, h⟩⟩

/-- **Without the visibility premise the negative does not exclude.** Two accounts: in one the
feature is present but hidden, in the other absent. The negative record leaves both. -/
theorem visibility_negative_not_excluded :
    let F : Bool → Prop := fun _ => True
    let visible : Bool → Prop := fun s => s = false
    let φ : Bool → Prop := fun s => s = true
    MixedAnswers (qualify F (notSeen visible φ)) φ := by
  intro F visible φ
  exact ⟨⟨true, ⟨trivial, fun h => by cases h.1⟩, rfl⟩,
    ⟨false, ⟨trivial, fun h => by cases h.2⟩, by decide⟩⟩

/-- **Circularity control.** Qualifying by the query entails it whenever the result is inhabited. -/
theorem entailed_of_qualify_by_query {F φ : σ → Prop} (hne : ∃ s, qualify F φ s) :
    Entailed (qualify F φ) φ :=
  ⟨hne, fun _ hs => hs.2⟩

/-- Restriction preserves settled verdicts on an inhabited result (inherited), and can produce any
verdict from mixed answers (inherited `mixedAnswers_restricts_to_any`). -/
theorem qualify_preserves_entailed {F φ : σ → Prop} {q : Qualification σ}
    (h : Entailed F φ) (hne : ∃ s, qualify F q s) : Entailed (qualify F q) φ :=
  entailed_restrict (qualify_le F q) hne h

theorem qualify_preserves_excluded {F φ : σ → Prop} {q : Qualification σ}
    (h : Excluded F φ) (hne : ∃ s, qualify F q s) : Excluded (qualify F q) φ :=
  excluded_restrict (qualify_le F q) hne h

/-- Mixed answers survive qualification exactly when both answers survive. -/
theorem qualify_mixed_iff {F φ : σ → Prop} {q : Qualification σ} :
    MixedAnswers (qualify F q) φ ↔
      (∃ s, F s ∧ q s ∧ φ s) ∧ (∃ s, F s ∧ q s ∧ ¬ φ s) :=
  ⟨fun ⟨⟨s, hs, h⟩, ⟨t, ht, k⟩⟩ => ⟨⟨s, hs.1, hs.2, h⟩, ⟨t, ht.1, ht.2, k⟩⟩,
   fun ⟨⟨s, a, b, c⟩, ⟨t, d, e, f⟩⟩ => ⟨⟨s, ⟨a, b⟩, c⟩, ⟨t, ⟨d, e⟩, f⟩⟩⟩

/-! ## §5 Revision versus restriction (I08, fixed-meaning part) -/

/-- A change of family is a restriction when it removes accounts only. -/
def IsRestriction (F G : σ → Prop) : Prop := G ≤ F

/-- A change that reopens an excluded possibility is not a restriction. -/
theorem reopen_not_restriction {F G φ : σ → Prop} (hF : Excluded F φ)
    (hG : ∃ s, G s ∧ φ s) : ¬ IsRestriction F G := by
  intro hr
  obtain ⟨s, hs, h⟩ := hG
  exact hF.2 s (hr s hs) h

/-- **Membership can change while counts and agreement on a query stay fixed.** Two singleton
families with the same verdict on a query differ in membership. -/
theorem membership_changes_with_fixed_verdict :
    let F : Bool → Prop := fun s => s = true
    let G : Bool → Prop := fun s => s = false
    let φ : Bool → Prop := fun _ => True
    Entailed F φ ∧ Entailed G φ ∧ F ≠ G := by
  intro F G φ
  refine ⟨⟨⟨true, rfl⟩, fun _ _ => trivial⟩, ⟨⟨false, rfl⟩, fun _ _ => trivial⟩, fun h => ?_⟩
  have : F true := rfl
  rw [h] at this; cases this

/-! ## §6 Condition-indexed records (repair r1, 1March04 development)

Development cases (1M04-D1 washer valve tested unplugged hours after the event; 1M04-D5 CO readings
taken after the alarms) exposed that a record qualifies the state *under its observation condition*.
The earlier sections take the qualification on the whole account; this section makes the condition
explicit. An account assigns a state to each condition (test time, event time, operating
condition). -/

/-- A record taken under condition `c` qualifies the state at `c`. -/
def atCondition {κ : Type w₁} {State : Type w₂} (state : σ → κ → State) (c : κ)
    (q : State → Prop) : Qualification σ := fun s => q (state s c)

/-- **Transfer to another condition needs a persistence premise.** If throughout the family the
recorded feature is the same at the test condition and the queried condition, the record's
qualification carries. -/
theorem transfer_of_persistence {κ : Type w₁} {State : Type w₂} {F : σ → Prop} {state : σ → κ → State}
    {c c' : κ} {q : State → Prop} (hpers : ∀ s, F s → (q (state s c) ↔ q (state s c')))
    (hne : ∃ s, qualify F (atCondition state c q) s) :
    Entailed (qualify F (atCondition state c q)) (atCondition state c' q) :=
  ⟨hne, fun s hs => (hpers s hs.1).mp hs.2⟩

/-- **Without persistence the qualification does not carry.** Accounts `Bool`: the feature holds
at the test condition (`false`) in both accounts and at the event condition (`true`) in one. -/
theorem no_transfer_without_persistence :
    let state : Bool → Bool → Bool := fun s c => if c then s else true
    let q : Bool → Prop := fun x => x = true
    MixedAnswers (qualify (fun _ => True) (atCondition state false q)) (atCondition state true q) := by
  intro state q
  exact ⟨⟨true, ⟨trivial, rfl⟩, rfl⟩, ⟨false, ⟨trivial, rfl⟩, by simp [atCondition, state, q]⟩⟩

/-! ### §6a Interval persistence and onset (repair r2, 1March04 development; case refs F1/F3)

1M04-D1 ([case id withheld]) carries a 10:00 test to the whole 21:30–06:05 interval, and the onset of the
leak stays Unknown. The persistence premise is stated over a set of conditions; the onset is a
condition outside that set. -/

/-- **Transfer over a set of conditions.** If throughout the family the recorded feature at the
test condition `c` agrees with the feature at every condition of `I`, the record carries to all
of `I` at once. -/
theorem transfer_of_persistence_on {κ : Type w₁} {State : Type w₂} {F : σ → Prop}
    {state : σ → κ → State} {c : κ} {q : State → Prop} (I : Set κ)
    (hpers : ∀ s, F s → ∀ c' ∈ I, (q (state s c) ↔ q (state s c')))
    (hne : ∃ s, qualify F (atCondition state c q) s) :
    Entailed (qualify F (atCondition state c q)) (fun s => ∀ c' ∈ I, atCondition state c' q s) :=
  ⟨hne, fun s hs c' hc' => (hpers s hs.1 c' hc').mp hs.2⟩

/-- **Persistence on an interval does not settle the onset.** Conditions are times `ℕ`; the test is
at time `1` and the interval is `I = {c | 1 ≤ c}`. In account `true` the feature is already present
at time `0`; in account `false` it begins at time `1`. Persistence on `I` holds in both accounts,
the record carries to all of `I`, and the onset query (the feature at time `0`, outside `I`) has
mixed answers. -/
theorem persistence_on_not_onset :
    let state : Bool → ℕ → Bool := fun s c => if c = 0 then s else true
    let q : Bool → Prop := fun x => x = true
    let I : Set ℕ := {c | 1 ≤ c}
    let F : Bool → Prop := fun _ => True
    (∀ s, F s → ∀ c' ∈ I, (q (state s 1) ↔ q (state s c'))) ∧
      Entailed (qualify F (atCondition state 1 q)) (fun s => ∀ c' ∈ I, atCondition state c' q s) ∧
      MixedAnswers (qualify F (atCondition state 1 q)) (atCondition state 0 q) := by
  intro state q I F
  have hpers : ∀ s, F s → ∀ c' ∈ I, (q (state s 1) ↔ q (state s c')) := by
    intro s _ c' hc'
    have : c' ≠ 0 := by simp only [I, Set.mem_ofPred_eq] at hc'; omega
    simp [state, q, this]
  refine ⟨hpers, transfer_of_persistence_on I hpers ⟨true, trivial, rfl⟩, ?_, ?_⟩
  · exact ⟨true, ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨false, ⟨trivial, rfl⟩, by simp [atCondition, state, q]⟩

/-! ## §7 One-directional laws (control) -/

/-- **A record of the consequent does not establish the antecedent.** With the law `P → Q` holding
in every account, qualifying by `Q` leaves `P` mixed on a family realizing `Q ∧ ¬ P`. -/
theorem consequent_not_antecedent :
    let P : Bool → Prop := fun s => s = true
    let Q : Bool → Prop := fun _ => True
    (∀ s, P s → Q s) ∧ MixedAnswers (qualify (fun _ => True) Q) P := by
  intro P Q
  exact ⟨fun _ _ => trivial, ⟨true, ⟨trivial, trivial⟩, rfl⟩, ⟨false, ⟨trivial, trivial⟩, by decide⟩⟩

/-- **The contrapositive use is sound.** With the law `P → Q` throughout, a record excluding `Q`
excludes `P`. -/
theorem law_excludes_antecedent {F P Q : σ → Prop} (hlaw : ∀ s, F s → P s → Q s)
    (h : Excluded F Q) : Excluded F P :=
  ⟨h.1, fun s hs hp => h.2 s hs (hlaw s hs hp)⟩

/-! ## §8 Typed range readings (repair r2, 1March04 development; case refs F1/F3)

Toleranced measurements (±2 C, "about"), stipulated bounds and point values from inconsistent
sources qualify by a range, not by the exact fiber. A derived readout `g` (capacity, pressure at
the fixture, concentration under a dilution law) is compared with a threshold `θ`. The bounds carry
no provenance tag (see the module doc). -/

/-- A range reading: the account's readout lies between the stated bounds. -/
def within {α : Type v} [Preorder α] (obs : σ → α) (lo hi : α) : Qualification σ :=
  fun s => lo ≤ obs s ∧ obs s ≤ hi

/-- **A range wholly above the threshold entails the threshold query.** -/
theorem threshold_entailed_of_range_above {α : Type v} {β : Type w₁} [Preorder α] [Preorder β]
    {F : σ → Prop} {obs : σ → α} {lo hi : α} {g : α → β} {θ : β} (hg : Monotone g)
    (hθ : θ < g lo) (hne : ∃ s, qualify F (within obs lo hi) s) :
    Entailed (qualify F (within obs lo hi)) (fun s => θ < g (obs s)) :=
  ⟨hne, fun _ hs => lt_of_lt_of_le hθ (hg hs.2.1)⟩

/-- **A range wholly at or below the threshold excludes the threshold query.** -/
theorem threshold_excluded_of_range_below {α : Type v} {β : Type w₁} [Preorder α] [Preorder β]
    {F : σ → Prop} {obs : σ → α} {lo hi : α} {g : α → β} {θ : β} (hg : Monotone g)
    (hθ : g hi ≤ θ) (hne : ∃ s, qualify F (within obs lo hi) s) :
    Excluded (qualify F (within obs lo hi)) (fun s => θ < g (obs s)) :=
  ⟨hne, fun _ hs h => lt_irrefl θ (lt_of_lt_of_le h (le_trans (hg hs.2.2) hθ))⟩

/-- **A straddling range gives mixed answers**, provided accounts of the family realize values in
the range on both sides of the threshold. (Monotonicity is not needed for this direction; the
witnesses carry the inference.) -/
theorem threshold_mixed_of_straddle {α : Type v} {β : Type w₁} [Preorder α] [Preorder β]
    {F : σ → Prop} {obs : σ → α} {lo hi : α} {g : α → β} {θ : β} {s t : σ}
    (hs : F s) (hsr : within obs lo hi s) (hsθ : θ < g (obs s))
    (ht : F t) (htr : within obs lo hi t) (htθ : g (obs t) ≤ θ) :
    MixedAnswers (qualify F (within obs lo hi)) (fun s => θ < g (obs s)) :=
  ⟨⟨s, ⟨hs, hsr⟩, hsθ⟩, ⟨t, ⟨ht, htr⟩, fun h => lt_irrefl θ (lt_of_lt_of_le h htθ)⟩⟩

/-- **Reading a toleranced record at its nominal value can settle what the range leaves open.**
Accounts are the true value in `ℤ`, the readout is the identity, the threshold is `10`. The nominal
reading `12` lies inside the tolerance band `[8, 16]`. Qualifying by the nominal fiber entails the
threshold query; qualifying by the band gives mixed answers. -/
theorem nominal_vs_range :
    let F : ℤ → Prop := fun _ => True
    let obs : ℤ → ℤ := id
    let φ : ℤ → Prop := fun s => (10 : ℤ) < obs s
    ((8 : ℤ) ≤ 12 ∧ (12 : ℤ) ≤ 16) ∧
      Entailed (qualify F (fiber obs 12)) φ ∧
      MixedAnswers (qualify F (within obs 8 16)) φ := by
  intro F obs φ
  refine ⟨by omega, ⟨⟨12, trivial, rfl⟩, fun s hs => ?_⟩, ?_⟩
  · have h : s = 12 := hs.2
    simp only [φ, obs, id, h]; omega
  · exact threshold_mixed_of_straddle (g := id) (s := 12) (t := 9) trivial
      ⟨by simp [obs], by simp [obs]⟩ (by simp [obs]) trivial ⟨by simp [obs], by simp [obs]⟩
      (by simp [obs])

/-- **A monotone law used contrapositively.** Premises: throughout `F` the outcome is `g` of the
input (`hlaw`), `g` is monotone, and `θ < g x`. If the query "outcome exceeds `θ`" is excluded on
`F`, then the query "input is at least `x`" is excluded on `F`. This is `law_excludes_antecedent`
with the implication `x ≤ inp s → θ < out s` supplied by the law and monotonicity.

What it does not prove (revision r3, pre-freeze; case R4): the law is a premise holding in every
account, so the lemma neither tests nor excludes the law and does not establish the sign of a
dependence (the r2 wording "sign of a dependence" overstated it). Excluding a monotone-law account
by an observed order reversal across two conditions is not this lemma; it goes through
`law_excludes_antecedent` with one local `Monotone` step. -/
theorem monotone_law_excludes_input {α : Type v} {β : Type w₁} [Preorder α] [Preorder β]
    {F : σ → Prop} {inp : σ → α} {out : σ → β} {g : α → β} {θ : β} {x : α}
    (hlaw : ∀ s, F s → out s = g (inp s)) (hg : Monotone g) (hx : θ < g x)
    (h : Excluded F (fun s => θ < out s)) : Excluded F (fun s => x ≤ inp s) :=
  law_excludes_antecedent (fun s hs hle => by rw [hlaw s hs]; exact lt_of_lt_of_le hx (hg hle)) h

end CascadeGen9.BookI.Records
