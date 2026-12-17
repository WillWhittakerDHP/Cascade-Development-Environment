import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Coarse
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Distinctions

/-!
# Book I — Accounts, witnesses, records, questions and selection distinctions (candidate RCD-A1)

**Revision RCD-A1 (material repair after the RCD-E1 separated review; RCD-A is preserved at
`RCD/Accounts_RCD-A_01a24001.lean`).**
* Removed `WitnessSetting.supports_real`. The support–reality link is now the explicit premise
  `RealOnSupport`, and occurrences carry a `Grounding` status with `ReliableOn`.
* C2 is corrected: coverage is sufficient but not necessary (`reality_without_coverage`), and it
  gives nothing without the premise (`coverage_without_law_not_real`).
* Grain relations admit a part in two wholes (`pushRelJ`, `part_in_two_wholes`) and whole-only
  support (`coarsenWith`, `whole_only_condition`). Relational bearers are ordered tuples and are not
  distributed to their members (`relational_bearer_not_member`). C4 is scoped to pushed accounts.
* Same-bearer rival mechanisms are separated by a situation qualification, not by a selection
  (`same_records_rival_mechanisms`).
* `viewAll_perm` is scoped to pure views. Accounts contain no distinctions.

Working construction for `Repeal_Checkpoints_Definitions01` Part B. It is not adopted, seated or
released. The Owner's candidate meanings are hypotheses under test:

1. an **account** is the full set of records and distinctions related to a candidate bearer;
2. a **witness** describes an attributable *real* physical condition, while supplied reports are
   fallible;
3. a **record** is a pairwise correlation of a candidate bearer and a witness;
4. a **question** qualifies records for inclusion in a distinguished subset;
5. a **distinction** is a selection operation that selects for the witness and restricts the
   candidate bearer.

The construction keeps these meanings apart from attribution. A record holding in one account does
not, by itself, attribute anything across the family.

## Structure (weakest form found)

* `RecordFrame B O`: a type of accounts, each carrying the set of records (bearer–occurrence pairs)
  that **hold together** in it. "Full" is read as *joint*: an account keeps which records co-occur.
  The bridge `JointFrame S` instantiates it with the existing `Attribution.JointPossibility`, so the
  Book I attribution machinery is reused rather than duplicated.
* `accountOf a b`: the occurrences a bearer carries in account `a`. These are the records *related to
  a candidate bearer* (Owner meaning 1, read inside one joint account).
* `pooled F`: the individually possible pairings of a family (rival R1). Pooling loses joint
  structure (`pooled_loses_joint`). Pairwise co-occurrence loses it as well
  (`pairwise_loses_joint`, a parity triple), so a pairwise-compatibility encoding of the pooled
  records is also insufficient (rival R2 confirmed).
* `Question B O := B × O → Prop` with `select`. It lifts to an account qualification by `someQ` or
  `allQ`. The lift does not commute with conjunction (`someQ_inf_not_eq`).
* `Selection B O`: a witness selector `wit` and a bearer restriction `cand`. It has two separate
  semantics:
  - `view δ` (the interior operator `R ↦ R ∩ box δ`) **omits** records from view. It is
    idempotent, deflationary and monotone, and it composes by meet, so the order of two views does
    not matter (`view_comm`, `view_view`).
  - `admits δ` is an account qualification that **excludes** accounts in which a selected witness
    is borne outside the restriction.

  Omission is not exclusion. A sole *visible* bearer can coexist with an unexcluded rival bearer
  (`visible_sole_not_excluded`). Restricting a family by `admits` confines the candidates
  (`jcands_admits_subset`), and attribution still needs coverage.
* `WitnessSetting`: adds `Real w o` (the described condition obtains in situation `w`) and a
  grounding status per occurrence. There is no built-in link to support; see the RCD-A1 notes.
* Grain: for pushed accounts, the account of a whole collects its constituents' accounts through
  the grain map or relation (`accountOf_pushJ`, `accountOf_pushRelJ`). A whole's record does not
  yield a constituent's record (`whole_record_no_constituent`).
* Relation to the 1March10 answer distinction (`Distinctions.Distinction σ ρ := σ → ρ`):
  `qualDist (admits δ)` is a one-way, lossy reading. Different views can share one admission cell
  (`admits_forgets_view`), and not every answer cell has the form `admits δ`
  (`answer_not_admits`). They are two distinct operations, not one notion under two names.

No axiom, `sorry` or placeholder is used. The selection operator is named `view` to avoid any
identification with the Owner-cited operation `K`, which no reachable source declares.
-/

namespace CascadeGen9.BookI.Accounts

open Cascade.QuestionStatus CascadeGen9.BookI.Records CascadeGen9.BookI.Attribution

/-! ## §1 Record frames: accounts that keep records together -/

/-- An account space whose accounts carry the records (bearer, occurrence) holding together. -/
structure RecordFrame (B O : Type) where
  Acct : Type
  recs : Acct → Set (B × O)

variable {B O : Type}

/-- The occurrences that bearer `b` carries in account `a` (Owner meaning 1, inside one account). -/
def accountOf (R : RecordFrame B O) (a : R.Acct) (b : B) : Set O := {o | (b, o) ∈ R.recs a}

/-- An account's records are the union of its bearers' accounts. -/
theorem recs_eq_iUnion (R : RecordFrame B O) (a : R.Acct) :
    R.recs a = ⋃ b, (fun o => (b, o)) '' accountOf R a b := by
  ext ⟨b, o⟩; constructor
  · intro h; exact Set.mem_iUnion.2 ⟨b, o, h, rfl⟩
  · intro h
    obtain ⟨b', o', ho', he⟩ := Set.mem_iUnion.1 h
    cases he; exact ho'

/-- The individually possible pairings of a family (rival R1). -/
def pooled (R : RecordFrame B O) (F : R.Acct → Prop) : Set (B × O) :=
  {r | ∃ a, F a ∧ r ∈ R.recs a}

/-- Two records co-occur in some account of the family. -/
def PairCompat (R : RecordFrame B O) (F : R.Acct → Prop) (r r' : B × O) : Prop :=
  ∃ a, F a ∧ r ∈ R.recs a ∧ r' ∈ R.recs a

/-- A family-level candidate set for an occurrence, read from pooled records. -/
def cands (R : RecordFrame B O) (F : R.Acct → Prop) (o : O) : Set B := {b | (b, o) ∈ pooled R F}

/-! ## §2 Functional frames (one bearer per occurrence) and the separating examples -/

/-- Accounts that assign exactly one bearer to each occurrence. -/
def funFrame (B O : Type) : RecordFrame B O where
  Acct := O → B
  recs f := {r | f r.2 = r.1}

/-- **Pooling loses joint structure.** On two occurrences and two bearers, the diagonal family
`{(x,x)}` and the crossed family `{(x,¬x)}` have the same pooled records, yet "both occurrences have
the same bearer" is entailed in one and excluded in the other. -/
theorem pooled_loses_joint :
    let Diag : (Bool → Bool) → Prop := fun f => f false = f true
    let Cross : (Bool → Bool) → Prop := fun g => g false ≠ g true
    pooled (funFrame Bool Bool) Diag = pooled (funFrame Bool Bool) Cross ∧
      Entailed Diag (fun f => f false = f true) ∧ Excluded Cross (fun f => f false = f true) := by
  intro Diag Cross
  refine ⟨?_, ⟨⟨fun _ => true, rfl⟩, fun _ h => h⟩, ⟨⟨id, by decide⟩, fun _ h => h⟩⟩
  ext ⟨b, o⟩
  simp only [pooled, funFrame, Set.mem_ofPred_eq, Diag, Cross]
  constructor
  · rintro -
    cases o
    · exact ⟨fun x => if x then !b else b, by cases b <;> decide, by simp⟩
    · exact ⟨fun x => if x then b else !b, by cases b <;> decide, by simp⟩
  · rintro -
    exact ⟨fun _ => b, rfl, rfl⟩

/-- Even parity of a three-occurrence assignment. -/
def evenP (f : Fin 3 → Bool) : Prop := ((f 0).xor ((f 1).xor (f 2))) = false

instance : DecidablePred evenP := fun f => inferInstanceAs (Decidable (_ = _))

/-- **Pairwise co-occurrence loses joint structure (parity triple).** The even- and odd-parity
families have the same pairwise-compatible records, yet even parity is entailed in one and excluded
in the other. A pooled-plus-pairwise-compatibility encoding cannot recover the accounts. -/
theorem pairwise_loses_joint :
    (∀ r r' : Bool × Fin 3, PairCompat (funFrame Bool (Fin 3)) evenP r r' ↔
        PairCompat (funFrame Bool (Fin 3)) (fun f => ¬ evenP f) r r') ∧
      Entailed evenP evenP ∧ Excluded (fun f => ¬ evenP f) evenP := by
  refine ⟨?_, ⟨⟨fun _ => false, rfl⟩, fun _ h => h⟩, ⟨⟨fun _ => true, by decide⟩, fun _ h => h⟩⟩
  intro r r'
  simp only [PairCompat, funFrame, Set.mem_ofPred_eq]
  revert r r'
  decide

/-- Rejoining the pooled records: all functional accounts whose records are each individually
possible (the join of the single-occurrence marginals). -/
def rejoin (F : (O → B) → Prop) : (O → B) → Prop := fun f => ∀ o, (f o, o) ∈ pooled (funFrame B O) F

/-- A family lies inside the rejoin of its own records. -/
theorem le_rejoin (F : (O → B) → Prop) : F ≤ rejoin F := fun f hf o => ⟨f, hf, rfl⟩

/-- **Rejoining can add spurious accounts (the lossless-join gap).** The diagonal family is strictly
smaller than the rejoin of its records; that rejoin contains a crossed account. -/
theorem rejoin_spurious :
    rejoin (B := Bool) (O := Bool) (fun f => f false = f true) (fun x => !x) ∧
      ¬ ((fun x : Bool => !x) false = (fun x : Bool => !x) true) := by
  refine ⟨fun o => ?_, by decide⟩
  cases o
  · exact ⟨fun _ => true, rfl, rfl⟩
  · exact ⟨fun _ => false, rfl, rfl⟩

/-- **Pairwise-consistent contexts can be globally inconsistent (contextual triple).** Three
two-occurrence constraints (`f0 = f1`, `f1 = f2`, `f0 ≠ f2`) are each satisfiable with every bearer
available at every occurrence, while no single account satisfies all three. This is inconsistency
of the combined account. It is distinct from the underdetermination in `pooled_loses_joint`. -/
theorem contexts_consistent_jointly_inconsistent :
    (∃ f : Fin 3 → Bool, f 0 = f 1) ∧ (∃ f : Fin 3 → Bool, f 1 = f 2) ∧
      (∃ f : Fin 3 → Bool, f 0 ≠ f 2) ∧
      (∀ (i : Fin 3) (b : Bool), (∃ f : Fin 3 → Bool, f 0 = f 1 ∧ f i = b) ∧
        (∃ f : Fin 3 → Bool, f 1 = f 2 ∧ f i = b) ∧ (∃ f : Fin 3 → Bool, f 0 ≠ f 2 ∧ f i = b)) ∧
      Inconsistent (fun f : Fin 3 → Bool => f 0 = f 1 ∧ f 1 = f 2 ∧ f 0 ≠ f 2) := by
  refine ⟨⟨fun _ => true, rfl⟩, ⟨fun _ => true, rfl⟩, ⟨fun i => decide (i = 0), by decide⟩,
    by decide, ?_⟩
  rintro ⟨f, h01, h12, h02⟩
  exact h02 (h01.trans h12)

/-! ## §3 Questions on records and their lifts to accounts -/

/-- A question: a qualification for inclusion in a distinguished subset of records. -/
abbrev Question (B O : Type) := B × O → Prop

/-- The records of an account selected by a question. -/
def select (R : RecordFrame B O) (Q : Question B O) (a : R.Acct) : Set (B × O) :=
  R.recs a ∩ {r | Q r}

/-- Existential lift: the account has a qualifying record. -/
def someQ (R : RecordFrame B O) (Q : Question B O) : Qualification R.Acct :=
  fun a => ∃ r ∈ R.recs a, Q r

/-- Universal lift: every record of the account qualifies. -/
def allQ (R : RecordFrame B O) (Q : Question B O) : Qualification R.Acct :=
  fun a => ∀ r ∈ R.recs a, Q r

theorem someQ_iff_select_nonempty (R : RecordFrame B O) (Q : Question B O) (a : R.Acct) :
    someQ R Q a ↔ (select R Q a).Nonempty :=
  ⟨fun ⟨r, hr, hq⟩ => ⟨r, hr, hq⟩, fun ⟨r, hr, hq⟩ => ⟨r, hr, hq⟩⟩

theorem someQ_inf_le (R : RecordFrame B O) (Q Q' : Question B O) :
    someQ R (Q ⊓ Q') ≤ someQ R Q ⊓ someQ R Q' :=
  fun _ ⟨r, hr, hq, hq'⟩ => ⟨⟨r, hr, hq⟩, ⟨r, hr, hq'⟩⟩

theorem allQ_inf (R : RecordFrame B O) (Q Q' : Question B O) :
    allQ R (Q ⊓ Q') = allQ R Q ⊓ allQ R Q' := by
  funext a; apply propext
  exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩,
    fun h r hr => ⟨h.1 r hr, h.2 r hr⟩⟩

/-- **The existential lift does not commute with conjunction.** One account can satisfy two record
questions with different records while no single record satisfies both. -/
theorem someQ_inf_not_eq :
    ∃ (R : RecordFrame Bool Bool) (Q Q' : Question Bool Bool),
      someQ R (Q ⊓ Q') ≠ someQ R Q ⊓ someQ R Q' := by
  refine ⟨funFrame Bool Bool, fun r => r.2 = false, fun r => r.2 = true, fun h => ?_⟩
  have h1 : (someQ (funFrame Bool Bool) (fun r => r.2 = false) ⊓
      someQ (funFrame Bool Bool) (fun r => r.2 = true)) (fun _ => true) :=
    ⟨⟨(true, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩⟩
  rw [← h] at h1
  obtain ⟨r, -, h2, h3⟩ := h1
  exact Bool.false_ne_true (h2.symm.trans h3)

/-- Family-level reading of a question through `Records.qualify`. -/
theorem qualify_someQ (R : RecordFrame B O) (F : R.Acct → Prop) (Q : Question B O) (a : R.Acct) :
    qualify F (someQ R Q) a ↔ F a ∧ (select R Q a).Nonempty := by
  rw [← someQ_iff_select_nonempty]; rfl

/-! ## §4 Selection distinctions: view (omission) and admission (exclusion) -/

/-- A selection: which witnesses are selected and to which candidate bearers they are restricted. -/
structure Selection (B O : Type) where
  wit : O → Prop
  cand : B → Prop

/-- The selected region of record space. -/
def box (δ : Selection B O) : Set (B × O) := {r | δ.cand r.1 ∧ δ.wit r.2}

/-- Meet of selections. -/
def Selection.meet (δ ε : Selection B O) : Selection B O :=
  ⟨fun o => δ.wit o ∧ ε.wit o, fun b => δ.cand b ∧ ε.cand b⟩

/-- **View** (omission): keep only records inside the selected region. -/
def view (δ : Selection B O) (X : Set (B × O)) : Set (B × O) := X ∩ box δ

theorem view_le (δ : Selection B O) (X : Set (B × O)) : view δ X ⊆ X := Set.inter_subset_left

theorem view_mono (δ : Selection B O) {X Y : Set (B × O)} (h : X ⊆ Y) : view δ X ⊆ view δ Y :=
  Set.inter_subset_inter_left _ h

theorem view_idem (δ : Selection B O) (X : Set (B × O)) : view δ (view δ X) = view δ X := by
  simp [view, Set.inter_assoc]

theorem view_view (δ ε : Selection B O) (X : Set (B × O)) :
    view δ (view ε X) = view (δ.meet ε) X := by
  ext ⟨b, o⟩
  simp only [view, box, Selection.meet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- **Views commute**: the order of two pure selections does not matter. -/
theorem view_comm (δ ε : Selection B O) (X : Set (B × O)) :
    view δ (view ε X) = view ε (view δ X) := by
  simp only [view]; rw [Set.inter_assoc, Set.inter_comm (box ε), ← Set.inter_assoc]

/-- **Admission** (exclusion): no selected witness is borne outside the restriction. -/
def admits (R : RecordFrame B O) (δ : Selection B O) : Qualification R.Acct :=
  fun a => ∀ r ∈ R.recs a, δ.wit r.2 → δ.cand r.1

/-- Admission is a universal question on records. -/
theorem admits_eq_allQ (R : RecordFrame B O) (δ : Selection B O) :
    admits R δ = allQ R (fun r => δ.wit r.2 → δ.cand r.1) := rfl

/-- Admission constraints commute as qualifications (`Records.qualify_comm`). -/
theorem admits_comm (R : RecordFrame B O) (F : R.Acct → Prop) (δ ε : Selection B O) :
    qualify (qualify F (admits R δ)) (admits R ε) = qualify (qualify F (admits R ε)) (admits R δ) :=
  qualify_comm F _ _

/-- Candidates after admission lie inside the restriction, for every selected witness. -/
theorem cands_admits_subset (R : RecordFrame B O) (F : R.Acct → Prop) (δ : Selection B O) {o : O}
    (ho : δ.wit o) : cands R (qualify F (admits R δ)) o ⊆ {b | δ.cand b} :=
  fun _ ⟨_, ⟨_, hadm⟩, hr⟩ => hadm _ hr ho

/-- **Omission is not exclusion.** In the full two-occurrence family, viewing occurrence `false`
through the restriction `{true}` shows `true` as its only visible bearer. Yet an account bearing it
by `false` survives in the family, and the candidate set is unchanged. -/
theorem visible_sole_not_excluded :
    let R := funFrame Bool Bool
    let δ : Selection Bool Bool := ⟨fun o => o = false, fun b => b = true⟩
    let F : R.Acct → Prop := fun _ => True
    {b | ∃ a, F a ∧ (b, false) ∈ view δ (R.recs a)} = {true} ∧
      cands R F false = Set.univ ∧ ¬ Entailed F (admits R δ) := by
  intro R δ F
  refine ⟨?_, ?_, ?_⟩
  · ext b; constructor
    · rintro ⟨a, -, -, hb, -⟩; exact hb
    · intro hb
      refine ⟨fun _ => b, trivial, rfl, hb, rfl⟩
  · ext b; exact ⟨fun _ => trivial, fun _ => ⟨fun _ => b, trivial, rfl⟩⟩
  · rintro ⟨-, h⟩
    have := h (fun _ => false) trivial (false, false) rfl rfl
    exact Bool.false_ne_true this

/-! ## §5 Bridge to the existing joint attribution interface -/

section Joint
variable (S : AttributionSetting)

/-- The record frame of joint possibilities: a record holds when the bearer is among the subjects. -/
def JointFrame : RecordFrame S.Cand S.Occ where
  Acct := JointPossibility S
  recs ω := {r | r.1 ∈ ω.subjects r.2}

variable {S}

/-- Candidate sets read from pooled records are exactly the existing joint candidate sets. -/
theorem cands_jointFrame (F : JointPossibility S → Prop) (o : S.Occ) :
    cands (JointFrame S) F o = JCands F o := rfl

/-- Accounts of a bearer in the joint frame are the occurrences it is among the subjects of. -/
theorem accountOf_jointFrame (ω : JointPossibility S) (b : S.Cand) :
    accountOf (JointFrame S) ω b = {o | b ∈ ω.subjects o} := rfl

/-- Joint attribution reads as a statement about each account's record fibre. -/
theorem jointAttributedOn_iff_fibre {F : JointPossibility S → Prop} {o : S.Occ} {T : Set S.Cand} :
    JointAttributedOn F o T ↔ Entailed F (fun ω => {b | (b, o) ∈ (JointFrame S).recs ω} = T) :=
  Iff.rfl

/-- Admission confines joint candidates to the restriction. -/
theorem jcands_admits_subset (F : JointPossibility S → Prop) (δ : Selection S.Cand S.Occ)
    {o : S.Occ} (ho : δ.wit o) :
    JCands (qualify F (admits (JointFrame S) δ)) o ⊆ {b | δ.cand b} :=
  cands_admits_subset (JointFrame S) F δ ho

end Joint

/-! ## §6 Witness reality, its warrant, and fallible reports (repaired in RCD-A1)

RCD-A had a structure field `supports_real : Supports w o b → Real w o`. That let an interpretive
support law force reality: with a permissive law no report could ever be false (stage-2 review G1).
In RCD-A1 reality is a separate per-situation field with **no built-in link**. The link is an
explicit premise, `RealOnSupport`, whose warrant must come from outside the record. Coverage
together with that premise is sufficient for reality. Coverage is **not necessary**
(`reality_without_coverage`), and **not sufficient without the premise**
(`coverage_without_law_not_real`). Each occurrence also carries a grounding status (observed,
reported, documented, stipulated, inferred); a reliability premise may be scoped to statuses. -/

/-- How a supplied occurrence is grounded in the material. -/
inductive Grounding | observed | reported | documented | stipulated | inferred
  deriving DecidableEq

/-- An attribution setting whose occurrences describe conditions that may or may not obtain, each
with a grounding status. No link between support and reality is built in. -/
structure WitnessSetting extends AttributionSetting where
  /-- The described condition actually obtains in situation `w`. -/
  Real : World → Occ → Prop
  /-- How each occurrence is supplied. -/
  grounding : Occ → Grounding

section Witness
variable {T : WitnessSetting}

/-- The **support–reality law**, a premise whose warrant must come from outside the record. -/
def RealOnSupport (T : WitnessSetting) : Prop :=
  ∀ w o b, T.Supports w o b → T.Real w o

/-- A **status-scoped reliability premise**: reports with a status in `G` describe real conditions
in every admitted account. -/
def ReliableOn (T : WitnessSetting) (G : Set Grounding)
    (F : JointPossibility T.toAttributionSetting → Prop) : Prop :=
  ∀ ω, F ω → ∀ o, T.grounding o ∈ G → T.Real ω.world o

/-- Every account of the family gives the occurrence some bearer (for any attribution setting). -/
def JCovered {S : AttributionSetting} (F : JointPossibility S → Prop) (o : S.Occ) : Prop :=
  ∀ ω, F ω → (ω.subjects o).Nonempty

theorem real_of_mem (hlaw : RealOnSupport T) {ω : JointPossibility T.toAttributionSetting}
    {o : T.Occ} {b : T.Cand} (h : b ∈ ω.subjects o) : T.Real ω.world o :=
  hlaw _ _ _ (ω.supported o b h)

/-- **Reality without identity (sufficiency).** Under the support–reality law and joint coverage,
the condition is entailed real. -/
theorem real_entailed_of_jcovered (hlaw : RealOnSupport T)
    {F : JointPossibility T.toAttributionSetting → Prop} {o : T.Occ}
    (hne : ∃ ω, F ω) (hcov : JCovered F o) : Entailed F (fun ω => T.Real ω.world o) :=
  ⟨hne, fun ω hω => let ⟨_, hb⟩ := hcov ω hω; real_of_mem hlaw hb⟩

/-- Reliability on a status yields reality for occurrences of that status, without coverage. -/
theorem real_entailed_of_reliable {G : Set Grounding}
    {F : JointPossibility T.toAttributionSetting → Prop} {o : T.Occ}
    (hne : ∃ ω, F ω) (hrel : ReliableOn T G F) (hg : T.grounding o ∈ G) :
    Entailed F (fun ω => T.Real ω.world o) :=
  ⟨hne, fun ω hω => hrel ω hω o hg⟩

/-- A small witness setting: one occurrence of grounding `g`, two candidate bearers, situations
`Bool`; the condition is real in situation `true`; support is licensed only where real. -/
def W0 (g : Grounding) : WitnessSetting where
  Occ := Unit
  Content := Unit
  content := fun _ => ()
  Cand := Bool
  Eligible := fun _ _ => True
  World := Bool
  Supports := fun w _ _ => w = true
  Real := fun w _ => w = true
  grounding := fun _ => g

theorem W0_realOnSupport (g : Grounding) : RealOnSupport (W0 g) := fun _ _ _ h => h

/-- The account in situation `w` with subjects `X`; subjects need `w = true`. -/
def W0acct (g : Grounding) (w : Bool) (X : Set Bool) (hX : X.Nonempty → w = true) :
    JointPossibility (W0 g).toAttributionSetting :=
  ⟨w, fun _ => X, fun _ _ _ => trivial, fun _ b hb => hX ⟨b, hb⟩⟩

/-- **The condition can be real while its bearer stays open.** Two accounts in situation `true`
give the occurrence the bearers `false` and `true` respectively. Under the (model-warranted)
support–reality law, reality is entailed; "the bearer is `true`" is mixed. -/
theorem real_entailed_bearer_open (g : Grounding) :
    let F : JointPossibility (W0 g).toAttributionSetting → Prop := fun ω =>
      ω = W0acct g true {false} (fun _ => rfl) ∨ ω = W0acct g true {true} (fun _ => rfl)
    Entailed F (fun ω => (W0 g).Real ω.world ()) ∧
      MixedAnswers F (fun ω => true ∈ ω.subjects ()) := by
  intro F
  refine ⟨real_entailed_of_jcovered (W0_realOnSupport g) ⟨_, Or.inl rfl⟩ ?_, ?_, ?_⟩
  · rintro ω (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · exact ⟨W0acct g true {true} (fun _ => rfl), Or.inr rfl, rfl⟩
  · refine ⟨W0acct g true {false} (fun _ => rfl), Or.inl rfl, ?_⟩
    show true ∉ ({false} : Set Bool)
    simp

/-- **Coverage is not necessary for reality.** An account in situation `true` with no bearer: the
condition is entailed real, the occurrence is not covered. -/
theorem reality_without_coverage (g : Grounding) :
    let F : JointPossibility (W0 g).toAttributionSetting → Prop :=
      fun ω => ω = W0acct g true ∅ (fun h => rfl)
    Entailed F (fun ω => (W0 g).Real ω.world ()) ∧ ¬ JCovered F () := by
  intro F
  refine ⟨⟨⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩, fun h => ?_⟩
  obtain ⟨b, hb⟩ := h _ rfl
  exact hb

/-- **A supplied report is fallible.** The family keeps a situation in which the reported condition
does not obtain: reality is mixed, whatever the report's grounding. -/
theorem report_without_coverage_mixed (g : Grounding) :
    let F : JointPossibility (W0 g).toAttributionSetting → Prop := fun ω =>
      ω = W0acct g true {true} (fun _ => rfl) ∨ ω = W0acct g false ∅ (fun h => absurd h (by simp))
    MixedAnswers F (fun ω => (W0 g).Real ω.world ()) ∧ ¬ JCovered F () := by
  intro F
  refine ⟨⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, fun h => Bool.false_ne_true h⟩⟩, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h _ (Or.inr rfl)
  exact hb

/-- A permissive setting: support licensed everywhere, condition real nowhere. -/
def Wlax : WitnessSetting where
  Occ := Unit
  Content := Unit
  content := fun _ => ()
  Cand := Bool
  Eligible := fun _ _ => True
  World := Unit
  Supports := fun _ _ _ => True
  Real := fun _ _ => False
  grounding := fun _ => .reported

/-- **Coverage without the support–reality law gives no reality.** Every account names a bearer,
yet the condition is excluded: an attribution licence is not evidence that the condition obtains. -/
theorem coverage_without_law_not_real :
    let ω : JointPossibility Wlax.toAttributionSetting :=
      ⟨(), fun _ => {true}, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    JCovered (fun ω' => ω' = ω) () ∧ Excluded (fun ω' => ω' = ω) (fun ω' => Wlax.Real ω'.world ()) ∧
      ¬ RealOnSupport Wlax := by
  intro ω
  refine ⟨fun _ h => by subst h; exact ⟨true, rfl⟩, ⟨⟨ω, rfl⟩, fun _ _ h => h⟩, fun h => ?_⟩
  exact h () () true trivial

end Witness

/-! ## §7 Grain (repaired in RCD-A1)

RCD-A stated "a whole's account is the union of its constituents' accounts" in general, while
proving it only for pushed accounts (review G6). RCD-A1 separates the cases:

* along a grain **relation** (a part may belong to several wholes), a pushed account gives each
  related whole every constituent record (`accountOf_pushRelJ`);
* a whole's record does not give a constituent's record (`whole_record_no_constituent`);
* a coarse setting may admit **whole-only support** (`coarsenWith`), so a whole can carry a
  condition carried by no constituent: cycle rate, non-conformity, excess load
  (`whole_only_condition`). C4 is therefore scoped to pushed accounts.

A condition that is a relation between two assemblies is represented by taking the candidate
bearer type to contain ordered role tuples (e.g. `Cand := A × A`). It is not distributed to each
member: no member law is built in, and any distribution must be supplied as a warranted law
(`relational_bearer_not_member`). -/

section Grain
variable {S : AttributionSetting} {K : Type}

/-- The coarse setting along a grain relation, with optional whole-only support. -/
def coarsenWith (S : AttributionSetting) (ρ : S.Cand → K → Prop)
    (WholeSupports : S.World → S.Occ → K → Prop) : AttributionSetting where
  Occ := S.Occ
  Content := S.Content
  content := S.content
  Cand := K
  Eligible o k := (∃ c, S.Eligible o c ∧ ρ c k) ∨ ∃ w, WholeSupports w o k
  World := S.World
  Supports w o k := (∃ c, S.Supports w o c ∧ ρ c k) ∨ WholeSupports w o k

/-- Push a joint possibility along a grain relation. -/
def pushRelJ (ρ : S.Cand → K → Prop) (WS : S.World → S.Occ → K → Prop) (ω : JointPossibility S) :
    JointPossibility (coarsenWith S ρ WS) where
  world := ω.world
  subjects o := {k | ∃ c ∈ ω.subjects o, ρ c k}
  eligible o k h := by
    obtain ⟨c, hc, hρ⟩ := h
    exact Or.inl ⟨c, ω.eligible o c hc, hρ⟩
  supported o k h := by
    obtain ⟨c, hc, hρ⟩ := h
    exact Or.inl ⟨c, ω.supported o c hc, hρ⟩

/-- **A pushed whole's account collects every related constituent's account.** -/
theorem accountOf_pushRelJ (ρ : S.Cand → K → Prop) (WS : S.World → S.Occ → K → Prop)
    (ω : JointPossibility S) (k : K) :
    accountOf (JointFrame (coarsenWith S ρ WS)) (pushRelJ ρ WS ω) k =
      ⋃ b ∈ {b | ρ b k}, accountOf (JointFrame S) ω b := by
  ext o
  constructor
  · rintro ⟨b, hb, hρ⟩; exact Set.mem_iUnion₂.2 ⟨b, hρ, hb⟩
  · intro h
    obtain ⟨b, hρ, hb⟩ := Set.mem_iUnion₂.1 h
    exact ⟨b, hb, hρ⟩

/-- **A part in two wholes.** Along a relation, one constituent record yields a record of each
whole it belongs to. -/
theorem part_in_two_wholes :
    let S : AttributionSetting := ⟨Unit, Unit, fun _ => (), Unit, fun _ _ => True, Unit,
      fun _ _ _ => True⟩
    let ω : JointPossibility S := ⟨(), fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    ∀ k : Bool, () ∈ accountOf (JointFrame (coarsenWith S (fun _ _ => True) (fun _ _ _ => False)))
      (pushRelJ (fun _ _ => True) (fun _ _ _ => False) ω) k := by
  intro S ω k
  exact ⟨(), trivial, trivial⟩

/-- Push a joint possibility along a grain function (RCD-A, kept): the function case of
`pushRelJ` with no whole-only support. -/
def pushJ (π : S.Cand → K) (ω : JointPossibility S) : JointPossibility (Coarse.coarsen S π) where
  world := ω.world
  subjects o := π '' ω.subjects o
  eligible o k h := by
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, ω.eligible o c hc, rfl⟩
  supported o k h := by
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, ω.supported o c hc, rfl⟩

/-- For **pushed** accounts, a whole's account is the union of its constituents' accounts. -/
theorem accountOf_pushJ (π : S.Cand → K) (ω : JointPossibility S) (k : K) :
    accountOf (JointFrame (Coarse.coarsen S π)) (pushJ π ω) k =
      ⋃ b ∈ π ⁻¹' {k}, accountOf (JointFrame S) ω b := by
  ext o
  simp only [accountOf, JointFrame, pushJ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion,
    Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, rfl, hb⟩
  · rintro ⟨b, rfl, hb⟩; exact ⟨b, hb, rfl⟩

/-- **A whole's record does not give a constituent's record.** -/
theorem whole_record_no_constituent :
    ∃ (S : AttributionSetting) (π : S.Cand → Unit) (ω : JointPossibility S) (o : S.Occ) (b : S.Cand),
      o ∈ accountOf (JointFrame (Coarse.coarsen S π)) (pushJ π ω) (π b) ∧
        o ∉ accountOf (JointFrame S) ω b := by
  let S : AttributionSetting := ⟨Unit, Unit, fun _ => (), Bool, fun _ _ => True, Unit,
    fun _ _ _ => True⟩
  refine ⟨S, fun _ => (), ⟨(), fun _ => {true}, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, (),
    false, ⟨true, rfl, rfl⟩, ?_⟩
  simp [accountOf, JointFrame]

/-- **A whole-only condition.** With whole-only support, a coarse account can give the whole a
condition while no constituent carries it and no fine support exists. -/
theorem whole_only_condition :
    let S : AttributionSetting := ⟨Unit, Unit, fun _ => (), Bool, fun _ _ => True, Unit,
      fun _ _ _ => False⟩
    let C := coarsenWith S (fun _ (_ : Unit) => True) (fun _ _ _ => True)
    ∃ ω : JointPossibility C, () ∈ accountOf (JointFrame C) ω () ∧
      ∀ ω' : JointPossibility S, ∀ o b, b ∉ ω'.subjects o := by
  intro S C
  refine ⟨⟨(), fun _ => Set.univ, fun _ _ _ => Or.inr ⟨(), trivial⟩, fun _ _ _ => Or.inr trivial⟩,
    trivial, fun ω' o b hb => ω'.supported o b hb⟩

/-- A relational candidate bearer (an ordered pair of assemblies) and a member. -/
def relS : AttributionSetting :=
  ⟨Unit, Unit, fun _ => (), Bool ⊕ (Bool × Bool), fun _ _ => True, Unit, fun _ _ _ => True⟩

/-- **A relational record is not a member's record.** The gap is borne by the ordered pair
`(veneer, ceiling)` in an account; neither member carries it there. Distribution needs a law. -/
theorem relational_bearer_not_member :
    let ω : JointPossibility relS :=
      ⟨(), fun _ => {Sum.inr (false, true)}, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    () ∈ accountOf (JointFrame relS) ω (Sum.inr (false, true)) ∧
      () ∉ accountOf (JointFrame relS) ω (Sum.inl false) ∧
      () ∉ accountOf (JointFrame relS) ω (Sum.inl true) := by
  intro ω
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have h' : (Sum.inl false : Bool ⊕ (Bool × Bool)) ∈ ({Sum.inr (false, true)} : Set _) := h
    simp at h'
  · have h' : (Sum.inl true : Bool ⊕ (Bool × Bool)) ∈ ({Sum.inr (false, true)} : Set _) := h
    simp at h'

end Grain

/-! ## §8 Order of operations and the noncircular presentation -/

/-- Applying a list of selections by view is the view by their meet. A list of selections is
syntax over records and needs no account to be defined. This gives a noncircular presentation of
the Owner's account/distinction reading **only for pure views**. Accounts themselves contain no
distinctions here. Order-dependent acts (a destructive intervention, measuring before a system
settles) are not views; they belong to histories (Book III) and are outside this theorem. -/
def viewAll : List (Selection B O) → Set (B × O) → Set (B × O)
  | [], X => X
  | δ :: L, X => view δ (viewAll L X)

theorem viewAll_eq_inter (L : List (Selection B O)) (X : Set (B × O)) :
    viewAll L X = X ∩ {r | ∀ δ ∈ L, r ∈ box δ} := by
  induction L with
  | nil => ext r; simp [viewAll]
  | cons δ L ih =>
    ext r
    simp only [viewAll, view, ih, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons,
      forall_eq_or_imp]
    tauto

/-- **Order-free pure views.** Permuting applied *views* does not change the result. This says nothing about the order of inspection acts or interventions. -/
theorem viewAll_perm {L L' : List (Selection B O)} (h : L.Perm L') (X : Set (B × O)) :
    viewAll L X = viewAll L' X := by
  rw [viewAll_eq_inter, viewAll_eq_inter]
  ext r; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨fun hr δ hδ => hr δ (h.mem_iff.2 hδ),
    fun hr δ hδ => hr δ (h.mem_iff.1 hδ)⟩

/-! ## §9 Relation to the 1March10 answer distinction -/

open CascadeGen9.BookI.Distinctions in
/-- Admission read as a two-cell answer distinction on accounts. -/
noncomputable def admitsDist (R : RecordFrame B O) (δ : Selection B O) : Distinction R.Acct Bool :=
  qualDist (admits R δ)

open CascadeGen9.BookI.Distinctions in
theorem cell_admitsDist (R : RecordFrame B O) (δ : Selection B O) :
    cell (admitsDist R δ) true = admits R δ :=
  cell_qualDist _

/-- The frame whose accounts are arbitrary record sets. -/
def setFrame (B O : Type) : RecordFrame B O where
  Acct := Set (B × O)
  recs X := X

/-- **The admission reading forgets the view.** Two selections with the same admission
qualification can give different views of the same account. -/
theorem admits_forgets_view :
    ∃ δ ε : Selection Bool Bool, admits (setFrame Bool Bool) δ = admits (setFrame Bool Bool) ε ∧
      view δ Set.univ ≠ view ε Set.univ := by
  refine ⟨⟨fun _ => True, fun _ => True⟩, ⟨fun _ => False, fun _ => True⟩, ?_, ?_⟩
  · funext X; apply propext
    exact ⟨fun _ _ _ h => h.elim, fun _ _ _ _ => trivial⟩
  · intro h
    have hm : ((true, true) : Bool × Bool) ∈ view ⟨fun _ => True, fun _ => True⟩ Set.univ :=
      ⟨trivial, trivial, trivial⟩
    rw [h] at hm
    exact hm.2.2

open CascadeGen9.BookI.Distinctions in
/-- **Not every answer cell is an admission.** The answer distinction "the account has some
record" has a `true` cell that is not of the form `admits δ`, because admission always holds of the
empty account. -/
theorem answer_not_admits :
    ¬ ∃ δ : Selection Bool Bool,
      cell (qualDist (fun X : (setFrame Bool Bool).Acct => X.Nonempty)) true =
        admits (setFrame Bool Bool) δ := by
  rintro ⟨δ, h⟩
  rw [cell_qualDist] at h
  have : admits (setFrame Bool Bool) δ (∅ : Set (Bool × Bool)) := fun _ hr => hr.elim
  rw [← h] at this
  exact Set.not_nonempty_empty this

/-! ## §10 The 1March10 refinement order and Mathlib's `Function.FactorsThrough` -/

section Refinement
open CascadeGen9.BookI.Distinctions
variable {σ ρ ρ' : Type}

/-- 1March10 refinement implies Mathlib's factorisation. -/
theorem factorsThrough_of_refines {e : Distinction σ ρ'} {d : Distinction σ ρ}
    (h : Refines e d) : Function.FactorsThrough d e := by
  obtain ⟨f, hf⟩ := h
  intro a b hab
  rw [hf a, hf b, hab]

/-- With an inhabited answer type, Mathlib's factorisation gives 1March10 refinement. -/
theorem refines_of_factorsThrough [Nonempty ρ] {e : Distinction σ ρ'} {d : Distinction σ ρ}
    (h : Function.FactorsThrough d e) : Refines e d :=
  ⟨Function.extend e d (fun _ => Classical.arbitrary ρ), fun s => (h.extend_apply _ s).symm⟩

/-- **The two orders differ on an empty answer type.** With no accounts and no answers, the empty
distinction factors through a distinction into `Unit`, but there is no function `Unit → Empty`. -/
theorem refines_factorsThrough_gap :
    ∃ (e : Distinction Empty Unit) (d : Distinction Empty Empty),
      Function.FactorsThrough d e ∧ ¬ Refines e d :=
  ⟨fun x => x.elim, fun x => x.elim, fun a => a.elim, fun ⟨f, _⟩ => (f ()).elim⟩

end Refinement

/-! ## §11 Same-bearer rival mechanisms (added in RCD-A1)

Records alone do not identify an account: a joint possibility also carries its situation
(`world`). Two rival mechanisms at the same bearer (wind pressure versus blockage at one cap; fire
versus no fire in one flue) can give identical records. No selection, which restricts only
bearers and witnesses, separates them. Their exclusion is an account-level qualification on the
situation, through `Records.qualify` (review finding G5). -/

/-- A qualification on the situation of joint accounts. -/
def worldQ {S : AttributionSetting} (P : S.World → Prop) : Qualification (JointPossibility S) :=
  fun ω => P ω.world

/-- **Same records, rival mechanisms.** Two accounts with equal records and different situations:
every selection's admission treats them alike, yet a qualification on the situation separates
them. -/
theorem same_records_rival_mechanisms :
    let S : AttributionSetting := ⟨Unit, Unit, fun _ => (), Unit, fun _ _ => True, Bool,
      fun _ _ _ => True⟩
    let ω₁ : JointPossibility S := ⟨false, fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    let ω₂ : JointPossibility S := ⟨true, fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    (JointFrame S).recs ω₁ = (JointFrame S).recs ω₂ ∧
      (∀ δ : Selection S.Cand S.Occ, admits (JointFrame S) δ ω₁ ↔ admits (JointFrame S) δ ω₂) ∧
      Entailed (qualify (fun ω => ω = ω₁ ∨ ω = ω₂) (worldQ (S := S) (· = true)))
        (fun ω => ω.world = true) ∧
      ω₁ ≠ ω₂ := by
  intro S ω₁ ω₂
  refine ⟨rfl, fun _ => Iff.rfl, ⟨⟨ω₂, Or.inr rfl, rfl⟩, fun _ h => h.2⟩, fun h => ?_⟩
  have := congrArg JointPossibility.world h
  exact Bool.false_ne_true this

end CascadeGen9.BookI.Accounts
