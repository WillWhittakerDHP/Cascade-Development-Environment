import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Coarse

/-!
# Book I · Two orders of record qualification and distinction change (1March08)

STATUS: 1March08 Steward construction, proposed, **not seated**, not self-accepted. Additive: no earlier
declaration is changed. Placed in Book I because every statement uses only Book I and pinned concepts
(families of accounts, record qualifications, the inherited four statuses, a relation between account
types). Book II `OrderUse` consumes it.

## Question

Two choices of distinctions `d` and `e` have **separate account types** `A` and `E`. A warranted
correspondence `R : A → E → Prop` relates some `d`-accounts to some `e`-accounts; it may be partial on
either side, one-to-many and many-to-one, and no reverse map is assumed. A beginning family `F` lives on
`A`. One observation record has a `d`-reading `q : A → Prop` and, where meaningful, an `e`-reading
`q' : E → Prop`. Compare

* **order A** (`orderA`): qualify `F` by `q` at `d`, then take corresponding `e`-accounts:
  `R[F ⊓ q]`;
* **order B** (`orderB`): take corresponding `e`-accounts first, then qualify there: `R[F] ⊓ q'`.

## Four different operations, kept apart

* *Restricting possibilities by a record* at fixed distinctions: `Records.qualify` (never adds an
  account).
* *Changing the account's substantive assertion* (a corrected reading of the same token at the same
  distinctions): `Revision.reinterpret_*` (non-monotone). Not used here.
* *Changing distinctions*: the image `img R F` along a relation between different account types.
* *Losing information in re-expression*: going `d → e → d` along `R` and its converse need not return
  `F` even with no record at all (`Examples.roundtrip_adds`).

## Results (stated hypotheses only; each condition is separately necessary where a countermodel is given)

1. **Exact containments.** `orderA ≤ orderB` iff the record is *forward sound* on `F`
   (`ForwardSound`: a `d`-survivor's correspondents pass `q'`) — `orderA_le_iff`. `orderB ≤ orderA` iff
   *survivor coverage* holds (`SurvivorCovered`: every `e`-account in `R[F]` that passes `q'` has at least
   one corresponding `d`-account in `F` that passes `q`) — `orderB_le_iff`. Equality iff both
   (`orders_eq_iff`). Survivor coverage quantifies over the beginning family; it is not a property of
   `R`, `q` and `q'` alone.
2. **Uniform commutation.** The two orders agree for **every** beginning family exactly when the two
   readings agree on every related pair (`PairAgree`) — `orders_eq_forall_iff`. So uniform commutation
   forces `q` to be constant across all `d`-accounts related to one `e`-account.
3. **Fiat readings explain nothing.** For each single `F`, the family-chosen reading `q' := orderA R F q`
   makes the orders agree (`fiat_reading_agrees`), but it is chosen from the answer; a reading fixed
   independently of `F` can agree on one family and fail on another (`Examples.agree_here_fail_there`).
4. **"The record corresponds" has two readings, and each fails in its own direction.**
   * The *image reading* of a `d`-record at `e` (`imageReading R q`: some corresponding `d`-account
     passes) is always forward sound (`imageReading_forwardSound`); it commutes for every family exactly
     when `q` is *saturated* along `R` — accounts sharing a correspondent agree on `q`
     (`imageReading_pairAgree_iff`), in particular whenever each `e`-account has at most one
     `d`-correspondent. It fails when the direction of travel **merges** accounts: order B keeps
     `e`-accounts whose `F`-correspondents all fail the record (`image_reading_fails_functional`, which
     is Book I `Grain.Examples.image_inter_strict`; relational: `Examples.equal_families_source_differs`
     shows the equality case).
   * The *lift reading* of an `e`-record back to `d` (`liftReading R q'`: some correspondent passes)
     always satisfies survivor coverage, so order B ⊆ order A (`orderB_le_orderA_lift`); the orders are
     equal exactly when forward soundness also holds (`orders_eq_lift_iff`). It fails when the direction
     of travel **refines** an account into correspondents that disagree on the record
     (`Examples.lift_reading_fails`).
   * A commuting `d`-reading of a fixed `e`-record exists for every family iff the record is constant on
     the correspondents of each `d`-account (`exists_dReading_iff`); a commuting `e`-reading of a fixed
     `d`-record exists iff `q` is saturated (`exists_eReading_iff`). When neither holds the record has no
     commuting reading on the other side at all; this is a loss of expressibility, not a choice of order.
   * The *universal reading* (`univReading`: every correspondent passes) gives survivor coverage, not
     forward soundness (`univReading_survivorCovered`, `Examples.univ_reading_not_forward`).
5. **Functional special cases are the existing results.** For the graph of a function `π`,
   `img = π ''` (`img_graph`); descent on `F` (`Grain.Descends` with a fixed coarse reading) gives
   equality of the orders (`orders_eq_of_descends`); uniform commutation is descent on every account
   (`pairAgree_graph_iff`). `Coarse.pushF` **is** `img` along the push relation (`pushF_eq_img`), so
   `pushF_qualify_comm` is the coarse-attribution instance. These do not cover a one-to-many or partial
   relation; the general statements above do.
6. **Verdicts.** Under forward soundness alone: possible and mixed pass from order A to order B;
   necessary and excluded pass from order B to order A provided order A's family is inhabited;
   inconsistency passes from B to A (`verdicts_of_forwardSound`). Possible, mixed, necessary and excluded
   do not pass the other way without survivor coverage: necessary in A while mixed in B with forward
   soundness holding (`Examples.necessary_A_mixed_B`), and inconsistent in A while necessary in B
   (`Examples.inconsistent_A_necessary_B`). Without forward soundness (survivor coverage holding) the
   verdicts can reverse the other way: mixed in A, necessary in B (`Examples.mixed_A_necessary_B`).
7. **Transport of a query across `R` with no record.** A pointwise one-way implication on related pairs
   carries *possible* forward given a related witness pair (`possible_img_iff`, `possible_forward`) and
   *necessary* forward given an inhabited image (`entailed_forward`). Necessary backward needs, separately,
   the converse implication **and** that every `F`-account has a correspondent (`TotalOn`;
   `entailed_backward`; inhabitation of `F` then follows from the image). Without totality an `F`-account with no correspondent escapes
   (`Examples.untotal_escapes`); without an inhabited image a necessary answer becomes inconsistent, not
   necessary (`Examples.image_empty`).
8. **Witnesses** (`WitA`, `WitB`: pairs of a `d`-source and an `e`-account). *Possible* in each order is
   inhabitation of its witness set (`possibleA_iff_wit`, `possibleB_iff_wit`); forward soundness gives
   `WitA ⊆ WitB` (`witA_sub_witB`). **Equality of the two families does not transport the source
   witness**: in `Examples.equal_families_source_differs` the families are equal and one witness pair of
   order B has a source that fails the record. At a named bearer the same model gives the same coarse
   verdict "possibly borne by `W`" in both orders while the fine bearer behind it differs
   (`Examples.same_verdict_different_bearer`). The bearer merge is explicit (`Examples.memW`, with
   `Examples.bearer_respect` on related pairs); `m₃` has no coarse bearer.
9. **One coarse account, two fine correspondents.** A coarse common witness (one whole bears the
   occurrence in every account) corresponds to fine accounts that each have a bearer while no fine bearer
   serves all of them (`Examples.coarse_common_fine_dependent`): `∀ account ∃ bearer` is not
   `∃ bearer ∀ account`.
10. **Inapplicability.** A fine query that names a bearer is *inapplicable* in an account that represents
    no bearer. `AppEntailed` (necessary among the applicable accounts, with at least one) is kept apart
    from the inherited `Entailed`, with `AppExcluded` beside it. Reporting convention (prose, not
    enforced in Lean): a verdict report also states the applicability profile (`Entailed G app`, or mixed
    applicability). Reading the inapplicable account as
    "no" changes a necessary verdict to mixed (`Examples.inapplicable_not_no`).
11. **Dual direction.** Every statement applies to the converse relation `conv R` from a family on `E`;
    no reverse function is assumed. Going `d → e → d` contains `F ⊓ dom R` (`le_roundtrip`), returns `F`
    exactly under totality on `F` and closure of `F` under shared correspondents (`roundtrip_eq_iff`), and
    can add accounts (`Examples.roundtrip_adds`). A `d`-account with no correspondent is not reached from
    `e` (`Examples.coarse_partial`).
12. **Uniform one-way forms.** `(∀ F, orderA ≤ orderB)` iff `q` implies `q'` on related pairs
    (`orderA_le_forall_iff`); `(∀ F, orderB ≤ orderA)` iff `q'` implies `q` on related pairs
    (`orderB_le_forall_iff`).

What is **not** claimed: that any physical record has a warranted `e`-reading; that survivor coverage
holds in a house; any temporal change (records here are fixed; time is outside scope). The relation `R`
and the readings `q`, `q'` are premises of every use.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Orders

open Cascade.QuestionStatus CascadeGen9.BookI.Records

universe u v w

section General

variable {A : Type u} {E : Type v}

/-! ## §1 Image along a relation and the two orders -/

/-- The `e`-accounts corresponding to some account of the family. -/
def img (R : A → E → Prop) (F : A → Prop) : E → Prop := fun t => ∃ s, F s ∧ R s t

/-- **Order A**: qualify at `d`, then correspond. -/
def orderA (R : A → E → Prop) (F : A → Prop) (q : Qualification A) : E → Prop :=
  img R (qualify F q)

/-- **Order B**: correspond, then qualify at `e`. -/
def orderB (R : A → E → Prop) (F : A → Prop) (q' : Qualification E) : E → Prop :=
  qualify (img R F) q'

/-- Forward soundness of the `e`-reading on `F`: a related `e`-account of a `d`-survivor passes `q'`. -/
def ForwardSound (R : A → E → Prop) (F : A → Prop) (q : Qualification A) (q' : Qualification E) :
    Prop :=
  ∀ s t, F s → R s t → q s → q' t

/-- Survivor coverage: an `e`-account of `R[F]` passing `q'` has some `F`-correspondent passing `q`. -/
def SurvivorCovered (R : A → E → Prop) (F : A → Prop) (q : Qualification A) (q' : Qualification E) :
    Prop :=
  ∀ t, (∃ s, F s ∧ R s t) → q' t → ∃ s, F s ∧ q s ∧ R s t

/-- The two readings agree on every related pair. -/
def PairAgree (R : A → E → Prop) (q : Qualification A) (q' : Qualification E) : Prop :=
  ∀ s t, R s t → (q s ↔ q' t)

/-- The image reading of a record: an `e`-account passes when some corresponding `d`-account does. -/
def imageReading (R : A → E → Prop) (q : Qualification A) : Qualification E := img R q

/-- Every `F`-account has at least one correspondent. -/
def TotalOn (R : A → E → Prop) (F : A → Prop) : Prop := ∀ s, F s → ∃ t, R s t

/-- The converse relation (the dual direction; not a reverse map). -/
def conv (R : A → E → Prop) : E → A → Prop := fun t s => R s t

/-! ## §2 Exact containments -/

/-- Order A never leaves the plain image. -/
theorem orderA_le_img (R : A → E → Prop) (F : A → Prop) (q : Qualification A) :
    orderA R F q ≤ img R F :=
  fun _ ⟨s, hs, h⟩ => ⟨s, hs.1, h⟩

/-- **Order A is inside order B exactly under forward soundness.** -/
theorem orderA_le_iff {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} : orderA R F q ≤ orderB R F q' ↔ ForwardSound R F q q' := by
  constructor
  · intro h s t hs hR hq
    exact (h t ⟨s, ⟨hs, hq⟩, hR⟩).2
  · rintro h t ⟨s, ⟨hs, hq⟩, hR⟩
    exact ⟨⟨s, hs, hR⟩, h s t hs hR hq⟩

/-- **Order B is inside order A exactly under survivor coverage.** -/
theorem orderB_le_iff {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} : orderB R F q' ≤ orderA R F q ↔ SurvivorCovered R F q q' := by
  constructor
  · intro h t hi hq'
    obtain ⟨s, ⟨hs, hq⟩, hR⟩ := h t ⟨hi, hq'⟩
    exact ⟨s, hs, hq, hR⟩
  · rintro h t ⟨hi, hq'⟩
    obtain ⟨s, hs, hq, hR⟩ := h t hi hq'
    exact ⟨s, ⟨hs, hq⟩, hR⟩

/-- **The two orders give the same family exactly under forward soundness and survivor coverage.** -/
theorem orders_eq_iff {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} :
    orderA R F q = orderB R F q' ↔ ForwardSound R F q q' ∧ SurvivorCovered R F q q' := by
  rw [← orderA_le_iff, ← orderB_le_iff]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ => le_antisymm h₁ h₂⟩

/-- Pair agreement gives both conditions for every family. -/
theorem orders_eq_of_pairAgree {R : A → E → Prop} {q : Qualification A} {q' : Qualification E}
    (h : PairAgree R q q') (F : A → Prop) : orderA R F q = orderB R F q' := by
  refine orders_eq_iff.2 ⟨fun s t _ hR hq => (h s t hR).1 hq, ?_⟩
  rintro t ⟨s, hs, hR⟩ hq'
  exact ⟨s, hs, (h s t hR).2 hq', hR⟩

/-- **Uniform commutation is exactly pair agreement.** The orders agree for every beginning family iff
the two readings agree on every related pair. (The `→` direction tests singleton families.) -/
theorem orders_eq_forall_iff {R : A → E → Prop} {q : Qualification A} {q' : Qualification E} :
    (∀ F : A → Prop, orderA R F q = orderB R F q') ↔ PairAgree R q q' := by
  refine ⟨fun h s t hR => ?_, fun h F => orders_eq_of_pairAgree h F⟩
  have e := orders_eq_iff.1 (h (fun x => x = s))
  constructor
  · exact fun hq => e.1 s t rfl hR hq
  · intro hq'
    obtain ⟨s', hs', hq, -⟩ := e.2 t ⟨s, rfl, hR⟩ hq'
    subst hs'; exact hq

/-- **A family-chosen reading always agrees, by construction.** The reading `orderA R F q` is defined
from the answer; it is recorded here so that an audit can reject it as a warrant. -/
theorem fiat_reading_agrees (R : A → E → Prop) (F : A → Prop) (q : Qualification A) :
    orderA R F q = orderB R F (orderA R F q) := by
  funext t
  apply propext
  exact ⟨fun h => ⟨orderA_le_img R F q t h, h⟩, fun h => h.2⟩

/-- The image reading is always forward sound. -/
theorem imageReading_forwardSound (R : A → E → Prop) (F : A → Prop) (q : Qualification A) :
    ForwardSound R F q (imageReading R q) :=
  fun s _ _ hR hq => ⟨s, hq, hR⟩

/-- Under the image reading, survivor coverage is equivalent to the order-B family being inside
order A; the obstruction is an `e`-account whose record-passing correspondents lie outside `F`. -/
theorem imageReading_orders_eq_iff {R : A → E → Prop} {F : A → Prop} {q : Qualification A} :
    orderA R F q = orderB R F (imageReading R q) ↔ SurvivorCovered R F q (imageReading R q) := by
  rw [orders_eq_iff]
  exact ⟨fun h => h.2, fun h => ⟨imageReading_forwardSound R F q, h⟩⟩

/-- **When the image reading commutes for every family: saturation.** -/
theorem imageReading_pairAgree_iff {R : A → E → Prop} {q : Qualification A} :
    PairAgree R q (imageReading R q) ↔ ∀ s s' t, R s t → R s' t → q s' → q s := by
  constructor
  · intro h s s' t hR hR' hq'
    exact (h s t hR).2 ⟨s', hq', hR'⟩
  · intro h s t hR
    exact ⟨fun hq => ⟨s, hq, hR⟩, fun ⟨s', hq', hR'⟩ => h s s' t hR hR' hq'⟩

/-- The lift reading of an `e`-record at `d`: some correspondent passes. -/
def liftReading (R : A → E → Prop) (q' : Qualification E) : Qualification A :=
  fun s => ∃ t, R s t ∧ q' t

/-- The universal reading of a `d`-record at `e`: every correspondent passes. -/
def univReading (R : A → E → Prop) (q : Qualification A) : Qualification E :=
  fun t => ∀ s, R s t → q s

/-- **The lift reading always gives survivor coverage**, so order B is inside order A. -/
theorem orderB_le_orderA_lift (R : A → E → Prop) (F : A → Prop) (q' : Qualification E) :
    orderB R F q' ≤ orderA R F (liftReading R q') :=
  orderB_le_iff.2 fun t ⟨s, hs, hR⟩ hq' => ⟨s, hs, ⟨t, hR, hq'⟩, hR⟩

/-- **The lift reading commutes on `F` exactly under forward soundness.** -/
theorem orders_eq_lift_iff {R : A → E → Prop} {F : A → Prop} {q' : Qualification E} :
    orderA R F (liftReading R q') = orderB R F q' ↔ ForwardSound R F (liftReading R q') q' := by
  rw [orders_eq_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, orderB_le_iff.1 (orderB_le_orderA_lift R F q')⟩⟩

/-- The universal reading gives survivor coverage on every family. -/
theorem univReading_survivorCovered (R : A → E → Prop) (F : A → Prop) (q : Qualification A) :
    SurvivorCovered R F q (univReading R q) :=
  fun _ ⟨s, hs, hR⟩ hq' => ⟨s, hs, hq' s hR, hR⟩

/-- **Uniform forward containment** is the one-way pair implication. -/
theorem orderA_le_forall_iff {R : A → E → Prop} {q : Qualification A} {q' : Qualification E} :
    (∀ F : A → Prop, orderA R F q ≤ orderB R F q') ↔ ∀ s t, R s t → q s → q' t :=
  ⟨fun h s t hR hq => orderA_le_iff.1 (h (fun x => x = s)) s t rfl hR hq,
    fun h _ => orderA_le_iff.2 fun s t _ hR hq => h s t hR hq⟩

/-- **Uniform backward containment** is the converse one-way pair implication. -/
theorem orderB_le_forall_iff {R : A → E → Prop} {q : Qualification A} {q' : Qualification E} :
    (∀ F : A → Prop, orderB R F q' ≤ orderA R F q) ↔ ∀ s t, R s t → q' t → q s := by
  constructor
  · intro h s t hR hq'
    obtain ⟨s', hs', hq, -⟩ := orderB_le_iff.1 (h (fun x => x = s)) t ⟨s, rfl, hR⟩ hq'
    subst hs'
    exact hq
  · exact fun h F => orderB_le_iff.2 fun t ⟨s, hs, hR⟩ hq' => ⟨s, hs, h s t hR hq', hR⟩

/-- **A commuting `e`-reading of a fixed `d`-record exists iff the record is saturated along `R`.** -/
theorem exists_eReading_iff {R : A → E → Prop} {q : Qualification A} :
    (∃ q' : Qualification E, ∀ F : A → Prop, orderA R F q = orderB R F q') ↔
      ∀ s s' t, R s t → R s' t → (q s ↔ q s') := by
  constructor
  · rintro ⟨q', h⟩ s s' t hR hR'
    have hp := orders_eq_forall_iff.1 h
    exact (hp s t hR).trans (hp s' t hR').symm
  · intro h
    refine ⟨imageReading R q, orders_eq_forall_iff.2 (imageReading_pairAgree_iff.2 ?_)⟩
    exact fun s s' t hR hR' hq' => (h s s' t hR hR').2 hq'

/-- **A commuting `d`-reading of a fixed `e`-record exists iff the record is constant on the
correspondents of each `d`-account.** -/
theorem exists_dReading_iff {R : A → E → Prop} {q' : Qualification E} :
    (∃ q : Qualification A, ∀ F : A → Prop, orderA R F q = orderB R F q') ↔
      ∀ s t t', R s t → R s t' → (q' t ↔ q' t') := by
  constructor
  · rintro ⟨q, h⟩ s t t' hR hR'
    have hp := orders_eq_forall_iff.1 h
    exact (hp s t hR).symm.trans (hp s t' hR')
  · intro h
    refine ⟨liftReading R q', orders_eq_forall_iff.2 fun s t hR => ?_⟩
    exact ⟨fun ⟨t', hR', hq'⟩ => (h s t' t hR' hR).1 hq', fun hq' => ⟨t, hR, hq'⟩⟩

/-! ## §3 Verdicts under forward soundness -/

/-- A subfamily's mixed answers are mixed answers of the larger family. -/
theorem mixed_mono {σ : Type w} {G H φ : σ → Prop} (hle : G ≤ H) (h : MixedAnswers G φ) :
    MixedAnswers H φ :=
  ⟨let ⟨s, hs, hp⟩ := h.1; ⟨s, hle s hs, hp⟩, let ⟨s, hs, hp⟩ := h.2; ⟨s, hle s hs, hp⟩⟩

/-- **What passes between the orders under forward soundness alone.** Possible and mixed pass from A
to B; necessary and excluded pass from B to A when A is inhabited; inconsistency passes from B to A. -/
theorem verdicts_of_forwardSound {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} (h : ForwardSound R F q q') (φ : E → Prop) :
    (Grain.Possible (orderA R F q) φ → Grain.Possible (orderB R F q') φ) ∧
    (MixedAnswers (orderA R F q) φ → MixedAnswers (orderB R F q') φ) ∧
    ((∃ t, orderA R F q t) → Entailed (orderB R F q') φ → Entailed (orderA R F q) φ) ∧
    ((∃ t, orderA R F q t) → Excluded (orderB R F q') φ → Excluded (orderA R F q) φ) ∧
    (Inconsistent (orderB R F q') → Inconsistent (orderA R F q)) := by
  have hle := orderA_le_iff.2 h
  refine ⟨fun ⟨t, ht, hp⟩ => ⟨t, hle t ht, hp⟩, mixed_mono hle, fun hne hE => ?_, fun hne hX => ?_,
    fun hB ⟨t, ht⟩ => hB ⟨t, hle t ht⟩⟩
  · exact entailed_restrict hle hne hE
  · exact ⟨hne, fun t ht => hX.2 t (hle t ht)⟩

/-! ## §4 Transport of a query across the relation (no record) -/

theorem possible_img_iff {R : A → E → Prop} {F : A → Prop} {φ' : E → Prop} :
    Grain.Possible (img R F) φ' ↔ ∃ s t, F s ∧ R s t ∧ φ' t :=
  ⟨fun ⟨t, ⟨s, hs, hR⟩, hp⟩ => ⟨s, t, hs, hR, hp⟩, fun ⟨s, t, hs, hR, hp⟩ => ⟨t, ⟨s, hs, hR⟩, hp⟩⟩

/-- **Possible, forward.** A one-way implication on related pairs and a related witness pair. -/
theorem possible_forward {R : A → E → Prop} {F : A → Prop} {φ : A → Prop} {φ' : E → Prop}
    (himp : ∀ s t, R s t → φ s → φ' t) {s : A} {t : E} (hs : F s) (hφ : φ s) (hR : R s t) :
    Grain.Possible (img R F) φ' :=
  ⟨t, ⟨s, hs, hR⟩, himp s t hR hφ⟩

/-- **Necessary, forward.** A one-way implication on related pairs and an inhabited image. -/
theorem entailed_forward {R : A → E → Prop} {F : A → Prop} {φ : A → Prop} {φ' : E → Prop}
    (himp : ∀ s t, R s t → φ s → φ' t) (hne : ∃ t, img R F t) (h : Entailed F φ) :
    Entailed (img R F) φ' :=
  ⟨hne, fun _ ⟨s, hs, hR⟩ => himp s _ hR (h.2 s hs)⟩

/-- **Necessary, backward.** Needs the converse implication on related pairs *and* totality on `F`. -/
theorem entailed_backward {R : A → E → Prop} {F : A → Prop} {φ : A → Prop} {φ' : E → Prop}
    (himp : ∀ s t, R s t → φ' t → φ s) (htot : TotalOn R F)
    (h : Entailed (img R F) φ') : Entailed F φ :=
  ⟨let ⟨_, s, hs, _⟩ := h.1; ⟨s, hs⟩, fun s hs => let ⟨t, hR⟩ := htot s hs; himp s t hR (h.2 t ⟨s, hs, hR⟩)⟩

/-! ## §5 Witnesses -/

/-- Witness pairs of order A for `φ'`: a `d`-source surviving the record, and its `e`-correspondent. -/
def WitA (R : A → E → Prop) (F : A → Prop) (q : Qualification A) (φ' : E → Prop) : Set (A × E) :=
  {p | F p.1 ∧ q p.1 ∧ R p.1 p.2 ∧ φ' p.2}

/-- Witness pairs of order B for `φ'`: a `d`-source in `F` and its correspondent passing `q'`. -/
def WitB (R : A → E → Prop) (F : A → Prop) (q' : Qualification E) (φ' : E → Prop) : Set (A × E) :=
  {p | F p.1 ∧ R p.1 p.2 ∧ q' p.2 ∧ φ' p.2}

theorem possibleA_iff_wit {R : A → E → Prop} {F : A → Prop} {q : Qualification A} {φ' : E → Prop} :
    Grain.Possible (orderA R F q) φ' ↔ (WitA R F q φ').Nonempty :=
  ⟨fun ⟨t, ⟨s, ⟨hs, hq⟩, hR⟩, hp⟩ => ⟨(s, t), hs, hq, hR, hp⟩,
   fun ⟨⟨s, t⟩, hs, hq, hR, hp⟩ => ⟨t, ⟨s, ⟨hs, hq⟩, hR⟩, hp⟩⟩

theorem possibleB_iff_wit {R : A → E → Prop} {F : A → Prop} {q' : Qualification E} {φ' : E → Prop} :
    Grain.Possible (orderB R F q') φ' ↔ (WitB R F q' φ').Nonempty :=
  ⟨fun ⟨t, ⟨⟨s, hs, hR⟩, hq'⟩, hp⟩ => ⟨(s, t), hs, hR, hq', hp⟩,
   fun ⟨⟨s, t⟩, hs, hR, hq', hp⟩ => ⟨t, ⟨⟨s, hs, hR⟩, hq'⟩, hp⟩⟩

/-- Forward soundness puts every order-A witness pair among the order-B witness pairs. -/
theorem witA_sub_witB {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} (h : ForwardSound R F q q') (φ' : E → Prop) :
    WitA R F q φ' ⊆ WitB R F q' φ' :=
  fun ⟨s, t⟩ ⟨hs, hq, hR, hp⟩ => ⟨hs, hR, h s t hs hR hq, hp⟩

/-- Survivor coverage recovers, for each order-B witness *account*, some order-A witness with the same
account; the source may be a different `d`-account. -/
theorem account_of_witB {R : A → E → Prop} {F : A → Prop} {q : Qualification A}
    {q' : Qualification E} (h : SurvivorCovered R F q q') {φ' : E → Prop} {p : A × E}
    (hp : p ∈ WitB R F q' φ') : ∃ s, (s, p.2) ∈ WitA R F q φ' :=
  let ⟨s, hs, hq, hR⟩ := h p.2 ⟨p.1, hp.1, hp.2.1⟩ hp.2.2.1
  ⟨s, hs, hq, hR, hp.2.2.2⟩

/-! ## §6 Inapplicability -/

/-- Necessary among the accounts where the query applies, with at least one such account. -/
def AppEntailed {σ : Type w} (G app φ : σ → Prop) : Prop := Entailed (G ⊓ app) φ

/-- Excluded among the accounts where the query applies, with at least one such account. A report of
either verdict also states the applicability profile of `G` (`Entailed G app` or not). -/
def AppExcluded {σ : Type w} (G app φ : σ → Prop) : Prop := Excluded (G ⊓ app) φ

/-! ## §7 The dual direction and round trips -/

/-- Going `d → e → d` contains every `F`-account that has a correspondent. -/
theorem le_roundtrip (R : A → E → Prop) (F : A → Prop) :
    (F ⊓ fun s => ∃ t, R s t) ≤ img (conv R) (img R F) :=
  fun s ⟨hs, t, hR⟩ => ⟨t, ⟨s, hs, hR⟩, hR⟩

/-- **The round trip returns the family exactly** under totality on `F` and closure of `F` under shared
correspondents. -/
theorem roundtrip_eq_iff (R : A → E → Prop) (F : A → Prop) :
    img (conv R) (img R F) = F ↔ TotalOn R F ∧ ∀ s s' t, F s → R s t → R s' t → F s' := by
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s s' t hs hR hR' => ?_⟩
    · rw [← h] at hs
      obtain ⟨t, -, hR⟩ := hs
      exact ⟨t, hR⟩
    · rw [← h]; exact ⟨t, ⟨s, hs, hR⟩, hR'⟩
  · rintro ⟨htot, hcl⟩
    funext s; apply propext
    refine ⟨fun ⟨t, ⟨s₀, hs₀, hR₀⟩, hR⟩ => hcl s₀ s t hs₀ hR₀ hR, fun hs => ?_⟩
    obtain ⟨t, hR⟩ := htot s hs
    exact ⟨t, ⟨s, hs, hR⟩, hR⟩

end General

/-! ## §8 Functional special cases: the existing Book I results -/

section Functional

variable {X : Type u} {Y : Type v}

/-- The graph of a function as a correspondence. -/
def graph (π : X → Y) : X → Y → Prop := fun x y => π x = y

/-- Along a function, the image is the set image. -/
theorem img_graph (π : X → Y) (F : X → Prop) : img (graph π) F = π '' F := by
  funext y; apply propext; exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

/-- **Uniform commutation along a function is descent on every account.** -/
theorem pairAgree_graph_iff {π : X → Y} {q : Qualification X} {Q : Qualification Y} :
    PairAgree (graph π) q Q ↔ ∀ x, (q x ↔ Q (π x)) :=
  ⟨fun h x => h x _ rfl, fun h x _ e => e ▸ h x⟩

/-- **Descent on the family gives equality of the two orders** (the functional case of
`orders_eq_iff`, with the body of `Grain.Descends` for a fixed coarse reading `Q`). The same hypothesis also
transports every inherited status of `q` on `F` to `Q` on `π '' F` (`Grain.status_of_descends`). -/
theorem orders_eq_of_descends {π : X → Y} {F : X → Prop} {q : Qualification X} {Q : Qualification Y}
    (hQ : ∀ x, F x → (q x ↔ Q (π x))) : orderA (graph π) F q = orderB (graph π) F Q := by
  refine orders_eq_iff.2 ⟨fun x y hx he hq => he ▸ (hQ x hx).1 hq, ?_⟩
  rintro y ⟨x, hx, rfl⟩ hy
  exact ⟨x, hx, (hQ x hx).2 hy, rfl⟩

/-- **The image reading fails already for a function** — Book I `Grain.Examples.image_inter_strict`:
two components with one roof, `F = {true}`, record reading `q = {false}`. Order B keeps the roof; order A
is empty. -/
theorem image_reading_fails_functional :
    ¬ (orderB (graph (fun _ : Bool => ())) (fun b => b = true) (imageReading (graph fun _ => ())
        (fun b => b = false)) ≤ orderA (graph (fun _ : Bool => ())) (fun b => b = true)
        (fun b => b = false)) := by
  intro h
  apply Grain.Examples.image_inter_strict
  rintro u ⟨⟨x, hx, -⟩, ⟨x', hx', -⟩⟩
  have hB : orderB (graph fun _ : Bool => ()) (fun b => b = true)
      (imageReading (graph fun _ => ()) (fun b => b = false)) u :=
    ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩
  obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := h u hB
  exact ⟨z, ⟨hz1, hz2⟩, rfl⟩

end Functional

/-! ## §9 `Coarse.pushF` is the image along the push relation -/

section CoarseInstance

open CascadeGen9.BookI.Attribution

variable {S : AttributionSetting} {K : Type}

/-- The push relation of a grain function on possibilities. -/
def pushRel (π : S.Cand → K) : Possibility S → Possibility (Coarse.coarsen S π) → Prop :=
  fun ω ω' => Coarse.Possibility.push π ω = ω'

/-- `Coarse.pushF` is exactly `img` along the push relation. -/
theorem pushF_eq_img (π : S.Cand → K) (F : Family S) : Coarse.pushF π F = img (pushRel π) F := rfl

/-- **Coarse-attribution instance.** A fine record whose reading descends through the push on `F`
qualifies in either order with the same coarse family. -/
theorem pushF_qualify_comm {π : S.Cand → K} {F : Family S} {q : Qualification (Possibility S)}
    {Q : Qualification (Possibility (Coarse.coarsen S π))}
    (hQ : ∀ ω, F ω → (q ω ↔ Q (Coarse.Possibility.push π ω))) :
    Coarse.pushF π (qualify F q) = qualify (Coarse.pushF π F) Q := by
  have : orderA (pushRel π) F q = orderB (pushRel π) F Q := by
    refine orders_eq_iff.2 ⟨fun ω ω' hω he hq => he ▸ (hQ ω hω).1 hq, ?_⟩
    rintro ω' ⟨ω, hω, rfl⟩ hy
    exact ⟨ω, hω, (hQ ω hω).2 hy, rfl⟩
  exact this

end CoarseInstance

/-! ## §10 Separating models -/

namespace Examples

/-- Fine accounts of one whole with two named members: in `f₁` member `m₁` bears the occurrence, in `f₂`
member `m₂` does, in `f₃` no member is represented as bearer, in `f₄` a third bearer `m₃` that the coarse
description does not name bears it. -/
inductive Fa | f₁ | f₂ | f₃ | f₄
  deriving DecidableEq

/-- Coarse accounts: in `c₁` the whole `W` bears the occurrence, in `c₂` nothing is represented as bearer,
in `c₃` the whole bears it and the fine distinctions are not available (no fine correspondent). -/
inductive Ca | c₁ | c₂ | c₃
  deriving DecidableEq

inductive Mem | m₁ | m₂ | m₃
  deriving DecidableEq

inductive Wh | W
  deriving DecidableEq

/-- Fine bearer of the occurrence, where represented. -/
def subjF : Fa → Option Mem
  | .f₁ => some .m₁ | .f₂ => some .m₂ | .f₃ => none | .f₄ => some .m₃

/-- Coarse bearer of the occurrence, where represented. -/
def subjC : Ca → Option Wh
  | .c₁ => some .W | .c₂ => none | .c₃ => some .W

/-- The explicit bearer correspondence: `m₁, m₂` merge into the whole `W`; `m₃` has no coarse bearer. -/
def memW : Mem → Option Wh
  | .m₁ => some .W | .m₂ => some .W | .m₃ => none

/-- The correspondence, fine to coarse: `f₁, f₂ ↦ c₁` (merge), `f₃ ↦ c₂`; `f₄` and `c₃` have no
correspondent (partial on both sides). Read from coarse to fine (`conv`), `c₁` has two fine
correspondents (one-to-many). -/
def Rb : Fa → Ca → Bool
  | .f₁, .c₁ => true | .f₂, .c₁ => true | .f₃, .c₂ => true | _, _ => false

def R : Fa → Ca → Prop := fun s t => Rb s t = true

theorem R_iff {s : Fa} {t : Ca} :
    R s t ↔ (s = .f₁ ∧ t = .c₁) ∨ (s = .f₂ ∧ t = .c₁) ∨ (s = .f₃ ∧ t = .c₂) := by
  cases s <;> cases t <;> simp [R, Rb]

/-- **Related pairs respect the bearer correspondence.** -/
theorem bearer_respect : ∀ s t, R s t → subjC t = (subjF s).bind memW := by
  intro s t hR
  rcases R_iff.1 hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The fine reading of one observation record: it rules out member `m₂` as bearer. -/
def qF : Qualification Fa := fun s => s ≠ .f₂

/-- The fine family without the account the coarse description cannot express. -/
def F₁₂₃ : Fa → Prop := fun s => s ≠ .f₄

/-- The coarse query "borne by the whole `W`". -/
def byW : Ca → Prop := fun t => subjC t = some .W

/-- **Same family under both orders (image reading), yet a source witness that fails the record.**
From the fine family `{f₁, f₂, f₃}` to the coarse description: order A and order B give the same coarse
family `{c₁, c₂}`, and the order-B witness pair `(f₂, c₁)` for "borne by `W`" has a source excluded by
the record. -/
theorem equal_families_source_differs :
    orderA R F₁₂₃ qF = orderB R F₁₂₃ (imageReading R qF) ∧
      (Fa.f₂, Ca.c₁) ∈ WitB R F₁₂₃ (imageReading R qF) byW ∧
      (Fa.f₂, Ca.c₁) ∉ WitA R F₁₂₃ qF byW := by
  refine ⟨imageReading_orders_eq_iff.2 ?_, ⟨(by decide : Fa.f₂ ≠ Fa.f₄), rfl,
    ⟨.f₁, (by decide : Fa.f₁ ≠ Fa.f₂), rfl⟩, rfl⟩, fun h => h.2.1 rfl⟩
  rintro t ⟨s, -, hR⟩ -
  rcases R_iff.1 hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨.f₁, (by decide : Fa.f₁ ≠ Fa.f₄), (by decide : Fa.f₁ ≠ Fa.f₂), rfl⟩
  · exact ⟨.f₁, (by decide : Fa.f₁ ≠ Fa.f₄), (by decide : Fa.f₁ ≠ Fa.f₂), rfl⟩
  · exact ⟨.f₃, (by decide : Fa.f₃ ≠ Fa.f₄), (by decide : Fa.f₃ ≠ Fa.f₂), rfl⟩

/-- **Same coarse verdict, different fine bearer behind it.** In the previous model the coarse query
"possibly borne by `W`" holds under both orders; the fine bearers standing behind order-A witnesses are
only `m₁`, while order B also admits `m₂`, which the record excludes. -/
theorem same_verdict_different_bearer :
    Grain.Possible (orderA R F₁₂₃ qF) byW ∧ Grain.Possible (orderB R F₁₂₃ (imageReading R qF)) byW ∧
      (∀ p ∈ WitA R F₁₂₃ qF byW, subjF p.1 = some .m₁) ∧
      ∃ p ∈ WitB R F₁₂₃ (imageReading R qF) byW, subjF p.1 = some .m₂ := by
  have hw := equal_families_source_differs.2.1
  refine ⟨⟨.c₁, ⟨.f₁, ⟨(by decide : Fa.f₁ ≠ Fa.f₄), (by decide : Fa.f₁ ≠ Fa.f₂)⟩, rfl⟩, rfl⟩,
    possibleB_iff_wit.2 ⟨_, hw⟩, ?_, ⟨_, hw, rfl⟩⟩
  rintro ⟨s, t⟩ ⟨-, hq, hR, hp⟩
  rcases R_iff.1 hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd rfl hq
  · simp [byW, subjC] at hp

/-- The coarse family `{c₁}`. -/
def G₁ : Ca → Prop := fun t => t = .c₁

/-- **The lift reading fails on a one-to-many relation (coarse to fine).** Starting from the coarse
family `{c₁}` and reading the fine record at the coarse description by its lift (`W` passes because one
fine correspondent passes): order A keeps both fine correspondents `f₁, f₂`; order B keeps only `f₁`. No
coarse reading commutes with refinement for every coarse family: `c₁` has a passing and a failing
correspondent (`exists_dReading_iff`). -/
theorem lift_reading_fails :
    orderA (conv R) G₁ (liftReading (conv R) qF) ≠ orderB (conv R) G₁ qF ∧
      ¬ ∃ p : Qualification Ca, ∀ G : Ca → Prop, orderA (conv R) G p = orderB (conv R) G qF := by
  refine ⟨fun h => ?_, fun hex => ?_⟩
  · have h1 : orderA (conv R) G₁ (liftReading (conv R) qF) .f₂ :=
      ⟨.c₁, ⟨rfl, ⟨.f₁, rfl, (by decide : Fa.f₁ ≠ Fa.f₂)⟩⟩, rfl⟩
    rw [h] at h1
    exact h1.2 rfl
  · have := (exists_dReading_iff.1 hex) .c₁ .f₁ .f₂ rfl rfl
    exact (this.1 (by decide : Fa.f₁ ≠ Fa.f₂)) rfl

/-- The fine query "borne by `m₁`". -/
def byM₁ : Fa → Prop := fun s => subjF s = some .m₁

/-- **Mixed after order A, necessary after order B (forward soundness fails, survivor coverage holds).**
In the last model, the fine query "borne by `m₁`" is mixed after order A and necessary after order B. -/
theorem mixed_A_necessary_B :
    MixedAnswers (orderA (conv R) G₁ (liftReading (conv R) qF)) byM₁ ∧
      Entailed (orderB (conv R) G₁ qF) byM₁ ∧
      ¬ ForwardSound (conv R) G₁ (liftReading (conv R) qF) qF ∧
      SurvivorCovered (conv R) G₁ (liftReading (conv R) qF) qF := by
  refine ⟨⟨⟨.f₁, ⟨.c₁, ⟨rfl, ⟨.f₁, rfl, (by decide : Fa.f₁ ≠ Fa.f₂)⟩⟩, rfl⟩, rfl⟩,
      ⟨.f₂, ⟨.c₁, ⟨rfl, ⟨.f₁, rfl, (by decide : Fa.f₁ ≠ Fa.f₂)⟩⟩, rfl⟩, by simp [byM₁, subjF]⟩⟩,
    ⟨⟨.f₁, ⟨.c₁, rfl, rfl⟩, (by decide : Fa.f₁ ≠ Fa.f₂)⟩, ?_⟩,
    fun h => h .c₁ .f₂ rfl rfl ⟨.f₁, rfl, (by decide : Fa.f₁ ≠ Fa.f₂)⟩ rfl,
    orderB_le_iff.1 (orderB_le_orderA_lift _ _ _)⟩
  rintro s ⟨⟨t, ht, hR⟩, hq⟩
  rcases R_iff.1 hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd rfl hq
  · exact absurd ht (by decide : Ca.c₂ ≠ Ca.c₁)

/-- **Necessary after order A, mixed after order B (forward soundness holds, survivor coverage fails).**
Fine family `{f₁, f₃}`, fine record "the account is `f₁`", coarse reading "every coarse account passes",
coarse query "borne by `W`". -/
theorem necessary_A_mixed_B :
    Entailed (orderA R (fun s => s = .f₁ ∨ s = .f₃) (fun s => s = .f₁)) byW ∧
      MixedAnswers (orderB R (fun s => s = .f₁ ∨ s = .f₃) (fun _ => True)) byW ∧
      ForwardSound R (fun s => s = .f₁ ∨ s = .f₃) (fun s => s = .f₁) (fun _ => True) ∧
      ¬ SurvivorCovered R (fun s => s = .f₁ ∨ s = .f₃) (fun s => s = .f₁) (fun _ => True) := by
  refine ⟨⟨⟨.c₁, .f₁, ⟨Or.inl rfl, rfl⟩, rfl⟩, ?_⟩,
    ⟨⟨.c₁, ⟨⟨.f₁, Or.inl rfl, rfl⟩, trivial⟩, rfl⟩, ⟨.c₂, ⟨⟨.f₃, Or.inr rfl, rfl⟩, trivial⟩,
      by simp [byW, subjC]⟩⟩, fun _ _ _ _ _ => trivial, fun h => ?_⟩
  · rintro t ⟨s, ⟨-, rfl⟩, hR⟩
    rcases R_iff.1 hR with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · obtain ⟨s, -, hs, hR⟩ := h .c₂ ⟨.f₃, Or.inr rfl, rfl⟩ trivial
    subst hs
    rcases R_iff.1 hR with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- **Inconsistent after one order, necessary after the other.** Fine family `{f₂}`, fine record `qF`
(rules out `f₂`), coarse reading "every coarse account passes". The reading is forward sound vacuously
(no fine survivor), and survivor coverage fails at `c₁`: order A is empty while order B is necessary for
"borne by `W`". -/
theorem inconsistent_A_necessary_B :
    Inconsistent (orderA R (fun s => s = .f₂) qF) ∧
      Entailed (orderB R (fun s => s = .f₂) (fun _ => True)) byW := by
  refine ⟨?_, ⟨⟨.c₁, ⟨.f₂, rfl, rfl⟩, trivial⟩, ?_⟩⟩
  · rintro ⟨t, s, ⟨hs, hq⟩, -⟩
    exact hq hs
  · rintro t ⟨⟨s, hs, hR⟩, -⟩
    subst hs
    rcases R_iff.1 hR with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)

/-- **A fixed reading can agree on one family and fail on another.** The coarse reading "`c₁` or `c₂`"
gives equal orders from `{f₁, f₃}` and different orders from `{f₂}`. -/
theorem agree_here_fail_there :
    orderA R (fun s => s = .f₁ ∨ s = .f₃) qF =
        orderB R (fun s => s = .f₁ ∨ s = .f₃) (fun t => t = .c₁ ∨ t = .c₂) ∧
      orderA R (fun s => s = .f₂) qF ≠ orderB R (fun s => s = .f₂) (fun t => t = .c₁ ∨ t = .c₂) := by
  refine ⟨orders_eq_iff.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · intro s t _ hR _
    rcases R_iff.1 hR with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro t ⟨s, hs, hR⟩ -
    rcases hs with rfl | rfl
    · exact ⟨.f₁, Or.inl rfl, (by decide : Fa.f₁ ≠ Fa.f₂), hR⟩
    · exact ⟨.f₃, Or.inr rfl, (by decide : Fa.f₃ ≠ Fa.f₂), hR⟩
  · have : orderB R (fun s => s = .f₂) (fun t => t = .c₁ ∨ t = .c₂) .c₁ :=
      ⟨⟨.f₂, rfl, rfl⟩, Or.inl rfl⟩
    rw [← h] at this
    obtain ⟨s, ⟨hs, hq⟩, -⟩ := this
    exact hq hs

/-- **Backward necessity needs totality.** Fine family `{f₃, f₄}`; the coarse image `{c₂}` is necessary
for "no represented bearer", the fine family is mixed because `f₄` has no coarse correspondent. -/
theorem untotal_escapes :
    Entailed (img R fun s => s = .f₃ ∨ s = .f₄) (fun t => subjC t = none) ∧
      MixedAnswers (fun s => s = .f₃ ∨ s = .f₄) (fun s => subjF s = none) ∧
      ¬ TotalOn R (fun s => s = .f₃ ∨ s = .f₄) := by
  refine ⟨⟨⟨.c₂, .f₃, Or.inl rfl, rfl⟩, ?_⟩,
    ⟨⟨.f₃, Or.inl rfl, rfl⟩, ⟨.f₄, Or.inr rfl, by simp [subjF]⟩⟩, fun h => ?_⟩
  · rintro t ⟨s, hs, hR⟩
    rcases R_iff.1 hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rcases hs with h | h <;> exact absurd h (by decide)
    · rcases hs with h | h <;> exact absurd h (by decide)
    · rfl
  · obtain ⟨t, hR⟩ := h .f₄ (Or.inr rfl)
    rcases R_iff.1 hR with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- **Forward necessity needs an inhabited image.** The fine family `{f₄}` is necessary for "borne by
`m₃`"; its coarse image is empty (inconsistent), not necessary for anything. -/
theorem image_empty :
    Entailed (fun s : Fa => s = .f₄) (fun s => subjF s = some .m₃) ∧
      Inconsistent (img R fun s => s = .f₄) := by
  refine ⟨⟨⟨.f₄, rfl⟩, fun s hs => by subst hs; rfl⟩, ?_⟩
  rintro ⟨t, s, hs, hR⟩
  subst hs
  rcases R_iff.1 hR with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- **Coarse common witness, fine account-dependent witnesses.** From the coarse family `{c₁}`: the coarse
bearer `W` serves every account; its fine correspondents `f₁, f₂` each have a bearer, and no fine bearer
serves both. -/
theorem coarse_common_fine_dependent :
    Entailed G₁ byW ∧
      Entailed (img (conv R) G₁) (fun s => (subjF s).isSome) ∧
      ¬ ∃ m, Entailed (img (conv R) G₁) (fun s => subjF s = some m) := by
  refine ⟨⟨⟨.c₁, rfl⟩, fun t ht => by subst ht; rfl⟩, ⟨⟨.f₁, .c₁, rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro s ⟨t, ht, hR⟩
    rcases R_iff.1 hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rfl
    · rfl
    · exact absurd ht (by decide : Ca.c₂ ≠ Ca.c₁)
  · rintro ⟨m, -, hm⟩
    have h1 := hm .f₁ ⟨.c₁, rfl, rfl⟩
    have h2 := hm .f₂ ⟨.c₁, rfl, rfl⟩
    rw [← h1] at h2
    simp [subjF] at h2

/-- **Inapplicable is not "no".** On the fine family `{f₁, f₃}` the query "borne by `m₁`" is necessary
among the accounts where a bearer is represented, but under the inherited statuses (which read `f₃` as a
"no") it has mixed answers. -/
theorem inapplicable_not_no :
    AppEntailed (fun s => s = .f₁ ∨ s = .f₃) (fun s => (subjF s).isSome) byM₁ ∧
      MixedAnswers (fun s => s = .f₁ ∨ s = .f₃) byM₁ := by
  refine ⟨⟨⟨.f₁, Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨.f₁, Or.inl rfl, rfl⟩, ⟨.f₃, Or.inr rfl, by simp [byM₁, subjF]⟩⟩⟩
  rintro s ⟨hs | hs, ha⟩ <;> subst hs
  · rfl
  · simp [subjF] at ha

/-- **A coarse account with no fine correspondent.** `c₃` (the whole bears the occurrence, fine
distinctions unavailable) is not reached from the fine side: going coarse → fine → coarse from
`{c₁, c₃}` returns only `{c₁}`, and a fine conclusion cannot be carried back to `{c₁, c₃}` by
`entailed_backward` (totality fails). -/
theorem coarse_partial :
    ¬ TotalOn (conv R) (fun t => t = .c₁ ∨ t = .c₃) ∧
      img R (img (conv R) fun t => t = .c₁ ∨ t = .c₃) = G₁ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨s, hR⟩ := h .c₃ (Or.inr rfl)
    rcases R_iff.1 hR with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  · funext t; apply propext
    constructor
    · rintro ⟨s, ⟨t₀, ht₀, hR₀⟩, hR⟩
      have h1 : t₀ = .c₁ := by
        rcases ht₀ with h | h
        · exact h
        · subst h; rcases R_iff.1 hR₀ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
      subst h1
      rcases R_iff.1 hR₀ with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
      · rcases R_iff.1 hR with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rcases R_iff.1 hR with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
        · exact absurd h (by decide)
        · rfl
        · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rintro rfl
      exact ⟨.f₁, ⟨.c₁, Or.inl rfl, rfl⟩, rfl⟩

/-- **The universal reading need not be forward sound.** `c₁` has the failing correspondent `f₂`, so
it fails the universal reading although its correspondent `f₁` passes the record. -/
theorem univ_reading_not_forward : ¬ ForwardSound R (fun s => s = .f₁) qF (univReading R qF) :=
  fun h => h .f₁ .c₁ rfl rfl (by decide : Fa.f₁ ≠ Fa.f₂) .f₂ rfl rfl

/-- **Re-expression loses information without any record.** `{f₁}` goes to `{c₁}` and back to
`{f₁, f₂}`. -/
theorem roundtrip_adds :
    img (conv R) (img R fun s => s = .f₁) .f₂ ∧ Fa.f₂ ≠ .f₁ :=
  ⟨⟨.c₁, ⟨.f₁, rfl, rfl⟩, rfl⟩, by decide⟩

end Examples

end CascadeGen9.BookI.Orders
