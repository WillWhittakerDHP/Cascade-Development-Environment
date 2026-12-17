import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Reach
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Correspondence

/-!
# Book I · Records combined under a shared reading: the account must retain the reading (1March09)

STATUS: 1March09 Steward construction, proposed, **not seated**; repaired after stage-2 review (r1). A new
additive Book I chapter. No existing declaration is changed. Imports `Records`, `Reach` and `Correspondence`,
unchanged.

## Question

Current Book I has no record type. A record enters only through its **qualification**
`Records.Qualification σ := σ → Prop`, and several warranted readings of one record are joined
(`Records.readings q₁ q₂ := q₁ ⊔ q₂`). Book II consumes a record as a link through one reading
(`Organization.OrgFrame.Warrants`). For a single verdict the qualification carries everything the verdict
uses. This chapter takes up the **nearest** consequential use not covered by that single-record view (it is
not proved to be the first; a single record's warrant and provenance are already consequential and remain
unformalized): **two** records combined when their readings are tied by one premise (for example, one
labelling convention, one instrument convention, one reading of a report's vocabulary). Does each record's
qualification (the join over its readings) carry everything the combination needs?

## Formulation tested (one of several; not adopted as ontology)

* A record's **interpretation** is `ι : ρ → Qualification σ`: what the record warrants of an account
  under each admissible reading `r : ρ`. Nothing is assumed about `ρ`. If `ρ` is empty the record admits
  no account and every opened inquiry it qualifies is Inconsistent (`marginal_of_isEmpty`); whether an unreadable
  record should instead be uninformative is a modelling decision left open.
* The current Book I qualification is its **marginal** `marginal ι s := ∃ r, ι r s`. For two readings it
  is exactly `Records.readings` (`marginal_bool`). It is the image of the interpretation under one operation
  (forgetting which reading). The interpretation does not identify a record either: exchanging a record's
  readings is the same as renaming the coherence relation (`Examples.relabel_is_recoherence`). The pair
  `(ι, C)` determines the joint family; different pairs, not only renamings, can determine the same one.
* A **coherence relation** `C : ρ₁ → ρ₂ → Prop` states which reading pairs the shared premises allow.
  The **joint qualification** is `jointQ C ι₁ ι₂ s := ∃ r₁ r₂, C r₁ r₂ ∧ ι₁ r₁ s ∧ ι₂ r₂ s`. Separate
  qualification by the two marginals is `marginalQ ι₁ ι₂ := marginal ι₁ ⊓ marginal ι₂`, which equals
  sequential `Records.qualify` by the two marginals (`qualify_marginals`).

## Results

1. **Restriction, soundness, loss.** `jointQ ≤ marginalQ` (`joint_le_marginal`). On an inhabited joint
   family, every Entailed/Excluded verdict of the marginal family holds jointly
   (`entailed_joint_of_marginal`, `excluded_joint_of_marginal`). The converse fails: the marginal family
   can have MixedAnswers where the joint family is Entailed (`Examples.shared_reading_entailed_vs_mixed`).
2. **Masked inconsistency.** The marginal family can be inhabited, and so give settled verdicts, while the
   joint family is empty (`Examples.marginal_hides_inconsistency`). Soundness in 1 needs the explicit
   inhabitation premise; it is not a side condition to drop.
3. **The qualification does not identify the record.** Two records with the *same* qualification,
   combined with the same second record under the same coherence premise, give opposite settled verdicts
   (`Examples.same_qualification_opposite_verdicts`). Dually, the same pair of records under two
   coherence premises has the same marginals and opposite verdicts
   (`Examples.same_marginals_opposite_coherence`) — the record-level counterpart of
   `Agreement.marginals_not_adequate_sameBearer` (Diag/Cross) at the bearer level.
4. **Rectangular coherence.** Call `C` **rectangular** (`IsRect`) when coherent pairs may exchange their
   second readings, i.e. `C` is the product of its two projections (`lifts_iff_rect`, a definitional
   restatement). Then the joint qualification equals the meet of the marginals **restricted to the readings
   that occur in `C`** (`joint_eq_of_rect`), for every pair of interpretations. Conversely, if that identity
   holds for the canonical coordinate interpretations on `ρ₁ × ρ₂`, `C` is rectangular
   (`rect_of_coord_eq`); so the identity holds for all interpretations **exactly** when `C` is rectangular.
   Equality with the *unrestricted* `marginalQ` holds when, in addition, every reading occurs
   (`joint_eq_marginalQ_of_rect`; such a `C` is full coherence, so this is `joint_eq_marginal_of_full` in
   another form, and only sufficiency is stated); a rectangular `C` with an unused reading can differ from
   `marginalQ` (`Examples.rect_not_sufficient_unrestricted`). For one fixed pair of interpretations, equality of the
   families (hence of all verdicts) can hold without rectangularity (`Examples.rect_not_necessary`).
5. **Adequacy on extended accounts, and verdict-equivalence with that rival.** If the readings are carried
   *inside* the account (`σ × ρ₁ × ρ₂`, family `extFamily F C`), the records become ordinary qualifications
   (`ext₁`, `ext₂`), sequential `Records.qualify` applies and commutes (`ext_order_free`), and the joint family
   is the projection of the extended one (`joint_iff_ext`); Entailed and Excluded are stated
   (`entailed_joint_iff_ext`, `excluded_joint_iff_ext`), the other two statuses follow from `joint_iff_ext`
   but are not stated. So the reading-indexed presentation `(ι, C)` and the presentation that folds the
   reading into the account are **verdict-equivalent**; this chapter found no discriminator between them and
   does not propose a record type. What is established is the shared conclusion: whatever carries the
   combination must retain the reading jointly with the rest of the account; a set of separately possible
   record/reading pairings (the marginals) does not.
6. **Routes from jointly read links (Book I-statable; consumer Book II `ReadLinks`).** If, for every
   coherent reading pair, the links the two records assert are sound for the account and give a route,
   the route is Entailed on the inhabited joint family (`entailed_route_of_joint_known`; calls
   `Reach.route_of_known`). The premise quantifies over **coherent** pairs only. This is a packaging lemma:
   its content lies in discharging `hsound`, and if the known links are chosen from the query itself
   (e.g. the single pair `(a, b)`) `hsound` restates the conclusion; the known links must be warranted
   independently of `acc`.

7. **Across a correspondence (the two orders).** Qualifying jointly and then taking the image along a
   correspondence equals taking the image and then qualifying jointly by the corresponding readings **when
   each reading has its own per-pair counterpart with the same reading index** (`image_jointQ_comm`, calling
   `Correspondence.image_qualify_comm`). Per-pair agreement of the records' *qualifications* is not enough:
   if the other side's readings of one record are relabelled, the marginals still agree on every related
   pair, but the two orders give Entailed and Excluded (`Examples.redescription_needs_reading_map`). The
   control uses the identity correspondence, so it changes no distinction: it shows a reading relabelling,
   which is the same as renaming the coherence relation. The obligation (carry the reading correspondence
   with the records) is shared by the folded rival, where the correspondence must preserve the reading
   coordinate.

## What this does not settle

No state, distinction type or record–distinction incidence is constructed here. The results sharpen an
obstruction to Owner hypothesis L rather than addressing it: a joint configuration is not a function of the
separate record/reading incidences (`Examples.same_marginals_opposite_coherence`); a compatibility component
(`C`, or the joint family) must be supplied, and it disappears uniformly only when `C` is rectangular.
Rectangularity is product structure; it is not an analogue of fiber connectedness in
`Lifting.lift_of_fiberConnected`, which is a path property inside one account.

The coherence relation is a premise; its warrant is external, as for `Correspondence` relations. Only two
records are treated; a general n-record coherence (a relation on choice functions) is not built.
Provenance, observation tokens and their effects are not represented beyond `ρ`. No claim is made that
every Book I use of `Qualification` is defective: when one record is used alone, or readings are
independent (rectangular), the marginal is adequate.

## Source and dependency record (Formulation routine v0.1.3, step 3)

Pinned Mathlib: `Set.prod`/`Prod` projections and the order on `σ → Prop` supply the operations; no
Mathlib theorem names the rectangular-lift equivalence for a relation (it is elementary and proved here).
Cascade: `QuestionStatus.Entailed/Excluded/Inconsistent/MixedAnswers`. Book I: `Correspondence.image`, `Correspondence.image_qualify_comm`, `Records.qualify`,
`Records.readings`, `Records.qualify_comm`, `Reach.Sound`, `Reach.route_of_known`, `OneStep.Route`.
Earliest natural book: I (no membership, whole or organizational relation is used).

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Readings

open Cascade.QuestionStatus CascadeGen9.BookI.Records CascadeGen9.BookI.OneStep

universe u v w x

section General

variable {σ : Type u} {ρ : Type v} {ρ₁ : Type v} {ρ₂ : Type w}

/-- A record's interpretation: what it warrants of an account under each admissible reading. -/
abbrev Interp (σ : Type u) (ρ : Type v) := ρ → Qualification σ

/-- The record's qualification as current Book I uses it: some admissible reading holds. -/
def marginal (ι : Interp σ ρ) : Qualification σ := fun s => ∃ r, ι r s

/-- For two readings the marginal is exactly the existing `Records.readings`. -/
theorem marginal_bool (ι : Interp σ Bool) : marginal ι = readings (ι true) (ι false) := by
  funext s
  apply propext
  change (∃ r, ι r s) ↔ (ι true s ∨ ι false s)
  constructor
  · rintro ⟨r, h⟩
    cases r
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- Joint qualification by two records whose readings are tied by the coherence relation `C`. -/
def jointQ (C : ρ₁ → ρ₂ → Prop) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) : Qualification σ :=
  fun s => ∃ r₁ r₂, C r₁ r₂ ∧ ι₁ r₁ s ∧ ι₂ r₂ s

/-- Separate qualification by the two records' marginals. -/
def marginalQ (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) : Qualification σ :=
  marginal ι₁ ⊓ marginal ι₂

/-- Sequential `Records.qualify` by the two marginals is qualification by `marginalQ`. -/
theorem qualify_marginals (F : σ → Prop) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) :
    qualify (qualify F (marginal ι₁)) (marginal ι₂) = qualify F (marginalQ ι₁ ι₂) := by
  funext s
  apply propext
  change ((F s ∧ marginal ι₁ s) ∧ marginal ι₂ s) ↔ (F s ∧ (marginal ι₁ s ∧ marginal ι₂ s))
  exact and_assoc

/-- **The joint qualification is a restriction of the marginal one.** -/
theorem joint_le_marginal (C : ρ₁ → ρ₂ → Prop) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) :
    jointQ C ι₁ ι₂ ≤ marginalQ ι₁ ι₂ :=
  fun _ ⟨r₁, r₂, _, h₁, h₂⟩ => ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩

/-- **Soundness of marginal Entailed on an inhabited joint family.** -/
theorem entailed_joint_of_marginal {F φ : σ → Prop} {C : ρ₁ → ρ₂ → Prop} {ι₁ : Interp σ ρ₁}
    {ι₂ : Interp σ ρ₂} (h : Entailed (qualify F (marginalQ ι₁ ι₂)) φ)
    (hne : ∃ s, qualify F (jointQ C ι₁ ι₂) s) : Entailed (qualify F (jointQ C ι₁ ι₂)) φ :=
  ⟨hne, fun s hs => h.2 s ⟨hs.1, joint_le_marginal C ι₁ ι₂ s hs.2⟩⟩

/-- **Soundness of marginal Excluded on an inhabited joint family.** -/
theorem excluded_joint_of_marginal {F φ : σ → Prop} {C : ρ₁ → ρ₂ → Prop} {ι₁ : Interp σ ρ₁}
    {ι₂ : Interp σ ρ₂} (h : Excluded (qualify F (marginalQ ι₁ ι₂)) φ)
    (hne : ∃ s, qualify F (jointQ C ι₁ ι₂) s) : Excluded (qualify F (jointQ C ι₁ ι₂)) φ :=
  ⟨hne, fun s hs => h.2 s ⟨hs.1, joint_le_marginal C ι₁ ι₂ s hs.2⟩⟩

/-- Under full coherence (independent readings) the joint and marginal qualifications coincide. -/
theorem joint_eq_marginal_of_full {C : ρ₁ → ρ₂ → Prop} (hC : ∀ r₁ r₂, C r₁ r₂)
    (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) : jointQ C ι₁ ι₂ = marginalQ ι₁ ι₂ := by
  funext s
  apply propext
  constructor
  · exact joint_le_marginal C ι₁ ι₂ s
  · rintro ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩
    exact ⟨r₁, r₂, hC r₁ r₂, h₁, h₂⟩

/-- A coherence relation is **rectangular** when coherent pairs may exchange their second readings. -/
def IsRect (C : ρ₁ → ρ₂ → Prop) : Prop :=
  ∀ a b a' b', C a b → C a' b' → C a b'

/-- **Lifting of separate readings:** every pair of readings, each occurring in some coherent pair,
is itself coherent. -/
def Lifts (C : ρ₁ → ρ₂ → Prop) : Prop :=
  ∀ r₁ r₂, (∃ b, C r₁ b) → (∃ a, C a r₂) → C r₁ r₂

/-- **Separate readings lift to a joint reading exactly when the coherence is rectangular.** -/
theorem lifts_iff_rect (C : ρ₁ → ρ₂ → Prop) : Lifts C ↔ IsRect C := by
  constructor
  · intro hL a b a' b' hab ha'b'
    exact hL a b' ⟨b, hab⟩ ⟨a', ha'b'⟩
  · rintro hR r₁ r₂ ⟨b, hb⟩ ⟨a, ha⟩
    exact hR r₁ b a r₂ hb ha

/-- A record's qualification restricted to the readings satisfying `P`. -/
def marginalOn (P : ρ → Prop) (ι : Interp σ ρ) : Qualification σ := fun s => ∃ r, P r ∧ ι r s

/-- **Rectangular coherence: the joint qualification is the meet of restricted marginals.** -/
theorem joint_eq_of_rect {C : ρ₁ → ρ₂ → Prop} (hC : IsRect C) (ι₁ : Interp σ ρ₁)
    (ι₂ : Interp σ ρ₂) :
    jointQ C ι₁ ι₂ =
      marginalOn (fun r₁ => ∃ b, C r₁ b) ι₁ ⊓ marginalOn (fun r₂ => ∃ a, C a r₂) ι₂ := by
  funext s
  apply propext
  change (∃ r₁ r₂, C r₁ r₂ ∧ ι₁ r₁ s ∧ ι₂ r₂ s) ↔
    ((∃ r₁, (∃ b, C r₁ b) ∧ ι₁ r₁ s) ∧ (∃ r₂, (∃ a, C a r₂) ∧ ι₂ r₂ s))
  constructor
  · rintro ⟨r₁, r₂, hc, h₁, h₂⟩
    exact ⟨⟨r₁, ⟨r₂, hc⟩, h₁⟩, ⟨r₂, ⟨r₁, hc⟩, h₂⟩⟩
  · rintro ⟨⟨r₁, ⟨b, hb⟩, h₁⟩, ⟨r₂, ⟨a, ha⟩, h₂⟩⟩
    exact ⟨r₁, r₂, hC r₁ b a r₂ hb ha, h₁, h₂⟩

/-- **Converse at the canonical coordinate interpretations:** if the restricted identity holds there, `C` is
rectangular. With `joint_eq_of_rect`, the identity holds for all interpretations exactly when `C` is
rectangular. -/
theorem rect_of_coord_eq {C : ρ₁ → ρ₂ → Prop}
    (h : jointQ C (fun r (s : ρ₁ × ρ₂) => s.1 = r) (fun r (s : ρ₁ × ρ₂) => s.2 = r) =
      marginalOn (fun r₁ => ∃ b, C r₁ b) (fun r (s : ρ₁ × ρ₂) => s.1 = r) ⊓
        marginalOn (fun r₂ => ∃ a, C a r₂) (fun r (s : ρ₁ × ρ₂) => s.2 = r)) :
    IsRect C := by
  rw [← lifts_iff_rect]
  intro r₁ r₂ hb ha
  have hs : (marginalOn (fun r₁ => ∃ b, C r₁ b) (fun r (s : ρ₁ × ρ₂) => s.1 = r) ⊓
      marginalOn (fun r₂ => ∃ a, C a r₂) (fun r (s : ρ₁ × ρ₂) => s.2 = r)) (r₁, r₂) :=
    ⟨⟨r₁, hb, rfl⟩, ⟨r₂, ha, rfl⟩⟩
  rw [← h] at hs
  obtain ⟨a, b, hc, e₁, e₂⟩ := hs
  have e₁' : r₁ = a := e₁
  have e₂' : r₂ = b := e₂
  subst e₁' e₂'
  exact hc

/-- With rectangular coherence in which every reading occurs, the joint qualification is the unrestricted
meet of marginals. -/
theorem joint_eq_marginalQ_of_rect {C : ρ₁ → ρ₂ → Prop} (hC : IsRect C)
    (h₁ : ∀ r₁, ∃ b, C r₁ b) (h₂ : ∀ r₂, ∃ a, C a r₂) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) :
    jointQ C ι₁ ι₂ = marginalQ ι₁ ι₂ := by
  funext s
  apply propext
  constructor
  · exact joint_le_marginal C ι₁ ι₂ s
  · rintro ⟨⟨r₁, k₁⟩, ⟨r₂, k₂⟩⟩
    obtain ⟨b, hb⟩ := h₁ r₁
    obtain ⟨a, ha⟩ := h₂ r₂
    exact ⟨r₁, r₂, hC r₁ b a r₂ hb ha, k₁, k₂⟩

/-- **A record with no admissible reading admits no account.** -/
theorem marginal_of_isEmpty [IsEmpty ρ] (ι : Interp σ ρ) (F : σ → Prop) :
    marginal ι = (fun _ => False) ∧ Inconsistent (qualify F (marginal ι)) :=
  ⟨funext fun _ => propext ⟨fun ⟨r, _⟩ => isEmptyElim r, False.elim⟩,
    fun ⟨_, _, r, _⟩ => isEmptyElim r⟩

/-! ### Carrying the readings inside the account -/

/-- The family on extended accounts: the base account is in `F` and its readings are coherent. -/
def extFamily (F : σ → Prop) (C : ρ₁ → ρ₂ → Prop) : σ × ρ₁ × ρ₂ → Prop :=
  fun p => F p.1 ∧ C p.2.1 p.2.2

/-- The first record as an ordinary qualification of extended accounts. -/
def ext₁ (ι₁ : Interp σ ρ₁) : Qualification (σ × ρ₁ × ρ₂) := fun p => ι₁ p.2.1 p.1

/-- The second record as an ordinary qualification of extended accounts. -/
def ext₂ (ι₂ : Interp σ ρ₂) : Qualification (σ × ρ₁ × ρ₂) := fun p => ι₂ p.2.2 p.1

/-- **Joint qualification is the projection of sequential qualification on extended accounts.** -/
theorem joint_iff_ext (F : σ → Prop) (C : ρ₁ → ρ₂ → Prop) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂)
    (s : σ) :
    qualify F (jointQ C ι₁ ι₂) s ↔
      ∃ r₁ r₂, qualify (qualify (extFamily F C) (ext₁ (ρ₂ := ρ₂) ι₁)) (ext₂ ι₂) (s, r₁, r₂) := by
  constructor
  · rintro ⟨hF, r₁, r₂, hc, h₁, h₂⟩
    exact ⟨r₁, r₂, ⟨⟨hF, hc⟩, h₁⟩, h₂⟩
  · rintro ⟨r₁, r₂, ⟨⟨hF, hc⟩, h₁⟩, h₂⟩
    exact ⟨hF, r₁, r₂, hc, h₁, h₂⟩

/-- **Entailment on the joint family is entailment on extended accounts.** -/
theorem entailed_joint_iff_ext {F φ : σ → Prop} {C : ρ₁ → ρ₂ → Prop} {ι₁ : Interp σ ρ₁}
    {ι₂ : Interp σ ρ₂} :
    Entailed (qualify F (jointQ C ι₁ ι₂)) φ ↔
      Entailed (qualify (qualify (extFamily F C) (ext₁ (ρ₂ := ρ₂) ι₁)) (ext₂ ι₂))
        (fun p => φ p.1) := by
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    obtain ⟨r₁, r₂, hp⟩ := (joint_iff_ext F C ι₁ ι₂ s).1 hs
    refine ⟨⟨(s, r₁, r₂), hp⟩, fun p hp => ?_⟩
    exact h p.1 ((joint_iff_ext F C ι₁ ι₂ p.1).2 ⟨p.2.1, p.2.2, hp⟩)
  · rintro ⟨⟨p, hp⟩, h⟩
    refine ⟨⟨p.1, (joint_iff_ext F C ι₁ ι₂ p.1).2 ⟨p.2.1, p.2.2, hp⟩⟩, fun s hs => ?_⟩
    obtain ⟨r₁, r₂, hq⟩ := (joint_iff_ext F C ι₁ ι₂ s).1 hs
    exact h (s, r₁, r₂) hq

/-- **Exclusion on the joint family is exclusion on extended accounts.** -/
theorem excluded_joint_iff_ext {F φ : σ → Prop} {C : ρ₁ → ρ₂ → Prop} {ι₁ : Interp σ ρ₁}
    {ι₂ : Interp σ ρ₂} :
    Excluded (qualify F (jointQ C ι₁ ι₂)) φ ↔
      Excluded (qualify (qualify (extFamily F C) (ext₁ (ρ₂ := ρ₂) ι₁)) (ext₂ ι₂))
        (fun p => φ p.1) :=
  entailed_joint_iff_ext (φ := fun s => ¬ φ s)

/-- On extended accounts the two records may be applied in either order (`Records.qualify_comm`). -/
theorem ext_order_free (F : σ → Prop) (C : ρ₁ → ρ₂ → Prop) (ι₁ : Interp σ ρ₁) (ι₂ : Interp σ ρ₂) :
    qualify (qualify (extFamily F C) (ext₁ (ρ₂ := ρ₂) ι₁)) (ext₂ ι₂) =
      qualify (qualify (extFamily F C) (ext₂ ι₂)) (ext₁ (ρ₂ := ρ₂) ι₁) :=
  qualify_comm _ _ _

/-! ### Routes from jointly read links -/

/-- **A route from jointly read links.** If, for every coherent reading pair, the links the records
assert under those readings are sound for the account and give a route from `a` to `b`, then the route
is Entailed on the inhabited joint family. Book I-statable; organizational consumer: Book II
`ReadLinks`. -/
theorem entailed_route_of_joint_known {B : Type x} {F : σ → Prop} {C : ρ₁ → ρ₂ → Prop}
    {ι₁ : Interp σ ρ₁} {ι₂ : Interp σ ρ₂} {acc : σ → B → B → Prop}
    {known : ρ₁ → ρ₂ → B → B → Prop} {a b : B}
    (hsound : ∀ r₁ r₂ s, F s → C r₁ r₂ → ι₁ r₁ s → ι₂ r₂ s → Reach.Sound (known r₁ r₂) (acc s))
    (hroute : ∀ r₁ r₂, C r₁ r₂ → Route (known r₁ r₂) a b)
    (hne : ∃ s, qualify F (jointQ C ι₁ ι₂) s) :
    Entailed (qualify F (jointQ C ι₁ ι₂)) (fun s => Route (acc s) a b) :=
  ⟨hne, fun s ⟨hF, r₁, r₂, hc, h₁, h₂⟩ =>
    Reach.route_of_known (hsound r₁ r₂ s hF hc h₁ h₂) (hroute r₁ r₂ hc)⟩

/-! ### Joint readings across a change of distinctions -/

/-- **The two orders agree for jointly read records when every reading has a per-pair counterpart.** -/
theorem image_jointQ_comm {B' : Type x} {Rel : σ → B' → Prop} {F : σ → Prop}
    {C : ρ₁ → ρ₂ → Prop} {ι₁ : Interp σ ρ₁} {ι₂ : Interp σ ρ₂} {κ₁ : Interp B' ρ₁}
    {κ₂ : Interp B' ρ₂}
    (h₁ : ∀ r a b, F a → Rel a b → (ι₁ r a ↔ κ₁ r b))
    (h₂ : ∀ r a b, F a → Rel a b → (ι₂ r a ↔ κ₂ r b)) :
    Correspondence.image Rel (qualify F (jointQ C ι₁ ι₂)) =
      qualify (Correspondence.image Rel F) (jointQ C κ₁ κ₂) :=
  Correspondence.image_qualify_comm fun a b ha hr =>
    ⟨fun ⟨r₁, r₂, hc, k₁, k₂⟩ => ⟨r₁, r₂, hc, (h₁ r₁ a b ha hr).1 k₁, (h₂ r₂ a b ha hr).1 k₂⟩,
     fun ⟨r₁, r₂, hc, k₁, k₂⟩ => ⟨r₁, r₂, hc, (h₁ r₁ a b ha hr).2 k₁, (h₂ r₂ a b ha hr).2 k₂⟩⟩

end General

/-! ## Separating controls -/

namespace Examples

/-- Two records, each with two readings (`Bool`); the account records which reading's content holds. -/
def ι₁ : Interp (Bool × Bool) Bool := fun c s => s.1 = c
def ι₂ : Interp (Bool × Bool) Bool := fun c s => s.2 = c
/-- The same content as `ι₁` with its readings exchanged: an identical qualification. -/
def ι₁' : Interp (Bool × Bool) Bool := fun c s => s.1 = !c

/-- The query separating coherent from incoherent combinations. -/
def agree : Bool × Bool → Prop := fun s => s.1 = s.2

def all : Bool × Bool → Prop := fun _ => True

theorem marginal_ι₁ : marginal ι₁ = fun _ => True :=
  funext fun s => propext ⟨fun _ => trivial, fun _ => ⟨s.1, rfl⟩⟩

theorem marginal_ι₁' : marginal ι₁' = fun _ => True :=
  funext fun s => propext ⟨fun _ => trivial, fun _ => ⟨!s.1, by simp [ι₁']⟩⟩

/-- **Shared reading: Entailed jointly, MixedAnswers separately.** One convention governs both
records (`C := Eq`). -/
theorem shared_reading_entailed_vs_mixed :
    Entailed (qualify all (jointQ (· = ·) ι₁ ι₂)) agree ∧
      MixedAnswers (qualify all (marginalQ ι₁ ι₂)) agree := by
  refine ⟨⟨⟨(true, true), trivial, true, true, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro s ⟨-, r₁, r₂, hc, h₁, h₂⟩
    show s.1 = s.2
    rw [show s.1 = r₁ from h₁, show s.2 = r₂ from h₂, hc]
  · exact ⟨(true, true), ⟨trivial, ⟨true, rfl⟩, ⟨true, rfl⟩⟩, rfl⟩
  · exact ⟨(true, false), ⟨trivial, ⟨true, rfl⟩, ⟨false, rfl⟩⟩, by simp [agree]⟩

/-- **Same qualification, opposite settled verdicts.** `ι₁` and `ι₁'` have the same marginal, yet combined
with `ι₂` under the same coherence premise they give Entailed and Excluded. The qualification does not
identify the record. -/
theorem same_qualification_opposite_verdicts :
    marginal ι₁ = marginal ι₁' ∧
      Entailed (qualify all (jointQ (· = ·) ι₁ ι₂)) agree ∧
      Excluded (qualify all (jointQ (· = ·) ι₁' ι₂)) agree := by
  refine ⟨marginal_ι₁.trans marginal_ι₁'.symm, shared_reading_entailed_vs_mixed.1,
    ⟨(false, true), trivial, true, true, rfl, rfl, rfl⟩, ?_⟩
  rintro s ⟨-, r₁, r₂, hc, h₁, h₂⟩ hag
  have e₁ : s.1 = !r₁ := h₁
  have e₂ : s.2 = r₂ := h₂
  have : r₁ = !r₁ := by rw [← e₁]; rw [hag, e₂, hc]
  cases r₁ <;> simp at this

/-- **Same marginals, opposite coherence premises, opposite settled verdicts** (the record-level
counterpart of `Agreement`'s Diag/Cross). -/
theorem same_marginals_opposite_coherence :
    Entailed (qualify all (jointQ (· = ·) ι₁ ι₂)) agree ∧
      Excluded (qualify all (jointQ (· ≠ ·) ι₁ ι₂)) agree := by
  refine ⟨shared_reading_entailed_vs_mixed.1,
    ⟨(true, false), trivial, true, false, by decide, rfl, rfl⟩, ?_⟩
  rintro s ⟨-, r₁, r₂, hc, h₁, h₂⟩ hag
  have e₁ : s.1 = r₁ := h₁
  have e₂ : s.2 = r₂ := h₂
  exact hc (by rw [← e₁, ← e₂]; exact hag)

/-- Two records on a one-coordinate account whose coherent readings contradict each other. -/
def κ₁ : Interp Bool Bool := fun c s => s = c
def κ₂ : Interp Bool Bool := fun c s => s = !c

/-- **Marginals hide an inconsistency.** Under the shared reading the two records are jointly
unsatisfiable, while each marginal holds everywhere, so the marginal family is inhabited and settles the
trivial query. -/
theorem marginal_hides_inconsistency :
    Inconsistent (qualify (fun _ : Bool => True) (jointQ (· = ·) κ₁ κ₂)) ∧
      Entailed (qualify (fun _ : Bool => True) (marginalQ κ₁ κ₂)) (fun _ => True) := by
  refine ⟨?_, ⟨⟨true, trivial, ⟨true, rfl⟩, ⟨false, rfl⟩⟩, fun _ _ => trivial⟩⟩
  rintro ⟨s, -, r₁, r₂, hc, h₁, h₂⟩
  have e₁ : s = r₁ := h₁
  have e₂ : s = !r₂ := h₂
  subst hc
  rw [e₁] at e₂
  cases r₁ <;> simp at e₂

/-- **Rectangularity is not necessary for equal qualifications.** `Eq` on `Bool` is not rectangular, but
with interpretations that ignore the reading the joint and marginal qualifications coincide. -/
theorem rect_not_necessary :
    ¬ IsRect (fun a b : Bool => a = b) ∧
      jointQ (fun a b : Bool => a = b) (fun _ _ => True : Interp Unit Bool)
          (fun _ _ => True : Interp Unit Bool) =
        marginalQ (fun _ _ => True : Interp Unit Bool) (fun _ _ => True : Interp Unit Bool) := by
  refine ⟨fun h => absurd (h true true false false rfl rfl) (by decide), ?_⟩
  funext s
  exact propext ⟨fun _ => ⟨⟨true, trivial⟩, ⟨true, trivial⟩⟩,
    fun _ => ⟨true, true, rfl, trivial, trivial⟩⟩

/-- **Relabelling one record's readings is renaming the coherence relation.** -/
theorem relabel_is_recoherence : jointQ (· = ·) ι₁' ι₂ = jointQ (· ≠ ·) ι₁ ι₂ := by
  funext s
  apply propext
  constructor
  · rintro ⟨r₁, r₂, hc, h₁, h₂⟩
    refine ⟨!r₁, r₂, ?_, h₁, h₂⟩
    subst hc; cases r₁ <;> decide
  · rintro ⟨r₁, r₂, hc, h₁, h₂⟩
    have e : s.1 = r₁ := h₁
    refine ⟨!r₁, r₂, ?_, ?_, h₂⟩
    · cases r₁ <;> cases r₂ <;> simp_all
    · show s.1 = !!r₁
      rw [Bool.not_not]; exact e

/-- **A rectangular relation with an unused reading: joint ≠ unrestricted marginal.** -/
theorem rect_not_sufficient_unrestricted :
    IsRect (fun a b : Bool => a = true ∧ b = true) ∧
      jointQ (fun a b : Bool => a = true ∧ b = true) ι₁ ι₂ ≠ marginalQ ι₁ ι₂ := by
  refine ⟨fun a b a' b' h h' => ⟨h.1, h'.2⟩, fun h => ?_⟩
  have hm : marginalQ ι₁ ι₂ (false, false) := ⟨⟨false, rfl⟩, ⟨false, rfl⟩⟩
  rw [← h] at hm
  obtain ⟨r₁, r₂, ⟨e₁, _⟩, h₁, _⟩ := hm
  have : false = r₁ := h₁
  rw [e₁] at this
  exact Bool.false_ne_true this

theorem image_eq_self (F : Bool × Bool → Prop) : Correspondence.image (· = ·) F = F :=
  funext fun b => propext ⟨fun ⟨_, ha, e⟩ => e ▸ ha, fun h => ⟨b, h, rfl⟩⟩

/-- **A relabelling of one record's readings across a correspondence.** The correspondence is the identity
on accounts (no distinction changes); the first record's readings are relabelled on the other side (`ι₁'`),
the second's are kept. On
every related pair the records' qualifications agree (both marginals are everywhere true), yet
qualify-then-redescribe gives Entailed while redescribe-then-qualify under the same coherence premise
gives Excluded. -/
theorem redescription_needs_reading_map :
    (∀ a b : Bool × Bool, a = b → (marginal ι₁ a ↔ marginal ι₁' b)) ∧
      Entailed (Correspondence.image (· = ·) (qualify all (jointQ (· = ·) ι₁ ι₂))) agree ∧
      Excluded (qualify (Correspondence.image (· = ·) all) (jointQ (· = ·) ι₁' ι₂)) agree := by
  refine ⟨fun a b _ => by rw [marginal_ι₁, marginal_ι₁'], ?_, ?_⟩
  · rw [image_eq_self]; exact shared_reading_entailed_vs_mixed.1
  · rw [image_eq_self]; exact same_qualification_opposite_verdicts.2.2

end Examples

end CascadeGen9.BookI.Readings
