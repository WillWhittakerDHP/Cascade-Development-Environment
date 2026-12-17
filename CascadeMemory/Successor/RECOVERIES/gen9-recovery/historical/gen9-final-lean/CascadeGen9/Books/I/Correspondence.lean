import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records

/-!
# Book I · Correspondence of accounts across choices of distinctions (2March05)

STATUS: 2March05 Steward construction, proposed, **not seated**. Imports Book I `Grain` and `Records`
(neither is modified). No membership, route, location, geometry, state or physical law enters.

## Question

Given two choices of distinctions and a warranted correspondence among their possible accounts, which
answers, records and subjects transfer, in which direction, and with what loss?

## The representation (and what is deliberately *not* assumed)

* A **choice of distinctions** is represented only by what it lets a description express: its own
  account type (`A` on one side, `B` on the other) and the questions, records and subjects stated on
  that type. There is no single global account type, no universal node set, no requirement that an
  account space be inhabited, and no rectangular product of accounts with distinctions. An indexed
  family `A : D → Type` is one implementation; every theorem here needs only two types, so none is
  imposed.
* A **possible account** under a choice is an element of that choice's account type. **Account
  variation** at fixed distinctions is a change of family inside one type (`Records.qualify`); it does
  not change the type (`Examples.account_variation`).
* A **warranted correspondence** is a relation `Rel : A → B → Prop`. It may be partial, one-to-many or
  many-to-one. Being functional, total or surjective are separate optional patterns. For the graph of a
  function, the coverages are exactly `Set.MapsTo` and `Set.SurjOn` (`covers_graph_iff`,
  `coveredBy_graph_iff`), and the inherited `Cascade.Grain.status_of_represented` is recovered as a
  corollary of `status_of_related` (`status_of_represented_via_related`); readability on a graph is
  `Grain.Descends` (`readable_graph_iff_descends`). The **warrant** for `Rel` is external: the relation is a
  premise, and one relation carries no record of distinct warrants for its pairs (a span of warrants is
  not represented).
* **Subjects** correspond by their own relation, relative to a related account pair; they are not inferred
  from the account correspondence (`Examples.same_name_not_same_subject`). `SubjAgree` is
  **per-correspondent** agreement: under a one-to-many subject correspondence it forces every
  corresponding part to give the whole's answer. An aggregated reading ("the whole has the property iff
  some corresponding part has it") is the separate `SubjAgreeSome`; other aggregations are not
  represented.
* An **unexpressed** question in an account is inapplicable, not false: a partial question carries its
  own applicability predicate, and verdicts are taken on the expressed part, with applicability itself
  reported separately (`Examples.totalization_decides_verdict`). **Out of scope:** no theorem here
  transfers a partial question, or its applicability predicate, across `Rel`.

## Results

1. **Coverage versus agreement.** `Covers Rel F G` (every account of `F` has a partner in `G`) and
   `CoveredBy Rel F G` (every account of `G` has a partner in `F`) are coverage conditions; `Agree` and
   `ImpliesOn` are per-related-pair conditions. They are independent (`Examples.agreement_without_coverage`,
   `Examples.coverage_without_agreement`).
2. **Two-way transfer of all four statuses** (`status_of_related`): both coverages plus per-pair agreement
   carry inconsistency, entailment, exclusion and mixed answers both ways. Proof: the span of related
   pairs represents each side by a projection, so the inherited `Cascade.Grain.status_of_represented`
   is **called twice**, once per side. This is the relational generalization; the functional case is its
   graph instance.
3. **Query-specific directions** (`entailed_of_entailed_coveredBy`, `possible_of_possible_covers`,
   `sound_of_covers`): with only one-way implication on related pairs, or only one coverage, the listed
   one-way transfers hold. Failure without a premise is witnessed for: forward coverage in the sound
   direction (`Examples.agreement_without_coverage`), forward coverage for possibility
   (`Examples.possible_needs_covers`), inhabitation of the target (`Examples.entailed_needs_inhabited`) and
   of the source (`Examples.sound_needs_inhabited`), agreement (`Examples.coverage_without_agreement`). The
   premises are sufficient, not always weakest (possibility needs coverage only of the witnesses of `φ`).
4. **Coarse readings under a relation** (`readable_iff_cofiber_constant`): a fine question has a coarse
   reading agreeing on all related pairs iff it is constant across fine accounts sharing a related coarse
   account. One coarse account related to two fine accounts that disagree on `q` makes `q` unreadable
   (`no_reading_of_split`) while a coarse question can be settled and the fine one mixed
   (`Examples.coarse_settled_fine_mixed`). No favorite fine witness is chosen anywhere. **Vacuity:** with
   the empty relation every question is readable; readability is informative only for related pairs.
5. **Records across a correspondence** (`image_qualify_le`, `qualify_image_le`, `image_qualify_comm`):
   qualify-then-correspond and correspond-then-qualify are each contained in the other under a one-way
   per-pair condition on the two interpretations, and are equal under both. A record that is genuinely
   inexpressible on the coarse side (one coarse account split into two fine accounts the record separates)
   has **no** coarse interpretation making the two orders agree (`Examples.unexpressed_record_loses`).
   Reading an expressible record as no restriction loses information too, but that loss is the choice of
   reading (`Examples.no_restriction_reading_loses`); disagreeing interpretations break the other inclusion
   (`Examples.disagreeing_record`).
6. **Separate freedoms.** `Examples.account_variation`: fixed distinctions, one primitive fact varies, a
   record removes one account, the verdict changes from mixed to entailed. `Examples.distinction_variation`:
   the accounts are held fixed (one coarse and one fine account, a bijective account relation, no account
   removed) while the distinctions change: the coarse whole corresponds to two fine parts, and a fine
   subject question that differs between the parts has **no** coarse subject reading under per-correspondent
   agreement. `Examples.applicability_depends_on_account` shows the interaction.

## Tempting false transports (each a theorem)

`Examples.agreement_without_coverage` (an entailed coarse answer fails for an unpartnered fine account),
`Examples.possible_needs_covers`, `Examples.entailed_needs_inhabited`, `Examples.sound_needs_inhabited`,
`Examples.coverage_without_agreement`, `Examples.unexpressed_record_loses`,
`Examples.no_restriction_reading_loses`, `Examples.disagreeing_record`,
`Examples.same_name_not_same_subject`, `Examples.totalization_decides_verdict`.

**Review history.** Stage-2 independent review (2March05) found the original `distinction_variation`
carried no question (blocking, claim level) and `unexpressed_record_loses` used a coarsely expressible
record; both were repaired as above, with the iff forms of the graph coverages, the corollary
`status_of_represented_via_related`, `SubjAgreeSome`, the missing failure examples and corrected
coverage-direction docstrings.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Correspondence

open Cascade.QuestionStatus CascadeGen9.BookI.Records

universe u v w x

section Transport

variable {A : Type u} {B : Type v}

/-! ## §1 Coverage and per-pair conditions -/

/-- **Forward coverage**: every account of `F` has a related account in `G`. -/
def Covers (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) : Prop :=
  ∀ a, F a → ∃ b, G b ∧ Rel a b

/-- **Backward coverage**: every account of `G` has a related account in `F`. -/
def CoveredBy (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) : Prop :=
  ∀ b, G b → ∃ a, F a ∧ Rel a b

/-- **Per-pair agreement** of a question on each side, on related pairs inside the two families. -/
def Agree (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) (φ : A → Prop) (ψ : B → Prop) : Prop :=
  ∀ a b, F a → G b → Rel a b → (φ a ↔ ψ b)

/-- **Per-pair one-way implication**: on related pairs, `φ` on the first side gives `ψ` on the
second. -/
def ImpliesOn (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) (φ : A → Prop) (ψ : B → Prop) :
    Prop :=
  ∀ a b, F a → G b → Rel a b → φ a → ψ b

/-- The span of related pairs inside the two families. -/
def span (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) : Set (A × B) :=
  {p | F p.1 ∧ G p.2 ∧ Rel p.1 p.2}

/-- **Functional special case, forward.** A graph `π a = b` covers when `π` maps `F` into `G`
(inherited `Set.MapsTo`); the converse is `covers_graph_iff`. -/
theorem covers_graph {π : A → B} {F : Set A} {G : Set B} (h : Set.MapsTo π F G) :
    Covers (fun a b => π a = b) F G :=
  fun a ha => ⟨π a, h ha, rfl⟩

/-- **Functional special case, backward.** A graph is covered when `π` is onto `G` from `F`
(inherited `Set.SurjOn`); the converse is `coveredBy_graph_iff`. -/
theorem coveredBy_graph {π : A → B} {F : Set A} {G : Set B} (h : Set.SurjOn π F G) :
    CoveredBy (fun a b => π a = b) F G := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := h hb
  exact ⟨a, ha, rfl⟩

theorem covers_graph_iff {π : A → B} {F : Set A} {G : Set B} :
    Covers (fun a b => π a = b) F G ↔ Set.MapsTo π F G :=
  ⟨fun h a ha => by obtain ⟨b, hb, rfl⟩ := h a ha; exact hb, covers_graph⟩

theorem coveredBy_graph_iff {π : A → B} {F : Set A} {G : Set B} :
    CoveredBy (fun a b => π a = b) F G ↔ Set.SurjOn π F G :=
  ⟨fun h b hb => by obtain ⟨a, ha, rfl⟩ := h b hb; exact ⟨a, ha, rfl⟩, coveredBy_graph⟩

/-! ## §2 Two-way transfer through the span (calls the inherited represented-family theorem) -/

/-- Each side is represented through the span by its projection, when that side is covered. This is
the inherited `Cascade.Grain.status_of_represented` with `π := Prod.fst`. -/
theorem status_span_fst {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop} {φ : A → Prop}
    (hcov : Covers Rel F G) :
    (Inconsistent (span Rel F G) ↔ Inconsistent F) ∧
    (Entailed (span Rel F G) (fun p => φ p.1) ↔ Entailed F φ) ∧
    (Excluded (span Rel F G) (fun p => φ p.1) ↔ Excluded F φ) ∧
    (MixedAnswers (span Rel F G) (fun p => φ p.1) ↔ MixedAnswers F φ) := by
  have hmaps : Set.MapsTo Prod.fst (span Rel F G) (F : Set A) := fun p hp => hp.1
  have hsurj : Set.SurjOn Prod.fst (span Rel F G) (F : Set A) := by
    intro a ha
    obtain ⟨b, hb, hr⟩ := hcov a ha
    exact ⟨(a, b), ⟨ha, hb, hr⟩, rfl⟩
  exact Cascade.Grain.status_of_represented (q := fun p : A × B => φ p.1) (qc := φ) hmaps hsurj
    (fun _ _ => Iff.rfl)

/-- The second side through the span, when it is covered. -/
theorem status_span_snd {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop} {ψ : B → Prop}
    (hcov : CoveredBy Rel F G) :
    (Inconsistent (span Rel F G) ↔ Inconsistent G) ∧
    (Entailed (span Rel F G) (fun p => ψ p.2) ↔ Entailed G ψ) ∧
    (Excluded (span Rel F G) (fun p => ψ p.2) ↔ Excluded G ψ) ∧
    (MixedAnswers (span Rel F G) (fun p => ψ p.2) ↔ MixedAnswers G ψ) := by
  have hmaps : Set.MapsTo Prod.snd (span Rel F G) (G : Set B) := fun p hp => hp.2.1
  have hsurj : Set.SurjOn Prod.snd (span Rel F G) (G : Set B) := by
    intro b hb
    obtain ⟨a, ha, hr⟩ := hcov b hb
    exact ⟨(a, b), ⟨ha, hb, hr⟩, rfl⟩
  exact Cascade.Grain.status_of_represented (q := fun p : A × B => ψ p.2) (qc := ψ) hmaps hsurj
    (fun _ _ => Iff.rfl)

/-- Pointwise-equivalent questions have the same statuses on one family. -/
theorem status_congr {σ : Type w} {F φ ψ : σ → Prop} (h : ∀ s, F s → (φ s ↔ ψ s)) :
    (Entailed F φ ↔ Entailed F ψ) ∧ (Excluded F φ ↔ Excluded F ψ) ∧
      (MixedAnswers F φ ↔ MixedAnswers F ψ) := by
  refine ⟨⟨fun ⟨hne, hh⟩ => ⟨hne, fun s hs => (h s hs).mp (hh s hs)⟩,
      fun ⟨hne, hh⟩ => ⟨hne, fun s hs => (h s hs).mpr (hh s hs)⟩⟩,
    ⟨fun ⟨hne, hh⟩ => ⟨hne, fun s hs hp => hh s hs ((h s hs).mpr hp)⟩,
      fun ⟨hne, hh⟩ => ⟨hne, fun s hs hp => hh s hs ((h s hs).mp hp)⟩⟩,
    ⟨fun ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩ => ⟨⟨s, hs, (h s hs).mp h1⟩, ⟨t, ht, fun hq => h2 ((h t ht).mpr hq)⟩⟩,
      fun ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩ => ⟨⟨s, hs, (h s hs).mpr h1⟩, ⟨t, ht, fun hq => h2 ((h t ht).mp hq)⟩⟩⟩⟩

/-- **Two-way transfer of all four statuses across a relational correspondence.** Both coverages and
per-pair agreement on related pairs: inconsistency, entailment, exclusion and mixed answers of `φ`
over `F` coincide with those of `ψ` over `G`. The relation may be one-to-many, many-to-one and need
not be total on either type. -/
theorem status_of_related {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop} {φ : A → Prop}
    {ψ : B → Prop} (hcov : Covers Rel F G) (hcov' : CoveredBy Rel F G) (hag : Agree Rel F G φ ψ) :
    (Inconsistent F ↔ Inconsistent G) ∧ (Entailed F φ ↔ Entailed G ψ) ∧
      (Excluded F φ ↔ Excluded G ψ) ∧ (MixedAnswers F φ ↔ MixedAnswers G ψ) := by
  obtain ⟨i1, e1, x1, m1⟩ := status_span_fst (φ := φ) hcov
  obtain ⟨i2, e2, x2, m2⟩ := status_span_snd (ψ := ψ) hcov'
  obtain ⟨e3, x3, m3⟩ := status_congr (F := span Rel F G) (φ := fun p => φ p.1) (ψ := fun p => ψ p.2)
    (fun p hp => hag p.1 p.2 hp.1 hp.2.1 hp.2.2)
  exact ⟨i1.symm.trans i2, e1.symm.trans (e3.trans e2), x1.symm.trans (x3.trans x2),
    m1.symm.trans (m3.trans m2)⟩

/-- **The inherited functional theorem is the graph instance.** `Cascade.Grain.status_of_represented`
recovered from `status_of_related` with `Rel := fun a b => π a = b`. -/
theorem status_of_represented_via_related {π : A → B} {F : Set A} {G : Set B} {q : A → Prop}
    {qc : B → Prop} (hFG : Set.MapsTo π F G) (hGF : Set.SurjOn π F G)
    (hq : ∀ x ∈ F, (q x ↔ qc (π x))) :
    (Inconsistent F ↔ Inconsistent G) ∧ (Entailed F q ↔ Entailed G qc) ∧
      (Excluded F q ↔ Excluded G qc) ∧ (MixedAnswers F q ↔ MixedAnswers G qc) :=
  status_of_related (covers_graph hFG) (coveredBy_graph hGF)
    (fun a b ha _ hr => by rw [← hr]; exact hq a ha)

/-! ## §3 Query-specific one-way transfers -/

/-- **Entailment along backward coverage.** If every account of an inhabited `G` has a partner in
`F`, and on related pairs `φ` gives `ψ`, then `φ` entailed over `F` gives `ψ` entailed over `G`. -/
theorem entailed_of_entailed_coveredBy {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop}
    {φ : A → Prop} {ψ : B → Prop} (hcov' : CoveredBy Rel F G) (himp : ImpliesOn Rel F G φ ψ)
    (hG : ∃ b, G b) (h : Entailed F φ) : Entailed G ψ := by
  refine ⟨hG, fun b hb => ?_⟩
  obtain ⟨a, ha, hr⟩ := hcov' b hb
  exact himp a b ha hb hr (h.2 a ha)

/-- **Possibility along forward coverage.** If every account of `F` has a partner in `G` and `φ` gives
`ψ` on related pairs, then `φ` possible over `F` gives `ψ` possible over `G`. -/
theorem possible_of_possible_covers {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop}
    {φ : A → Prop} {ψ : B → Prop} (hcov : Covers Rel F G) (himp : ImpliesOn Rel F G φ ψ)
    (h : Grain.Possible F φ) : Grain.Possible G ψ := by
  obtain ⟨a, ha, hφ⟩ := h
  obtain ⟨b, hb, hr⟩ := hcov a ha
  exact ⟨b, hb, himp a b ha hb hr hφ⟩

/-- **Sound direction with forward coverage only.** With every account of an inhabited `F`
partnered in `G` and per-pair agreement: an entailed (excluded) `ψ` over `G` gives an entailed
(excluded) `φ` over `F`, and mixed answers of `φ` over `F` give mixed answers of `ψ` over `G`. Without
forward coverage the sound direction fails (`Examples.agreement_without_coverage`); the converses need
backward coverage (`entailed_of_entailed_coveredBy`). Only the backward half of `Agree` is used for
the first two parts. -/
theorem sound_of_covers {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop} {φ : A → Prop}
    {ψ : B → Prop} (hcov : Covers Rel F G) (hag : Agree Rel F G φ ψ) (hF : ∃ a, F a) :
    (Entailed G ψ → Entailed F φ) ∧ (Excluded G ψ → Excluded F φ) ∧
      (MixedAnswers F φ → MixedAnswers G ψ) := by
  refine ⟨fun h => ⟨hF, fun a ha => ?_⟩, fun h => ⟨hF, fun a ha hφ => ?_⟩, fun h => ?_⟩
  · obtain ⟨b, hb, hr⟩ := hcov a ha
    exact (hag a b ha hb hr).mpr (h.2 b hb)
  · obtain ⟨b, hb, hr⟩ := hcov a ha
    exact h.2 b hb ((hag a b ha hb hr).mp hφ)
  · obtain ⟨⟨a, ha, h1⟩, ⟨a', ha', h2⟩⟩ := h
    obtain ⟨b, hb, hr⟩ := hcov a ha
    obtain ⟨b', hb', hr'⟩ := hcov a' ha'
    exact ⟨⟨b, hb, (hag a b ha hb hr).mp h1⟩, ⟨b', hb', fun h => h2 ((hag a' b' ha' hb' hr').mpr h)⟩⟩

/-! ## §4 Coarse readings of a fine question under a relation -/

/-- A question `q` on the first side is **readable** on the second side through `Rel` (within the
families) when some question there agrees with it on every related pair. For a graph this is
`Grain.Descends` (`readable_graph_iff_descends`). -/
def Readable (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop) (q : A → Prop) : Prop :=
  ∃ Q : B → Prop, Agree Rel F G q Q

/-- **Readability is constancy across co-related accounts.** A fine question has a coarse reading iff
any two accounts of `F` related to a common account of `G` give it the same answer. (Vacuous for the
empty relation, under which every question is readable.) -/
theorem readable_iff_cofiber_constant (Rel : A → B → Prop) (F : A → Prop) (G : B → Prop)
    (q : A → Prop) :
    Readable Rel F G q ↔ ∀ a a' b, F a → F a' → G b → Rel a b → Rel a' b → (q a ↔ q a') := by
  constructor
  · rintro ⟨Q, hQ⟩ a a' b ha ha' hb hr hr'
    rw [hQ a b ha hb hr, hQ a' b ha' hb hr']
  · intro hc
    refine ⟨fun b => ∃ a, F a ∧ Rel a b ∧ q a, fun a b ha hb hr => ⟨fun h => ⟨a, ha, hr, h⟩, ?_⟩⟩
    rintro ⟨a', ha', hr', hq⟩
    exact (hc a' a b ha' ha hb hr' hr).mp hq

/-- **A split makes a fine question unreadable.** If one account of `G` is related to two accounts of
`F` that disagree on `q`, no question on the second side agrees with `q` on related pairs. -/
theorem no_reading_of_split {Rel : A → B → Prop} {F : A → Prop} {G : B → Prop} {q : A → Prop}
    {a₁ a₂ : A} {b : B} (h₁ : F a₁) (h₂ : F a₂) (hb : G b) (r₁ : Rel a₁ b) (r₂ : Rel a₂ b)
    (hq₁ : q a₁) (hq₂ : ¬ q a₂) : ¬ Readable Rel F G q := by
  rw [readable_iff_cofiber_constant]
  intro hc
  exact hq₂ ((hc a₁ a₂ b h₁ h₂ hb r₁ r₂).mp hq₁)

/-- **The functional case is inherited descent.** For the graph of `π`, readability on any second-side
family containing the image of `F` is `Grain.Descends`. -/
theorem readable_graph_iff_descends {q : A → Prop} (π : A → B) (F : A → Prop) (G : B → Prop)
    (hG : ∀ a, F a → G (π a)) :
    Readable (fun a b => π a = b) F G q ↔ Grain.Descends {a | F a} π q := by
  refine (readable_iff_cofiber_constant _ F G q).trans (Iff.trans ?_
    (Grain.descends_iff_fiber_constant {a | F a} π q).symm)
  constructor
  · intro hc x y hx hy he
    exact hc x y (π x) hx hy (hG x hx) rfl he.symm
  · rintro hc a a' b ha ha' - rfl hr'
    exact hc a a' ha ha' hr'.symm

/-! ## §5 Records across a correspondence -/

/-- The accounts on the second side corresponding to some account of `F`. -/
def image (Rel : A → B → Prop) (F : A → Prop) : B → Prop := fun b => ∃ a, F a ∧ Rel a b

/-- **Qualify, then correspond ⊆ correspond, then qualify** when, on related pairs from `F`, the first
interpretation `ι` gives the second `κ`. -/
theorem image_qualify_le {Rel : A → B → Prop} {F : A → Prop} {ι : Qualification A}
    {κ : Qualification B} (h : ∀ a b, F a → Rel a b → ι a → κ b) :
    image Rel (qualify F ι) ≤ qualify (image Rel F) κ := by
  rintro b ⟨a, ⟨ha, hι⟩, hr⟩
  exact ⟨⟨a, ha, hr⟩, h a b ha hr hι⟩

/-- **Correspond, then qualify ⊆ qualify, then correspond** when, on related pairs from `F`, `κ` gives
`ι` (sufficient; the exact condition is that every `b` in the left side has some `ι`-partner in `F`). -/
theorem qualify_image_le {Rel : A → B → Prop} {F : A → Prop} {ι : Qualification A}
    {κ : Qualification B} (h : ∀ a b, F a → Rel a b → κ b → ι a) :
    qualify (image Rel F) κ ≤ image Rel (qualify F ι) := by
  rintro b ⟨⟨a, ha, hr⟩, hκ⟩
  exact ⟨a, ⟨ha, h a b ha hr hκ⟩, hr⟩

/-- **Record commutation.** If the two interpretations agree on related pairs from `F`, qualifying
commutes with corresponding. -/
theorem image_qualify_comm {Rel : A → B → Prop} {F : A → Prop} {ι : Qualification A}
    {κ : Qualification B} (h : ∀ a b, F a → Rel a b → (ι a ↔ κ b)) :
    image Rel (qualify F ι) = qualify (image Rel F) κ :=
  le_antisymm (image_qualify_le fun a b ha hr => (h a b ha hr).mp)
    (qualify_image_le fun a b ha hr => (h a b ha hr).mpr)

/-- The image is always covered backward by its source. -/
theorem coveredBy_image (Rel : A → B → Prop) (F : A → Prop) : CoveredBy Rel F (image Rel F) :=
  fun _ hb => hb

/-! ## §6 Partial questions and subjects -/

/-- A question expressed only where `ex` holds: its verdict is taken on the expressed part of the
family; the inapplicable part receives no answer. -/
def Expressed (G : B → Prop) (ex : B → Prop) : B → Prop := fun b => G b ∧ ex b

/-- **Subject correspondence relative to accounts.** `Sub a b s t`: in the related pair `(a, b)` the
first-side subject `s` corresponds to the second-side subject `t`. A subject-level question transfers
for the pair when it agrees on corresponding subjects. -/
def SubjAgree {S : Type w} {T : Type x} (Sub : A → B → S → T → Prop) (hold : A → S → Prop)
    (hold' : B → T → Prop) (a : A) (b : B) : Prop :=
  ∀ s t, Sub a b s t → (hold a s ↔ hold' b t)

/-- **Aggregated subject agreement (some part).** For the related pair, the first-side subject `s` has
the property exactly when some corresponding second-side subject has it. -/
def SubjAgreeSome {S : Type w} {T : Type x} (Sub : A → B → S → T → Prop) (hold : A → S → Prop)
    (hold' : B → T → Prop) (a : A) (b : B) : Prop :=
  ∀ s, (hold a s ↔ ∃ t, Sub a b s t ∧ hold' b t)

end Transport

/-! ## §7 Separating controls and tempting false transports -/

namespace Examples

/-- **Control 1: account variation at fixed distinctions.** One account type (`Bool`: does the primitive
link hold?), every question expressible in both accounts. The full family has mixed answers; a record
removes one account and the answer is entailed. The account type, the questions and the subjects are
unchanged: only the family changed. -/
theorem account_variation :
    MixedAnswers (fun _ : Bool => True) (fun b => b = true) ∧
      Entailed (qualify (fun _ : Bool => True) (fun b => b = true)) (fun b => b = true) :=
  ⟨⟨⟨true, trivial, rfl⟩, ⟨false, trivial, Bool.false_ne_true⟩⟩,
    ⟨⟨true, trivial, rfl⟩, fun _ h => h.2⟩⟩

/-- Coarse subjects: one whole. -/
inductive CS | wall
  deriving DecidableEq

/-- Fine subjects: two named constituents of what the coarse description treats as one whole. -/
inductive FS | surface | cavity
  deriving DecidableEq

/-- The subject correspondence of the single related pair: the whole corresponds to each part. -/
def subWall : Unit → Unit → CS → FS → Prop := fun _ _ _ _ => True

/-- **Control 2: distinction variation with the accounts held fixed.** One coarse account and one fine
account, related by the bijection `Unit ≃ Unit`; the coarse family and the fine family are each the one
account, so no account is removed or split. The distinctions change: the one coarse subject corresponds to
two distinct fine subjects. The fine subject question "is the cavity the subject with property `p`"
(true of `cavity`, false of `surface`) has **no** coarse subject reading under per-correspondent agreement
(`SubjAgree`): the coarse description cannot state it under that reading. (The aggregated reading "some part has `p`" is statable:
`distinction_variation_aggregated`.) -/
theorem distinction_variation :
    (∀ a b : Unit, (fun _ _ => True : Unit → Unit → Prop) a b) ∧
      Covers (fun _ _ => True : Unit → Unit → Prop) (fun _ => True) (fun _ => True) ∧
      CoveredBy (fun _ _ => True : Unit → Unit → Prop) (fun _ => True) (fun _ => True) ∧
      subWall () () .wall .surface ∧ subWall () () .wall .cavity ∧ FS.surface ≠ FS.cavity ∧
      ¬ ∃ hold : Unit → CS → Prop, SubjAgree subWall hold (fun _ t => t = .cavity) () () := by
  refine ⟨fun _ _ => trivial, fun _ _ => ⟨(), trivial, trivial⟩, fun _ _ => ⟨(), trivial, trivial⟩,
    trivial, trivial, by decide, ?_⟩
  rintro ⟨hold, h⟩
  have h1 := h .wall .surface trivial
  have h2 := h .wall .cavity trivial
  exact absurd (h1.mp (h2.mpr rfl)) (by decide)

/-- With the aggregated reading, the coarse question "some part of the wall has `p`" is statable and
agrees with the fine one. -/
theorem distinction_variation_aggregated :
    SubjAgreeSome subWall (fun _ _ => True) (fun _ t => t = .cavity) () () :=
  fun _ => ⟨fun _ => ⟨.cavity, trivial, rfl⟩, fun _ => trivial⟩

/-- Fine accounts for controls 3–5: the cavity is absent, present and damp, present and dry. -/
inductive FA | noCav | damp | dry
  deriving DecidableEq

/-- One coarse account, related to every fine account. -/
def relAll : FA → Unit → Prop := fun _ _ => True

/-- "There is a cavity" (expressible everywhere). -/
abbrev hasCav : FA → Prop := fun a => a ≠ .noCav

/-- "The cavity air is damp": expressible only where there is a cavity. -/
abbrev isDamp : FA → Prop := fun a => a = .damp

/-- The fine family with a cavity. -/
def Fcav : FA → Prop := fun a => a = .damp ∨ a = .dry

/-- **Control 3: one coarse account, two fine accounts, no favorite witness.** The informative part is
that the fine question "damp" is mixed and has no coarse reading at all (`no_reading_of_split`). The
transfer of "there is a cavity" over `Fcav` (via `status_of_related`) is definitional here: the coarse
question is constantly true and `Fcav` excludes `noCav` by definition; it is included only to show the
transfer applying to a one-to-many relation. -/
theorem coarse_settled_fine_mixed :
    Entailed (fun _ : Unit => True) (fun _ => True) ∧ Entailed Fcav hasCav ∧
      MixedAnswers Fcav isDamp ∧ ¬ Readable relAll Fcav (fun _ => True) isDamp := by
  have hag : Agree relAll Fcav (fun _ => True) hasCav (fun _ => True) := by
    intro a b ha _ _
    simp only [hasCav, iff_true]
    rcases ha with rfl | rfl <;> decide
  have hcov : Covers relAll Fcav (fun _ => True) := fun _ _ => ⟨(), trivial, trivial⟩
  have hcov' : CoveredBy relAll Fcav (fun _ => True) := fun _ _ => ⟨.damp, Or.inl rfl, trivial⟩
  have hE : Entailed (fun _ : Unit => True) (fun _ => True) := ⟨⟨(), trivial⟩, fun _ _ => trivial⟩
  refine ⟨hE, ((status_of_related hcov hcov' hag).2.1).mpr hE,
    ⟨⟨.damp, Or.inl rfl, rfl⟩, ⟨.dry, Or.inr rfl, by decide⟩⟩, ?_⟩
  exact no_reading_of_split (b := ()) (Or.inl rfl) (Or.inr rfl) trivial trivial trivial rfl (by decide)

/-- **Control 4: applicability depends on the account.** Over all three fine accounts, the cavity is
present in some and absent in one; the damp question is expressed (`hasCav`) only in two. -/
theorem applicability_depends_on_account :
    MixedAnswers (fun _ : FA => True) hasCav ∧
      MixedAnswers (Expressed (fun _ : FA => True) hasCav) isDamp := by
  refine ⟨⟨⟨.damp, trivial, by decide⟩, ⟨.noCav, trivial, fun h => h rfl⟩⟩,
    ⟨⟨.damp, ⟨trivial, by decide⟩, rfl⟩, ⟨.dry, ⟨trivial, by decide⟩, by decide⟩⟩⟩

/-- **Assigning an answer where the question is not expressed decides the verdict arbitrarily.** On the
fine family `{noCav, damp}` the damp question is entailed on its expressed part; totalizing it by
"inapplicable means damp" makes it entailed on the whole family, totalizing by "inapplicable means
not damp" makes it mixed. The verdict then records the totalizing choice, not the accounts. -/
theorem totalization_decides_verdict :
    let F : FA → Prop := fun a => a = .noCav ∨ a = .damp
    Entailed (Expressed F hasCav) isDamp ∧
      Entailed F (fun a => hasCav a → isDamp a) ∧ MixedAnswers F (fun a => hasCav a ∧ isDamp a) := by
  intro F
  refine ⟨⟨⟨.damp, Or.inr rfl, by decide⟩, ?_⟩, ⟨⟨.damp, Or.inr rfl⟩, ?_⟩,
    ⟨⟨.damp, Or.inr rfl, by decide, rfl⟩, ⟨.noCav, Or.inl rfl, fun h => h.1 rfl⟩⟩⟩
  · rintro a ⟨ha, hc⟩
    rcases ha with rfl | rfl
    · exact absurd rfl hc
    · rfl
  · rintro a ha hc
    rcases ha with rfl | rfl
    · exact absurd rfl hc
    · rfl

/-- **False transport 1: agreement without forward coverage.** The coarse family `{()}` entails the
coarse question; agreement holds on every related pair; but the fine account `noCav` has no coarse
partner (forward coverage `Covers` fails) and the fine question fails there: the sound direction of
`sound_of_covers` needs forward coverage. -/
theorem agreement_without_coverage :
    let Rel : FA → Unit → Prop := fun a _ => a ≠ .noCav
    let F : FA → Prop := fun _ => True
    Agree Rel F (fun _ => True) hasCav (fun _ => True) ∧
      Entailed (fun _ : Unit => True) (fun _ => True) ∧ ¬ Entailed F hasCav ∧
      ¬ Covers Rel F (fun _ => True) := by
  intro Rel F
  refine ⟨fun a _ _ _ hr => ⟨fun _ => trivial, fun _ => hr⟩, ⟨⟨(), trivial⟩, fun _ _ => trivial⟩,
    fun h => h.2 .noCav trivial rfl, fun h => ?_⟩
  obtain ⟨_, _, hr⟩ := h .noCav trivial
  exact hr rfl

/-- **False transport 2: coverage without agreement.** Both coverages hold for `relAll`, yet the
coarse "yes" does not give the fine "damp": agreement on related pairs is missing. -/
theorem coverage_without_agreement :
    Covers relAll Fcav (fun _ => True) ∧ CoveredBy relAll Fcav (fun _ => True) ∧
      Entailed (fun _ : Unit => True) (fun _ => True) ∧ ¬ Entailed Fcav isDamp := by
  refine ⟨fun _ _ => ⟨(), trivial, trivial⟩, fun _ _ => ⟨.damp, Or.inl rfl, trivial⟩,
    ⟨⟨(), trivial⟩, fun _ _ => trivial⟩, fun h => ?_⟩
  exact absurd (h.2 .dry (Or.inr rfl)) (by decide)

/-- **False transport 3a: reading an expressible record as no restriction.** Two coarse accounts
(`false`, `true`) correspond to the fine accounts `damp`, `dry` respectively. Read coarsely as no
restriction, the fine record "damp" makes qualify-then-correspond keep only `false` while
correspond-then-qualify keeps both. In this bijective model the record **is** expressible coarsely
(`c = false` makes the orders agree, `image_qualify_comm`), so the loss here is the chosen reading. -/
theorem no_restriction_reading_loses :
    let Rel : FA → Bool → Prop := fun a c => (a = .damp ∧ c = false) ∨ (a = .dry ∧ c = true)
    image Rel (qualify Fcav isDamp) true = False ∧ qualify (image Rel Fcav) (fun _ => True) true := by
  intro Rel
  refine ⟨propext ⟨?_, False.elim⟩, ⟨.dry, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩, trivial⟩
  rintro ⟨a, ⟨-, hd⟩, hr⟩
  rcases hr with ⟨-, h⟩ | ⟨rfl, -⟩
  · exact Bool.noConfusion h
  · exact FA.noConfusion hd

/-- **False transport 3b: a genuinely inexpressible record.** One coarse account corresponds to the
two fine accounts `damp` and `dry` (a split). The fine record "damp" selects one of them. No coarse
interpretation `ι` of the record makes qualify-then-correspond (coarse to fine) equal correspond-then-
qualify: the coarse description cannot state the record at all. -/
theorem unexpressed_record_loses : ∀ ι : Qualification Unit,
    image (fun (_ : Unit) (f : FA) => f = .damp ∨ f = .dry) (qualify (fun _ => True) ι) ≠
      qualify (image (fun (_ : Unit) (f : FA) => f = .damp ∨ f = .dry) (fun _ => True)) isDamp := by
  intro ι h
  by_cases hι : ι ()
  · have : (image (fun (_ : Unit) (f : FA) => f = .damp ∨ f = .dry) (qualify (fun _ => True) ι)) .dry :=
      ⟨(), ⟨trivial, hι⟩, Or.inr rfl⟩
    rw [h] at this; exact absurd this.2 (by decide)
  · have : (qualify (image (fun (_ : Unit) (f : FA) => f = .damp ∨ f = .dry) (fun _ => True)) isDamp) .damp :=
      ⟨⟨(), trivial, Or.inl rfl⟩, rfl⟩
    rw [← h] at this; obtain ⟨_, ⟨_, h2⟩, _⟩ := this; exact hι h2

/-- **False transport 4: disagreeing interpretations.** The same record token is read as "damp" finely
and as "the coarse account is `true`" coarsely, while `damp` corresponds to `false`. Qualify-then-
correspond keeps `false`; correspond-then-qualify does not. -/
theorem disagreeing_record :
    let Rel : FA → Bool → Prop := fun a c => (a = .damp ∧ c = false) ∨ (a = .dry ∧ c = true)
    image Rel (qualify Fcav isDamp) false ∧ ¬ qualify (image Rel Fcav) (fun c => c = true) false := by
  intro Rel
  exact ⟨⟨.damp, ⟨Or.inl rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, fun h => Bool.noConfusion h.2⟩

/-- **Possibility needs forward coverage.** The fine account `damp` has no coarse partner; "damp" is
possible finely, its coarse counterpart (constantly false) is not possible. -/
theorem possible_needs_covers :
    let Rel : FA → Unit → Prop := fun a _ => a ≠ .damp
    ImpliesOn Rel Fcav (fun _ => True) isDamp (fun _ => False) ∧ Grain.Possible Fcav isDamp ∧
      ¬ Grain.Possible (fun _ : Unit => True) (fun _ => False) := by
  intro Rel
  refine ⟨fun a _ _ _ hr hd => hr hd, ⟨.damp, Or.inl rfl, rfl⟩, fun ⟨_, _, h⟩ => h⟩

/-- **Entailment along backward coverage needs an inhabited target.** With an empty target family the
coverage premise holds vacuously (as does per-pair implication) and the conclusion fails. -/
theorem entailed_needs_inhabited :
    CoveredBy (fun _ _ => True : Unit → Unit → Prop) (fun _ => True) (fun _ => False) ∧
      Entailed (fun _ : Unit => True) (fun _ => True) ∧ ¬ Entailed (fun _ : Unit => False) (fun _ => True) :=
  ⟨fun _ h => h.elim, ⟨⟨(), trivial⟩, fun _ _ => trivial⟩, fun h => h.1.elim (fun _ h => h)⟩

/-- **The sound direction needs an inhabited source.** With an empty source family forward coverage and
agreement hold vacuously and the conclusion fails. -/
theorem sound_needs_inhabited :
    Covers (fun _ _ => True : Unit → Unit → Prop) (fun _ => False) (fun _ => True) ∧
      Entailed (fun _ : Unit => True) (fun _ => True) ∧ ¬ Entailed (fun _ : Unit => False) (fun _ => True) :=
  ⟨fun _ h => h.elim, ⟨⟨(), trivial⟩, fun _ _ => trivial⟩, fun h => h.1.elim (fun _ h => h)⟩

/-- **False transport 5: same name, not same subject.** Two accounts correspond. Both descriptions
use one subject type `Bool` for their named subjects, and the warranted subject correspondence for the
pair swaps the names. The answer about the "same-named" subject `false` differs across the pair, while
the answers coincide on corresponding subjects. Account correspondence, subject correspondence and
coincidence of answers are three different facts. -/
theorem same_name_not_same_subject :
    let Sub : Unit → Unit → Bool → Bool → Prop := fun _ _ s t => t = !s
    let hold : Unit → Bool → Prop := fun _ s => s = false
    let hold' : Unit → Bool → Prop := fun _ t => t = true
    (fun _ _ => True : Unit → Unit → Prop) () () ∧ SubjAgree Sub hold hold' () () ∧
      ¬ (hold () false ↔ hold' () false) := by
  intro Sub hold hold'
  refine ⟨trivial, ?_, fun h => Bool.noConfusion (h.mp rfl)⟩
  intro s t hst
  subst hst
  cases s <;> simp [hold, hold']

end Examples

end CascadeGen9.BookI.Correspondence
