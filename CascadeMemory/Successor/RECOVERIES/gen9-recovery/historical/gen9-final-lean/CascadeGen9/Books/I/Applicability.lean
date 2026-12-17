import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Correspondence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Orders

/-!
# Book I · Applicability, applicable answers and witnesses across a correspondence (2March07)

STATUS: 2March07 Steward construction, proposed, **not seated**, not self-accepted. Additive: imports
Book I `Correspondence` (2March05) and `Orders` (1March08); neither is modified. No membership, route,
location, state, time or physical law enters. Placed in Book I because every statement uses only
families of accounts, qualifications, a relation between account types and the inherited four statuses.

## Question (B1-R29)

A **partial question** on an account type is a pair `(app, φ)`: `app a` says the question applies in
account `a` (for a question about a named subject: the subject is present, named, in `a`), and `φ a` is
the answer, read only where `app a` holds. Across a warranted correspondence `R : A → E → Prop` between
the account types of two choices of distinctions, when do (i) applicability, (ii) the answer on the
applicable accounts and (iii) a particular bearer witness transport?

## Four outcomes kept apart

For one account and one named subject: **absent** (`¬ app a`, the subject is nameable on this side and
not present in this account); **negative** (`app a ∧ ¬ φ a`); **positive** (`app a ∧ φ a`). Across a
relation, the subject `s` is **unnamed** at a related pair when no second-side subject corresponds to it
(`NamedAt` fails for the subject correspondence `Sub`). Unnamed and absent coincide at the level of
applicability predicates (both give an applicability that holds nowhere), so the distinction is carried by
the subject correspondence: a target applicability is **admissible** for `s` only where `s` is named
(`AdmissibleFor`), an unnamed subject admits only the empty target question
(`admissible_none_of_unnamed`), and it blocks every applicability transport from an applicable source
(`unnamed_blocks_transport`); for an absent subject the target question exists and its report is "no
applicable account" (`Examples.unnamed_vs_absent`). The transport theorems below take a target applicability as given and
do not themselves require admissibility; `report_of_subject` uses an admissible one automatically
(`admissible_of_subject`), while a bare use of `report_of_related` must check it. An **unopened** inquiry
has no family; nothing here
assigns it a status. The family
report is a pair: the status of `app` on `G` (applicability profile) and the status of `φ` on `G ⊓ app`
(`NoneApplicable`, `AppEntailed`, `AppExcluded`, `AppMixed`; the first, second and third are
`Orders.AppEntailed`/`AppExcluded` with the explicit nonempty applicable family `G ⊓ app`).

## Results

1. **Totalization: exactly which verdicts change** (§1). Reading an absent subject as "no" (`totNo`) or as
   "yes" (`totYes`) preserves the applicable entailment and exclusion verdicts for every answer **iff
   every account of the family applies** (`totNo_faithful_iff`, `totYes_faithful_iff`); when every account
   applies, both dummies also preserve mixed answers (`total_agree_of_all_applicable`). Otherwise: entailed-among-applicable becomes mixed under "absent = no"
   (`appEntailed_totNo_mixed`), excluded-among-applicable becomes mixed under "absent = yes"
   (`appExcluded_totYes_mixed`), and **no applicable account** becomes a decided verdict whose value is the
   dummy's: excluded under "no", entailed under "yes" (`noneApplicable_dummy_decides`). These are the
   general forms of the 2March05/1March08 controls `totalization_decides_verdict` and
   `inapplicable_not_no`.
2. **One coarse account, several fine partners** (§2). A fine partial question has a partial reading on the
   other side exactly when co-related partners agree on applicability and, where both apply, on the answer
   (`partialReadable_iff`; the applicability half calls `Correspondence.readable_iff_cofiber_constant`). A
   split on applicability alone blocks it (`not_partialReadable_of_app_split`) even when the totalized
   question is readable (`Examples.totalization_manufactures_reading`). **Caution:** the positive direction
   only asserts that *some* second-side predicates exist; the witness built in its proof is read off the
   source family (the pattern of `Orders.fiat_reading_agrees`) and is no warrant for a target question.
   Used here only negatively. An unnamed subject can be partially readable in this weak sense
   (`Examples.unnamed_vs_absent`); admissibility (above) excludes that reading.
3. **Two-way transport of the full report** (§3, `report_of_related`): with both coverages, applicability
   agreement on related pairs, and answer agreement on related pairs where the first side applies, all
   four statuses of applicability **and** all four statuses of the answer among applicable accounts
   coincide. Proof: `Correspondence.status_of_related` is **called twice**, once on the families and
   once on the applicable subfamilies, whose coverages are derived (`covers_app`, `coveredBy_app`). The
   subject-level form (`report_of_subject`) takes presence agreement of `s` and a fixed `t` as a premise
   and derives the answer agreement from `Correspondence.SubjAgree` (stronger than needed: it constrains
   all corresponding subjects). Totalizing first defeats this: `Examples.totalized_transport_spurious`
   satisfies every premise of `status_of_related` for "absent = yes" and transports an entailed verdict to
   a target where no account applies.
4. **Applicable in only some partners** (§4). One-way presence breaks the backward transfer:
   `Examples.partial_presence` has both coverages, the fine-to-coarse presence implication and answer
   agreement where the fine subject is present, and yet the fine answer is entailed among applicable
   accounts while the coarse one is mixed. `appEntailed_backward` states the one-way transfer with a
   sufficient restricted coverage premise. `Examples.unnamed_not_negative`: no applicable account on the
   target (whether from absence or unnamedness, which this predicate-level example does not distinguish)
   is not a negative answer, though "absent = no" turns it into "excluded".
5. **Applicability transports exactly as a record** (§5). Restricting by applicability then redescribing,
   versus redescribing then restricting by target applicability, are Book I `Orders` order A and order B
   with `app` as the qualification, so their exact equality condition is `Orders.orders_eq_iff`
   (`applicable_image_eq_iff`) and the uniform one is `Orders.PairAgree` (`applicable_image_forall_iff`).
   Combined with a record: uniform pair agreement of each composes (`applicable_record_uniform`, calling
   `Orders.orders_eq_of_pairAgree` twice), but **exact commutation at one family does not compose**:
   `Examples.separate_commute_joint_fails` has both separate equalities and an empty source-side
   applicable-and-recorded family while the target side keeps an account (survivor coverage must be met
   by one source passing both), so once a record is also applied, restricting by applicability before
   redescription can leave an empty family where restricting after it keeps an account.
6. **Witnesses** (§6). A common bearer witness transfers under a common subject correspondent
   (`common_witness_backward`, a call of `Correspondence.entailed_of_entailed_coveredBy`); per-pair subject
   correspondents transfer only a per-account witness (`perAccount_witness_backward`), and
   `Examples.per_pair_subject_no_common` shows no common target witness need exist. A correspondence of
   accounts alone carries no subject identity (`Correspondence.Examples.same_name_not_same_subject`).

**Jointly read records.** The chosen query reads presence and answer from one subject in one account; no
jointly read record enters, so `Readings.image_jointQ_comm` is not needed here. If applicability were itself
read from two records under one convention, its qualification would be `Readings.jointQ`, and
`image_jointQ_comm` would apply only under its own per-reading premise, which it **requires** and does not
supply. §5's separate-versus-joint failure is a different phenomenon: survivor coverage for an intersection
of two qualifications, not reading coherence (`Readings.Examples.redescription_needs_reading_map`).

What is **not** claimed: any warrant for `R`, for the presence predicates or for a subject
correspondence; any physical meaning of "present". These are premises of every use.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Applicability

open Cascade.QuestionStatus CascadeGen9.BookI.Records CascadeGen9.BookI.Correspondence
  CascadeGen9.BookI.Orders

universe u v w x

/-! ## §1 The applicability report and totalization -/

section Report

variable {σ : Type u}

/-- No account of the family applies (the family itself may be inhabited). -/
def NoneApplicable (G app : σ → Prop) : Prop := Inconsistent (G ⊓ app)

/-- Mixed answers among the applicable accounts. -/
def AppMixed (G app φ : σ → Prop) : Prop := MixedAnswers (G ⊓ app) φ

/-- Totalization reading an absent subject as "no". -/
def totNo (app φ : σ → Prop) : σ → Prop := fun s => app s ∧ φ s

/-- Totalization reading an absent subject as "yes". -/
def totYes (app φ : σ → Prop) : σ → Prop := fun s => app s → φ s

/-- **When every account applies, both totalizations are faithful** for all three answer statuses. -/
theorem total_agree_of_all_applicable {G app φ : σ → Prop} (hall : ∀ s, G s → app s) :
    (Entailed G (totNo app φ) ↔ AppEntailed G app φ) ∧
      (Excluded G (totNo app φ) ↔ AppExcluded G app φ) ∧
      (MixedAnswers G (totNo app φ) ↔ AppMixed G app φ) ∧
      (Entailed G (totYes app φ) ↔ AppEntailed G app φ) ∧
      (Excluded G (totYes app φ) ↔ AppExcluded G app φ) ∧
      (MixedAnswers G (totYes app φ) ↔ AppMixed G app φ) := by
  have hG : (G ⊓ app) = G := funext fun s => propext ⟨fun h => h.1, fun hs => ⟨hs, hall s hs⟩⟩
  obtain ⟨e1, x1, m1⟩ := status_congr (F := G) (φ := totNo app φ) (ψ := φ)
    (fun s hs => ⟨fun h => h.2, fun hφ => ⟨hall s hs, hφ⟩⟩)
  obtain ⟨e2, x2, m2⟩ := status_congr (F := G) (φ := totYes app φ) (ψ := φ)
    (fun s hs => ⟨fun h => h (hall s hs), fun hφ _ => hφ⟩)
  simp only [AppEntailed, AppExcluded, AppMixed, hG]
  exact ⟨e1, x1, m1, e2, x2, m2⟩

/-- **Entailed among the applicable accounts becomes mixed** when an inapplicable account of the family
is read as "no". -/
theorem appEntailed_totNo_mixed {G app φ : σ → Prop} (h : AppEntailed G app φ)
    (hin : ∃ s, G s ∧ ¬ app s) : MixedAnswers G (totNo app φ) := by
  obtain ⟨⟨s, hs, ha⟩, hall⟩ := h
  obtain ⟨t, ht, hna⟩ := hin
  exact ⟨⟨s, hs, ha, hall s ⟨hs, ha⟩⟩, ⟨t, ht, fun h => hna h.1⟩⟩

/-- **Excluded among the applicable accounts becomes mixed** when an inapplicable account is read as
"yes". -/
theorem appExcluded_totYes_mixed {G app φ : σ → Prop} (h : AppExcluded G app φ)
    (hin : ∃ s, G s ∧ ¬ app s) : MixedAnswers G (totYes app φ) := by
  obtain ⟨⟨s, hs, ha⟩, hall⟩ := h
  obtain ⟨t, ht, hna⟩ := hin
  exact ⟨⟨t, ht, fun ha' => (hna ha').elim⟩, ⟨s, hs, fun h => hall s ⟨hs, ha⟩ (h ha)⟩⟩

/-- **No applicable account becomes a decided verdict, and the dummy decides which.** On an inhabited
family with no applicable account, "absent = no" gives excluded and "absent = yes" gives entailed. -/
theorem noneApplicable_dummy_decides {G app φ : σ → Prop} (hG : ∃ s, G s)
    (h : NoneApplicable G app) : Excluded G (totNo app φ) ∧ Entailed G (totYes app φ) :=
  ⟨⟨hG, fun s hs hp => h ⟨s, hs, hp.1⟩⟩, ⟨hG, fun s hs ha => (h ⟨s, hs, ha⟩).elim⟩⟩

/-- **Exact criterion for "absent = no".** The totalized entailment and exclusion verdicts agree with the
applicable verdicts for every answer exactly when every account of the family applies. -/
theorem totNo_faithful_iff {G app : σ → Prop} :
    (∀ φ : σ → Prop, (Entailed G (totNo app φ) ↔ AppEntailed G app φ) ∧
        (Excluded G (totNo app φ) ↔ AppExcluded G app φ)) ↔ ∀ s, G s → app s := by
  constructor
  · intro h t ht
    by_contra hna
    by_cases hs : ∃ s, G s ∧ app s
    · obtain ⟨s, hs, ha⟩ := hs
      have hA : AppEntailed G app (fun _ => True) := ⟨⟨s, hs, ha⟩, fun _ _ => trivial⟩
      exact hna (((h fun _ => True).1.mpr hA).2 t ht).1
    · have hx : Excluded G (totNo app (fun _ => True)) :=
        ⟨⟨t, ht⟩, fun s hs' hp => hs ⟨s, hs', hp.1⟩⟩
      obtain ⟨⟨s, hs', ha⟩, -⟩ := (h fun _ => True).2.mp hx
      exact hs ⟨s, hs', ha⟩
  · intro hall φ
    obtain ⟨e, x, -⟩ := total_agree_of_all_applicable (φ := φ) hall
    exact ⟨e, x⟩

/-- **Exact criterion for "absent = yes"**, the dual of `totNo_faithful_iff`. -/
theorem totYes_faithful_iff {G app : σ → Prop} :
    (∀ φ : σ → Prop, (Entailed G (totYes app φ) ↔ AppEntailed G app φ) ∧
        (Excluded G (totYes app φ) ↔ AppExcluded G app φ)) ↔ ∀ s, G s → app s := by
  constructor
  · intro h t ht
    by_contra hna
    by_cases hs : ∃ s, G s ∧ app s
    · obtain ⟨s, hs, ha⟩ := hs
      have hX : AppExcluded G app (fun _ => False) := ⟨⟨s, hs, ha⟩, fun _ _ h => h⟩
      exact ((h fun _ => False).2.mpr hX).2 t ht (fun ha' => (hna ha').elim)
    · have he : Entailed G (totYes app (fun _ => False)) :=
        ⟨⟨t, ht⟩, fun s hs' ha => hs ⟨s, hs', ha⟩⟩
      obtain ⟨⟨s, hs', ha⟩, -⟩ := (h fun _ => False).1.mp he
      exact hs ⟨s, hs', ha⟩
  · intro hall φ
    obtain ⟨-, -, -, e, x, -⟩ := total_agree_of_all_applicable (φ := φ) hall
    exact ⟨e, x⟩

end Report

/-! ## §2 Several partners: partial readability -/

section Readable

variable {A : Type u} {E : Type v}

/-- A partial question `(app, φ)` on the first side is **partially readable** on the second side when
some partial question there agrees with it on applicability on related pairs and on the answer on related
pairs where the first side applies. -/
def PartialReadable (R : A → E → Prop) (F : A → Prop) (G : E → Prop) (app φ : A → Prop) : Prop :=
  ∃ app' φ' : E → Prop, Agree R F G app app' ∧ ∀ a e, F a → G e → R a e → app a → (φ a ↔ φ' e)

/-- **Partial readability is cofiber constancy of applicability and of the applicable answer.** The
`←` direction only asserts existence: its witness is read off the source family and is no warrant for a
target question (compare `Orders.fiat_reading_agrees`). -/
theorem partialReadable_iff (R : A → E → Prop) (F : A → Prop) (G : E → Prop) (app φ : A → Prop) :
    PartialReadable R F G app φ ↔
      (∀ a a' e, F a → F a' → G e → R a e → R a' e → (app a ↔ app a')) ∧
        (∀ a a' e, F a → F a' → G e → R a e → R a' e → app a → app a' → (φ a ↔ φ a')) := by
  constructor
  · rintro ⟨app', φ', hA, hφ⟩
    exact ⟨fun a a' e ha ha' he hr hr' => (hA a e ha he hr).trans (hA a' e ha' he hr').symm,
      fun a a' e ha ha' he hr hr' hp hp' =>
        (hφ a e ha he hr hp).trans (hφ a' e ha' he hr' hp').symm⟩
  · rintro ⟨hc, hφ⟩
    obtain ⟨app', hA⟩ := (readable_iff_cofiber_constant R F G app).mpr hc
    refine ⟨app', fun e => ∃ a, F a ∧ R a e ∧ app a ∧ φ a, hA,
      fun a e ha he hr hp => ⟨fun h => ⟨a, ha, hr, hp, h⟩, ?_⟩⟩
    rintro ⟨a', ha', hr', hp', h'⟩
    exact (hφ a a' e ha ha' he hr hr' hp hp').mpr h'

/-- **A split on applicability blocks a partial reading**, whatever the answers. -/
theorem not_partialReadable_of_app_split {R : A → E → Prop} {F : A → Prop} {G : E → Prop}
    {app φ : A → Prop} {a₁ a₂ : A} {e : E} (h₁ : F a₁) (h₂ : F a₂) (he : G e) (r₁ : R a₁ e)
    (r₂ : R a₂ e) (hp₁ : app a₁) (hp₂ : ¬ app a₂) : ¬ PartialReadable R F G app φ := by
  rw [partialReadable_iff]
  rintro ⟨hc, -⟩
  exact hp₂ ((hc a₁ a₂ e h₁ h₂ he r₁ r₂).mp hp₁)

end Readable

/-! ## §3 Two-way transport of the full report -/

section Transport

variable {A : Type u} {E : Type v}

/-- Forward coverage of the applicable subfamilies, from forward coverage and applicability agreement. -/
theorem covers_app {R : A → E → Prop} {F app : A → Prop} {G app' : E → Prop}
    (hcov : Covers R F G) (hA : Agree R F G app app') : Covers R (F ⊓ app) (G ⊓ app') := by
  rintro a ⟨ha, hp⟩
  obtain ⟨e, he, hr⟩ := hcov a ha
  exact ⟨e, ⟨he, (hA a e ha he hr).mp hp⟩, hr⟩

/-- Backward coverage of the applicable subfamilies, from backward coverage and applicability
agreement. -/
theorem coveredBy_app {R : A → E → Prop} {F app : A → Prop} {G app' : E → Prop}
    (hcov' : CoveredBy R F G) (hA : Agree R F G app app') : CoveredBy R (F ⊓ app) (G ⊓ app') := by
  rintro e ⟨he, hp⟩
  obtain ⟨a, ha, hr⟩ := hcov' e he
  exact ⟨a, ⟨ha, (hA a e ha he hr).mpr hp⟩, hr⟩

/-- **Two-way transport of the applicability profile and of the applicable answers.** Calls
`Correspondence.status_of_related` on the families and again on the applicable subfamilies. -/
theorem report_of_related {R : A → E → Prop} {F app φ : A → Prop} {G app' φ' : E → Prop}
    (hcov : Covers R F G) (hcov' : CoveredBy R F G) (hA : Agree R F G app app')
    (hφ : ∀ a e, F a → G e → R a e → app a → (φ a ↔ φ' e)) :
    ((Inconsistent F ↔ Inconsistent G) ∧ (Entailed F app ↔ Entailed G app') ∧
        (Excluded F app ↔ Excluded G app') ∧ (MixedAnswers F app ↔ MixedAnswers G app')) ∧
      ((NoneApplicable F app ↔ NoneApplicable G app') ∧
        (AppEntailed F app φ ↔ AppEntailed G app' φ') ∧
        (AppExcluded F app φ ↔ AppExcluded G app' φ') ∧ (AppMixed F app φ ↔ AppMixed G app' φ')) :=
  ⟨status_of_related hcov hcov' hA,
    status_of_related (covers_app hcov hA) (coveredBy_app hcov' hA)
      (fun a e ha he hr => hφ a e ha.1 he.1 hr ha.2)⟩

/-- **Subject-level form.** A named subject `s` (first side) and `t` (second side): on every related pair
of the families, `s` is present exactly when `t` is (a premise, not derived from `Sub`), presence of `s`
makes `(s, t)` corresponding subjects of the pair, and the property agrees on corresponding subjects
(`Correspondence.SubjAgree`, which constrains every corresponding pair and is stronger than needed). Then
the full report of "does `s` have the property" transports to that of "does `t` have it". -/
theorem report_of_subject {R : A → E → Prop} {F : A → Prop} {G : E → Prop} {S : Type w} {T : Type x}
    {Sub : A → E → S → T → Prop} {pres hold : A → S → Prop} {pres' hold' : E → T → Prop} {s : S}
    {t : T} (hcov : Covers R F G) (hcov' : CoveredBy R F G)
    (hpres : ∀ a e, F a → G e → R a e → (pres a s ↔ pres' e t))
    (hsub : ∀ a e, F a → G e → R a e → pres a s → Sub a e s t)
    (hagree : ∀ a e, F a → G e → R a e → SubjAgree Sub hold hold' a e) :
    ((Inconsistent F ↔ Inconsistent G) ∧
        (Entailed F (fun a => pres a s) ↔ Entailed G (fun e => pres' e t)) ∧
        (Excluded F (fun a => pres a s) ↔ Excluded G (fun e => pres' e t)) ∧
        (MixedAnswers F (fun a => pres a s) ↔ MixedAnswers G (fun e => pres' e t))) ∧
      ((NoneApplicable F (fun a => pres a s) ↔ NoneApplicable G (fun e => pres' e t)) ∧
        (AppEntailed F (fun a => pres a s) (fun a => hold a s) ↔
          AppEntailed G (fun e => pres' e t) (fun e => hold' e t)) ∧
        (AppExcluded F (fun a => pres a s) (fun a => hold a s) ↔
          AppExcluded G (fun e => pres' e t) (fun e => hold' e t)) ∧
        (AppMixed F (fun a => pres a s) (fun a => hold a s) ↔
          AppMixed G (fun e => pres' e t) (fun e => hold' e t))) :=
  report_of_related hcov hcov' hpres
    (fun a e ha he hr hp => hagree a e ha he hr s t (hsub a e ha he hr hp))

/-! ## §4 One-way transfer when applicability is not shared -/

/-- **Entailed among applicable accounts, from `F` to `G`**, with a sufficient restricted coverage
premise: every applicable account of `G` has an applicable partner in `F`. Calls
`Correspondence.entailed_of_entailed_coveredBy` on the applicable subfamilies. -/
theorem appEntailed_backward {R : A → E → Prop} {F app φ : A → Prop} {G app' φ' : E → Prop}
    (hcov' : CoveredBy R (F ⊓ app) (G ⊓ app'))
    (himp : ∀ a e, F a → app a → G e → app' e → R a e → φ a → φ' e)
    (hG : ∃ e, G e ∧ app' e) (h : AppEntailed F app φ) : AppEntailed G app' φ' :=
  entailed_of_entailed_coveredBy hcov' (fun a e ha he hr => himp a e ha.1 ha.2 he.1 he.2 hr) hG h

/-! ## §4b Naming: unnamed is not absent -/

/-- At a related pair `(a, e)` the first-side subject `s` is **named** on the second side when some
second-side subject corresponds to it. -/
def NamedAt {S : Type w} {T : Type x} (Sub : A → E → S → T → Prop) (s : S) (a : A) (e : E) : Prop :=
  ∃ u, Sub a e s u

/-- A second-side applicability `app'` is **admissible for `s`** when it holds only at accounts where `s`
is named at every related pair of the families. -/
def AdmissibleFor {S : Type w} {T : Type x} (R : A → E → Prop) (F : A → Prop) (G : E → Prop)
    (Sub : A → E → S → T → Prop) (s : S) (app' : E → Prop) : Prop :=
  ∀ a e, F a → G e → R a e → app' e → NamedAt Sub s a e

/-- **An unnamed subject admits only the empty target question.** If `s` is named at no related pair and
every account of `G` has a partner in `F`, every admissible applicability holds at no account of `G`. -/
theorem admissible_none_of_unnamed {S : Type w} {T : Type x} {R : A → E → Prop} {F : A → Prop}
    {G : E → Prop} {Sub : A → E → S → T → Prop} {s : S} {app' : E → Prop}
    (hcov' : CoveredBy R F G) (hun : ∀ a e, F a → G e → R a e → ¬ NamedAt Sub s a e)
    (hadm : AdmissibleFor R F G Sub s app') : NoneApplicable G app' := by
  rintro ⟨e, he, hp⟩
  obtain ⟨a, ha, hr⟩ := hcov' e he
  exact hun a e ha he hr (hadm a e ha he hr hp)

/-- **The subject-level transport uses an admissible target question**: under the premises of
`report_of_subject`, the target applicability "`t` is present" is admissible for `s`. -/
theorem admissible_of_subject {S : Type w} {T : Type x} {R : A → E → Prop} {F : A → Prop}
    {G : E → Prop} {Sub : A → E → S → T → Prop} {pres : A → S → Prop} {pres' : E → T → Prop} {s : S}
    {t : T} (hpres : ∀ a e, F a → G e → R a e → (pres a s ↔ pres' e t))
    (hsub : ∀ a e, F a → G e → R a e → pres a s → Sub a e s t) :
    AdmissibleFor R F G Sub s (fun e => pres' e t) :=
  fun a e ha he hr hp => ⟨t, hsub a e ha he hr ((hpres a e ha he hr).mpr hp)⟩

/-- **An unnamed subject blocks applicability transport.** With forward coverage, an applicable source
account and an admissible target applicability, applicability agreement on related pairs is impossible
when `s` is named at no related pair. -/
theorem unnamed_blocks_transport {S : Type w} {T : Type x} {R : A → E → Prop} {F app : A → Prop}
    {G app' : E → Prop} {Sub : A → E → S → T → Prop} {s : S} (hcov : Covers R F G)
    (hun : ∀ a e, F a → G e → R a e → ¬ NamedAt Sub s a e)
    (hadm : AdmissibleFor R F G Sub s app') (hsrc : ∃ a, F a ∧ app a) :
    ¬ Agree R F G app app' := by
  intro hA
  obtain ⟨a, ha, hp⟩ := hsrc
  obtain ⟨e, he, hr⟩ := hcov a ha
  exact hun a e ha he hr (hadm a e ha he hr ((hA a e ha he hr).mp hp))

/-! ## §5 Applicability as a qualification: the two orders -/

/-- **Restrict by applicability, then redescribe = redescribe, then restrict by target applicability**,
exactly under forward soundness and survivor coverage of the applicability pair (`Orders.orders_eq_iff`
with `app` as the qualification). -/
theorem applicable_image_eq_iff {R : A → E → Prop} {F app : A → Prop} {app' : E → Prop} :
    img R (qualify F app) = qualify (img R F) app' ↔
      ForwardSound R F app app' ∧ SurvivorCovered R F app app' :=
  orders_eq_iff

/-- **Uniformly in the family**, exactly when applicability agrees on every related pair
(`Orders.orders_eq_forall_iff`). -/
theorem applicable_image_forall_iff {R : A → E → Prop} {app : A → Prop} {app' : E → Prop} :
    (∀ F : A → Prop, img R (qualify F app) = qualify (img R F) app') ↔ PairAgree R app app' :=
  orders_eq_forall_iff

/-- **Record and applicability, uniform pair agreement composes.** Calls
`Orders.orders_eq_of_pairAgree` twice. -/
theorem applicable_record_uniform {R : A → E → Prop} {q app : Qualification A}
    {q' app' : Qualification E} (hq : PairAgree R q q') (ha : PairAgree R app app')
    (F : A → Prop) :
    img R (qualify (qualify F q) app) = qualify (qualify (img R F) q') app' := by
  have h1 : img R (qualify (qualify F q) app) = qualify (img R (qualify F q)) app' :=
    orders_eq_of_pairAgree ha (qualify F q)
  have h2 : img R (qualify F q) = qualify (img R F) q' := orders_eq_of_pairAgree hq F
  rw [h1, h2]

/-! ## §6 Bearer witnesses: common versus per account -/

/-- **A common bearer witness transfers backward under a common subject correspondent.** Calls
`Correspondence.entailed_of_entailed_coveredBy`. -/
theorem common_witness_backward {R : A → E → Prop} {F : A → Prop} {G : E → Prop} {S : Type w}
    {T : Type x} {has : A → S → Prop} {has' : E → T → Prop} {s : S} {t : T}
    (hcov' : CoveredBy R F G) (hG : ∃ e, G e)
    (htr : ∀ a e, F a → G e → R a e → has a s → has' e t) (h : Entailed F (fun a => has a s)) :
    Entailed G (fun e => has' e t) :=
  entailed_of_entailed_coveredBy hcov' htr hG h

/-- **Per-pair subject correspondents transfer only a per-account witness.** -/
theorem perAccount_witness_backward {R : A → E → Prop} {F : A → Prop} {G : E → Prop} {S : Type w}
    {T : Type x} {has : A → S → Prop} {has' : E → T → Prop} (τ : A → E → S → T)
    (hcov' : CoveredBy R F G) (hG : ∃ e, G e)
    (htr : ∀ a e, F a → G e → R a e → ∀ s, has a s → has' e (τ a e s))
    (h : Entailed F (fun a => ∃ s, has a s)) : Entailed G (fun e => ∃ t, has' e t) :=
  entailed_of_entailed_coveredBy hcov'
    (fun a e ha he hr ⟨s, hs⟩ => ⟨τ a e s, htr a e ha he hr s hs⟩) hG h

end Transport

/-! ## §7 Separating controls -/

namespace Examples

/-- **Totalization manufactures a reading.** Two fine accounts share one coarse partner; the subject is
present (with answer "no") in one and absent in the other. "Absent = no" is constant, hence readable, but
the partial question is not partially readable. -/
theorem totalization_manufactures_reading :
    Readable (fun (_ : Bool) (_ : Unit) => True) (fun _ => True) (fun _ => True)
        (totNo (fun a => a = true) (fun _ => False)) ∧
      ¬ PartialReadable (fun (_ : Bool) (_ : Unit) => True) (fun _ => True) (fun _ => True)
        (fun a => a = true) (fun _ => False) := by
  refine ⟨⟨fun _ => False, fun a _ _ _ _ => ⟨fun h => h.2, False.elim⟩⟩, ?_⟩
  exact not_partialReadable_of_app_split (a₁ := true) (a₂ := false) (e := ()) trivial trivial
    trivial trivial trivial rfl (by decide)

/-- Fine accounts (`true`: the fine subject is present; `false`: absent), coarse accounts (`true`,
`false`), related by equality. The coarse whole is present in both coarse accounts. -/
def pR : Bool → Bool → Prop := fun a e => a = e

/-- **Applicable in only some partners.** Both coverages hold; fine presence implies coarse presence on
related pairs; the answers agree where the fine subject is present. Yet the fine answer is entailed among
the applicable accounts while the coarse answer is mixed, because the coarse whole also applies in the
partner of the account where the fine subject is absent. -/
theorem partial_presence :
    Covers pR (fun _ => True) (fun _ => True) ∧ CoveredBy pR (fun _ => True) (fun _ => True) ∧
      (∀ a e, pR a e → a = true → True) ∧
      (∀ a e, pR a e → a = true → (True ↔ e = true)) ∧
      AppEntailed (fun _ => True) (fun a => a = true) (fun _ => True) ∧
      AppMixed (fun _ => True) (fun _ => True) (fun e => e = true) ∧
      ¬ Agree pR (fun _ => True) (fun _ => True) (fun a => a = true) (fun _ => True) := by
  refine ⟨fun a _ => ⟨a, trivial, rfl⟩, fun e _ => ⟨e, trivial, rfl⟩, fun _ _ _ _ => trivial,
    fun a e hr ha => ?_, ⟨⟨true, trivial, rfl⟩, fun _ _ => trivial⟩,
    ⟨⟨true, ⟨trivial, trivial⟩, rfl⟩, ⟨false, ⟨trivial, trivial⟩, by decide⟩⟩, ?_⟩
  · subst hr; subst ha; exact ⟨fun _ => rfl, fun _ => trivial⟩
  · intro h
    have := (h false false trivial trivial rfl).mpr trivial
    exact absurd this (by decide)

/-- **Unnamed is not negative.** The source subject is present and has the property in every account;
the target choice of distinctions cannot name it (no account applies). The target report is "no
applicable account", which "absent = no" turns into excluded. -/
theorem unnamed_not_negative :
    AppEntailed (fun (_ : Unit) => True) (fun _ => True) (fun _ => True) ∧
      NoneApplicable (fun (_ : Unit) => True) (fun _ => False) ∧
      Excluded (fun (_ : Unit) => True) (totNo (fun _ => False) (fun _ => True)) :=
  ⟨⟨⟨(), trivial, trivial⟩, fun _ _ => trivial⟩, fun ⟨_, _, h⟩ => h,
    (noneApplicable_dummy_decides ⟨(), trivial⟩ fun ⟨_, _, h⟩ => h).1⟩

/-- The one-point relation. -/
def uR : Unit → Unit → Prop := fun _ _ => True

/-- One source account related to two target accounts. -/
def uR2 : Unit → Bool → Prop := fun _ _ => True

/-- **Unnamed versus absent, across a relation.** One source account where `s` is present; two related
target accounts. *Absent:* the correspondence names `s` as the target subject `()` at both pairs, present in
`true` and absent in `false`; the target question "`()` is present" is admissible and **inhabited**, and on
the target family `{false}` it reports no applicable account. *Unnamed:* the correspondence is empty; every
admissible target applicability holds at no target account, and the inhabited `True` is not admissible,
though the weak `PartialReadable` holds with it (a fiat reading). -/
theorem unnamed_vs_absent :
    (AdmissibleFor uR2 (fun _ => True) (fun _ => True) (fun _ _ (_ : Unit) (_ : Unit) => True) ()
        (fun e => e = true) ∧ (∃ e, e = true) ∧
      NoneApplicable (fun e => e = false) (fun e => e = true)) ∧
    (¬ AdmissibleFor uR2 (fun _ => True) (fun _ => True) (fun _ _ (_ : Unit) (_ : Unit) => False) ()
        (fun _ => True) ∧
      PartialReadable uR2 (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) ∧
      ∀ app' : Bool → Prop,
        AdmissibleFor uR2 (fun _ => True) (fun _ => True) (fun _ _ (_ : Unit) (_ : Unit) => False) ()
          app' → NoneApplicable (fun _ => True) app') := by
  refine ⟨⟨fun _ _ _ _ _ _ => ⟨(), trivial⟩, ⟨true, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨e, he, hp⟩
    rw [he] at hp
    exact Bool.false_ne_true hp
  · intro h
    obtain ⟨_, hu⟩ := h () true trivial trivial trivial trivial
    exact hu
  · exact ⟨fun _ => True, fun _ => True, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
  · intro app' hadm
    exact admissible_none_of_unnamed (fun _ _ => ⟨(), trivial, trivial⟩)
      (fun _ _ _ _ _ ⟨_, h⟩ => h) hadm

/-- **Totalizing first makes the inherited transfer theorem carry a manufactured verdict.** Source: the
subject is present with the property. Target: no account applies. Under "absent = yes" both coverages and
per-pair agreement hold, so `Correspondence.status_of_related` transports the entailed verdict to the target,
while the partial target reports no applicable account and applicability agreement fails. -/
theorem totalized_transport_spurious :
    Agree uR (fun _ => True) (fun _ => True) (totYes (fun _ => True) (fun _ => True))
        (totYes (fun _ => False) (fun _ => False)) ∧
      Entailed (fun (_ : Unit) => True) (totYes (fun _ => False) (fun _ => False)) ∧
      NoneApplicable (fun (_ : Unit) => True) (fun _ => False) ∧
      ¬ Agree uR (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => False) := by
  have hag : Agree uR (fun _ => True) (fun _ => True) (totYes (fun _ => True) (fun _ => True))
      (totYes (fun _ => False) (fun _ => False)) :=
    fun _ _ _ _ _ => ⟨fun _ h => h, fun _ _ => trivial⟩
  refine ⟨hag, (status_of_related (fun _ _ => ⟨(), trivial, trivial⟩)
      (fun _ _ => ⟨(), trivial, trivial⟩) hag).2.1.mp ⟨⟨(), trivial⟩, fun _ _ _ => trivial⟩,
    fun ⟨_, _, h⟩ => h, fun h => (h () () trivial trivial trivial).mp trivial⟩

/-- Two source accounts, one target account, all related. `true` passes the record, `false` applies. -/
def sR : Bool → Unit → Prop := fun _ _ => True

/-- The record on the source side. -/
def sq : Qualification Bool := fun a => a = true

/-- Applicability on the source side. -/
def sapp : Qualification Bool := fun a => a = false

/-- **Separate exact commutation at one family does not compose.** Record and applicability each commute
with redescription on the full family, but the source-side family that is both recorded and applicable is
empty, while the target-side one keeps the target account. -/
theorem separate_commute_joint_fails :
    img sR (qualify (fun _ => True) sq) = qualify (img sR (fun _ => True)) (fun _ => True) ∧
      img sR (qualify (fun _ => True) sapp) = qualify (img sR (fun _ => True)) (fun _ => True) ∧
      ¬ (∃ e, img sR (qualify (qualify (fun _ => True) sq) sapp) e) ∧
      (∃ e, qualify (qualify (img sR (fun _ => True)) (fun _ => True)) (fun _ => True) e) := by
  refine ⟨?_, ?_, ?_, ⟨(), ⟨⟨⟨true, trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩
  · funext e; apply propext
    exact ⟨fun _ => ⟨⟨true, trivial, trivial⟩, trivial⟩, fun _ => ⟨true, ⟨trivial, rfl⟩, trivial⟩⟩
  · funext e; apply propext
    exact ⟨fun _ => ⟨⟨false, trivial, trivial⟩, trivial⟩, fun _ => ⟨false, ⟨trivial, rfl⟩, trivial⟩⟩
  · rintro ⟨e, a, ⟨⟨-, h1⟩, h2⟩, -⟩
    rw [sq] at h1; rw [sapp] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- **Per-pair subject correspondents, no common target witness.** One source account with one subject;
two target accounts, each related to it; the per-pair correspondent of the subject differs between the
two pairs. Every target account has a witness, and no target subject witnesses in both. -/
theorem per_pair_subject_no_common :
    Entailed (fun (_ : Bool) => True) (fun e => ∃ t : Bool, t = e) ∧
      ¬ ∃ t : Bool, Entailed (fun (_ : Bool) => True) (fun e => t = e) := by
  refine ⟨perAccount_witness_backward (R := fun (_ : Unit) (_ : Bool) => True) (F := fun _ => True)
      (has := fun _ (_ : Unit) => True) (has' := fun e t => t = e) (fun _ e _ => e)
      (fun _ _ => ⟨(), trivial, trivial⟩) ⟨true, trivial⟩ (fun _ _ _ _ _ _ _ => rfl)
      ⟨⟨(), trivial⟩, fun _ _ => ⟨(), trivial⟩⟩, ?_⟩
  rintro ⟨t, -, h⟩
  have h1 := h true trivial
  have h2 := h false trivial
  rw [h1] at h2
  exact absurd h2 (by decide)

end Examples

end CascadeGen9.BookI.Applicability
