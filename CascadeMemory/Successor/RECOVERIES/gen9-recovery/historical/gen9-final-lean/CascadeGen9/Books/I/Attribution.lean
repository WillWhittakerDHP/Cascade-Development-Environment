import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records

/-!
# Book I · Attribution, candidate sets, joint attribution and bearing (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated. §1–§2 restate the 1March01 r2
abstract declarations (carried excerpt, conditional candidate) inside the integrated chapter with the
same statements; §3–§7 are new in 1March04.

## Question (I04, I05, I06, I07)

When does a family of compatible accounts warrant using "the content of occurrence `o` is about
bearer `b`", what does the record bear on when the subject is unresolved, and what is lost when
attributions of two occurrences, or attribution to several bearers jointly, are summarized
separately?

## Account

* **Stipulated.** An `AttributionSetting` fixes occurrences with preserved content, candidate
  bearers at the grain, an eligibility rule, situations and an interpretive support law. A
  possibility is a situation with at most one subject per occurrence (`none`: no subject at this
  grain). These are premises; their physical warrant is case-specific.
* **Derived.** `AttributedOn F o b` (the inherited `Entailed` on the query "the subject of `o` is
  `b`") holds exactly when `F` is inhabited, covers `o`, and `b` is the only possible subject
  (`attributedOn_iff`). Each premise is necessary: an empty family, a family with an account that
  supplies no subject, and a family with a rival each defeat it (`omit_*`). A sole possible candidate
  without coverage is not an attribution (`sole_candidate_without_coverage`). Using the attribution
  to conclude something about the bearer additionally needs the law at consumption
  (`transfer_of_attributedOn`, `transfer_fails_without_law`).
* **Candidate sets** (`Cands`) are extensional readouts. Equal candidate sets need not give equal
  verdicts: equal empty sets arise from an inconsistent family and from a family whose accounts
  supply no subject (`equal_empty_cands_differ`); equal singletons arise with and without coverage
  (`equal_singleton_cands_differ`). What equal candidate sets *do* settle, and at which declared
  scope, is stated in `CascadeGen9.BookI.Agreement` (1March05).
* **Joint attribution to several bearers** is a different construction from alternative individual
  assignments: the same possible-bearer set `{a, b}` arises from both, while "`a` is among the
  subjects" is entailed in one and mixed in the other (`joint_vs_alternatives`).
* **Two occurrences.** The joint candidate set of a pair is not determined by the two individual
  candidate sets: diagonal, crossed and full families have the same marginals and entail, exclude,
  and leave open sameness of bearer (`diagonal_crossed_full`). Restricting the full family to the
  diagonal keeps both marginals (`restrict_full_to_diagonal`). The projection of the joint set is the
  marginal under coverage of the other occurrence (`proj_joint_eq_cands`), and can be strictly
  smaller without it (`proj_joint_lt_without_coverage`).
* **Bearing on a target.** A record can settle a target answer without settling its subject when
  every possible subject yields that answer through a stated correspondence and every account
  supplies a subject (`bears_on_without_attribution`; a sufficiency result). A surviving rival with
  a different consequence leaves the target mixed; it does not establish the contrary answer
  (`rival_gives_mixed_not_contrary`). Dropping coverage admits a countermodel
  (`bears_on_needs_coverage`); coverage is not claimed necessary, since a target can also be
  settled by a route that uses no attribution (1M01-E1 regression, r5 wording).
* **Joint attribution through a law (post-freeze r5, corrected r5b, completed r6).** A *member
  law* says the content is true of each subject's state; with `JointAttributedOn F o T` it transfers
  to each member of `T`. It has two premise forms: `JointLawHoldsAt F Q Law o` for the one occurrence
  consumed, with transfer `transfer_of_jointAttributedOn_at` (r6); and the stronger `JointLawHolds`,
  quantified over every occurrence, with transfer `transfer_of_jointAttributedOn` (r5). The
  all-occurrence form implies the occurrence form (`jointLawHoldsAt_of_jointLawHolds`) and is
  strictly stronger (`jointLawHolds_strictly_stronger`). A *collective law* says the
  content indicates something of the subject set as a whole. It has two premise forms:
  `CollectiveLawHoldsAt F CLaw o`, for the one occurrence consumed, with transfer
  `collective_transfer_at`; and the stronger `CollectiveLawHolds F CLaw`, quantified over every
  occurrence of every account, with transfer `collective_transfer_of_jointAttributedOn`. These are
  different interfaces, not two names for one rule: the all-occurrence form also demands the law at
  unrelated occurrences, including occurrences with no subjects. A case that consumes one occurrence
  should use the occurrence forms. Controls with one substantive member law (r5b): on the
  alternatives family `LawP` holds and the conclusion about `ca` is mixed
  (`alternatives_no_member_transfer`); on a family jointly attributed to the singleton `{ca}` the
  same law entails it (`joint_member_transfer_entailed`). That pair does not share a bearer set,
  and no account giving one occurrence both `ca` and `cb` can satisfy `LawP`. The control that
  isolates joint attribution against the same bearer set `{ca, cb}` is
  `same_bearers_member_transfer_separates` (r6, law `LawB`). In
  every transfer the law premise carries the conclusion; its warrant must come from outside the
  record, and a case must not derive it from the conclusion. The all-occurrence form implies the
  occurrence form (`collectiveLawHoldsAt_of_collectiveLawHolds`) and is strictly stronger
  (`collectiveLawHolds_strictly_stronger`) (r6, 1March05).

* **Repairs r2 (development cases).** A law stated for a domain transfers only inside it
  (`LawHoldsOn`, `transfer_of_attributedOn_scoped`, `transfer_fails_outside_scope`; F4). Joint
  possibilities carry eligibility and support, and joint attribution can now be warranted
  (`JointAttributedOn`, `jointAttributedOn_jcands`, `joint_attribution_vs_alternatives`; F9).
  Attribution read through a grain map settles the whole while each constituent stays open
  (`attributedOn_coarse_of_cands_fiber`, `coarse_attributed_fine_open`; F10).
* **Sameness excluded is not different bearers** (revision r3, pre-freeze; review F04).
  `SameBearer` requires both subjects to exist, so `Excluded F (SameBearer o₁ o₂)` holds when one
  occurrence has no subject, with no account assigning distinct bearers
  (`excluded_same_not_distinct`). "Different bearers" is the separate query `DistinctBearers`
  (both subjects present and unequal). The two verdicts coincide only under coverage of both
  occurrences on an inhabited family (`excluded_same_iff_distinct_of_covered`); a case reading
  "sameness excluded" as "different bearers" must supply that coverage.
* **World-dependent law scope** (revision r3, pre-freeze; case R1). When membership in a law's
  domain is itself uncertain (brand unknown, class unknown), the domain is indexed by the situation
  (`LawHoldsOnW`). The law transfers to an attributed bearer when membership is entailed on the
  family (`transfer_of_attributedOn_scopedW`). When membership is mixed across accounts, the transfer
  conclusion can be mixed although the scoped law holds and the attribution is warranted
  (`scope_uncertain_mixed`).

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Attribution

open Cascade.QuestionStatus

/-! ## §1 Inputs and possibilities (1March01 r2 statements) -/

/-- The inputs of attribution at one grain (see module doc). -/
structure AttributionSetting where
  Occ : Type
  Content : Type
  content : Occ → Content
  Cand : Type
  Eligible : Occ → Cand → Prop
  World : Type
  Supports : World → Occ → Cand → Prop

variable {S : AttributionSetting}

/-- A possibility: a situation and, for each occurrence, at most one eligible and supported
subject. -/
structure Possibility (S : AttributionSetting) where
  world : S.World
  subject : S.Occ → Option S.Cand
  eligible : ∀ o b, subject o = some b → S.Eligible o b
  supported : ∀ o b, subject o = some b → S.Supports world o b

/-- A family of possibilities. -/
abbrev Family (S : AttributionSetting) := Possibility S → Prop

/-- Some member attributes `o` to `b`. -/
def Possible (F : Family S) (o : S.Occ) (b : S.Cand) : Prop :=
  ∃ ω, F ω ∧ ω.subject o = some b

/-- Every member gives `o` some subject at this grain. -/
def Covered (F : Family S) (o : S.Occ) : Prop :=
  ∀ ω, F ω → (ω.subject o).isSome

/-- The attribution is available for use: the query "the subject of `o` is `b`" is entailed. -/
def AttributedOn (F : Family S) (o : S.Occ) (b : S.Cand) : Prop :=
  Entailed F (fun ω => ω.subject o = some b)

theorem AttributedOn.possible {F : Family S} {o : S.Occ} {b : S.Cand}
    (h : AttributedOn F o b) : Possible F o b := by
  obtain ⟨⟨ω, hω⟩, hall⟩ := h
  exact ⟨ω, hω, hall ω hω⟩

theorem AttributedOn.unique {F : Family S} {o : S.Occ} {b b' : S.Cand}
    (h : AttributedOn F o b) (h' : AttributedOn F o b') : b = b' := by
  obtain ⟨⟨ω, hω⟩, hall⟩ := h
  exact Option.some.inj ((hall ω hω).symm.trans (h'.2 ω hω))

/-- **The three premises** (1March01 r2 `attributedOn_iff`). -/
theorem attributedOn_iff {F : Family S} {o : S.Occ} {b : S.Cand} :
    AttributedOn F o b ↔
      (∃ ω, F ω) ∧ Covered F o ∧ ∀ b', Possible F o b' → b' = b := by
  constructor
  · intro h
    refine ⟨h.1, fun ω hω => by rw [h.2 ω hω]; rfl, fun b' ⟨ω, hω, hs⟩ => ?_⟩
    exact Option.some.inj (hs.symm.trans (h.2 ω hω))
  · rintro ⟨hne, hcov, hrival⟩
    refine ⟨hne, fun ω hω => ?_⟩
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
    rw [hb', hrival b' ⟨ω, hω, hb'⟩]

/-! ## §2 Consuming an attribution needs the law (1March01 r2 statements) -/

def LawHolds {A : Type} (F : Family S) (Q : S.World → S.Cand → A)
    (Law : S.Content → A → Prop) : Prop :=
  ∀ ω, F ω → ∀ o b, ω.subject o = some b → Law (S.content o) (Q ω.world b)

def TransferTo {A : Type} (Q : S.World → S.Cand → A) (Law : S.Content → A → Prop)
    (o : S.Occ) (b : S.Cand) : Possibility S → Prop :=
  fun ω => Law (S.content o) (Q ω.world b)

theorem transfer_of_attributedOn {A : Type} {F : Family S} {Q : S.World → S.Cand → A}
    {Law : S.Content → A → Prop} {o : S.Occ} {b : S.Cand}
    (h : AttributedOn F o b) (hlaw : LawHolds F Q Law) :
    Entailed F (TransferTo Q Law o b) :=
  ⟨h.1, fun ω hω => hlaw ω hω o b (h.2 ω hω)⟩

/-! ## §3 A small test setting -/

/-- Two candidates. -/
inductive AB | ca | cb
  deriving DecidableEq

/-- Two occurrences (`false`, `true`), no content, two situations, no eligibility or support
restriction. -/
abbrev S0 : AttributionSetting where
  Occ := Bool
  Content := Unit
  content := fun _ => ()
  Cand := AB
  Eligible := fun _ _ => True
  World := Bool
  Supports := fun _ _ _ => True

/-- A possibility of `S0` from a situation and a subject map. -/
def pos (w : Bool) (f : Bool → Option AB) : Possibility S0 :=
  ⟨w, f, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- Possibilities of `S0` are determined by situation and subject map. -/
theorem pos_eq_iff {w w' : Bool} {f f' : Bool → Option AB} :
    pos w f = pos w' f' ↔ w = w' ∧ f = f' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## §4 Each premise of attribution is needed -/

/-- The empty family attributes nothing. -/
theorem omit_inhabited (o : Bool) (b : AB) : ¬ AttributedOn (S := S0) (fun _ => False) o b :=
  fun h => h.1.elim fun _ h => h

/-- A family in which some account gives `o` no subject does not attribute `o`, although `a` is
its only possible candidate. -/
theorem sole_candidate_without_coverage :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => none)
    (∀ b', Possible F false b' → b' = AB.ca) ∧ ¬ Covered F false ∧ ¬ AttributedOn F false .ca := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · rintro b' ⟨ω, hω | hω, hs⟩ <;> subst hω
    · exact (Option.some.inj hs).symm
    · cases hs
  · intro h; have := h _ (Or.inr rfl); simp [pos] at this
  · intro h; have := h.2 _ (Or.inr rfl); simp [pos] at this

/-- A rival defeats attribution. -/
theorem omit_no_rival :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => some .cb)
    Covered F false ∧ Possible F false .cb ∧ ¬ AttributedOn F false .ca := by
  intro F
  refine ⟨?_, ⟨_, Or.inr rfl, rfl⟩, ?_⟩
  · rintro ω (rfl | rfl) <;> rfl
  · intro h; have := h.2 _ (Or.inr rfl); simp [pos] at this

/-- **Consuming needs the law.** The attribution of `false` to `a` is available, but the conclusion
"situation is `true`" is a law that holds in one member only: it is not entailed. -/
theorem transfer_fails_without_law :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => some .ca)
    AttributedOn F false .ca ∧
      ¬ Entailed F (TransferTo (S := S0) (fun w _ => w) (fun _ w => w = true) false .ca) := by
  intro F
  refine ⟨⟨⟨_, Or.inl rfl⟩, by rintro ω (rfl | rfl) <;> rfl⟩, fun h => ?_⟩
  have := h.2 _ (Or.inl rfl)
  simp [TransferTo, pos] at this

/-! ## §5 Candidate sets -/

/-- The candidate set of an occurrence on a family. -/
def Cands (F : Family S) (o : S.Occ) : Set S.Cand := {b | Possible F o b}

/-- Attribution in candidate-set form. -/
theorem attributedOn_iff_cands {F : Family S} {o : S.Occ} {b : S.Cand} :
    AttributedOn F o b ↔ (∃ ω, F ω) ∧ Covered F o ∧ Cands F o ⊆ {b} := by
  rw [attributedOn_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun b' hb' => h3 b' hb'⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun b' hb' => h3 hb'⟩⟩

/-- **Equal empty candidate sets with different verdicts.** The inconsistent family and an inhabited
family whose account supplies no subject both have the empty candidate set; the second is
inhabited (the "no subject" verdict is `Entailed`), the first is `Inconsistent`. -/
theorem equal_empty_cands_differ :
    let F₀ : Family S0 := fun _ => False
    let F₁ : Family S0 := fun ω => ω = pos false (fun _ => none)
    Cands F₀ false = Cands F₁ false ∧ Inconsistent F₀ ∧
      Entailed F₁ (fun ω => ω.subject false = none) := by
  intro F₀ F₁
  refine ⟨?_, fun ⟨_, h⟩ => h, ⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩
  ext b; constructor
  · rintro ⟨ω, h, _⟩; exact h.elim
  · rintro ⟨ω, rfl, h⟩; cases h

/-- **Equal singleton candidate sets with different verdicts** (coverage differs). -/
theorem equal_singleton_cands_differ :
    let F₁ : Family S0 := fun ω => ω = pos false (fun _ => some .ca)
    let F₂ : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => none)
    Cands F₁ false = Cands F₂ false ∧ AttributedOn F₁ false .ca ∧ ¬ AttributedOn F₂ false .ca := by
  intro F₁ F₂
  refine ⟨?_, ⟨⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩, sole_candidate_without_coverage.2.2⟩
  ext b; constructor
  · rintro ⟨ω, hω, h⟩; exact ⟨ω, Or.inl hω, h⟩
  · rintro ⟨ω, hω | hω, h⟩
    · exact ⟨ω, hω, h⟩
    · subst hω; cases h

/-- **Equal larger candidate sets leave identification open.** -/
theorem equal_pair_cands_open :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => some .cb)
    Cands F false = Set.univ ∧ ∀ b, ¬ AttributedOn F false b := by
  intro F
  refine ⟨?_, fun b h => ?_⟩
  · ext b; simp only [Set.mem_univ, iff_true]
    cases b
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · have h1 := h.2 _ (Or.inl rfl); have h2 := h.2 _ (Or.inr rfl)
    simp only [pos] at h1 h2; rw [← h1] at h2; cases h2

/-! ## §6 Joint attribution to several bearers versus alternatives -/

/-- A joint possibility: a set of subjects per occurrence, each eligible and supported (revision
r2: the c1 structure had no eligibility or support fields, so a joint attribution could be posed but
never warranted; case-application finding F9). -/
structure JointPossibility (S : AttributionSetting) where
  world : S.World
  subjects : S.Occ → Set S.Cand
  eligible : ∀ o b, b ∈ subjects o → S.Eligible o b
  supported : ∀ o b, b ∈ subjects o → S.Supports world o b

/-- An individual possibility read as a joint one (at most one subject). -/
def Possibility.toJoint (ω : Possibility S) : JointPossibility S :=
  ⟨ω.world, fun o => {b | ω.subject o = some b}, fun o b h => ω.eligible o b h,
    fun o b h => ω.supported o b h⟩

/-- Possible bearers of `o` in a family of joint possibilities. -/
def JCands (F : JointPossibility S → Prop) (o : S.Occ) : Set S.Cand :=
  {b | ∃ ω, F ω ∧ b ∈ ω.subjects o}

/-- **Joint versus alternatives.** The alternatives family (subject `a` or subject `b`) and the
joint family (subjects `a` and `b` together) have the same possible bearers, but "`a` is among the
subjects" is entailed in the joint family and mixed in the alternatives family. -/
theorem joint_vs_alternatives :
    let Alt : JointPossibility S0 → Prop := fun ω =>
      ω = (pos false (fun _ => some .ca)).toJoint ∨ ω = (pos true (fun _ => some .cb)).toJoint
    let Jt : JointPossibility S0 → Prop :=
      fun ω => ω = ⟨false, fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    JCands Alt false = JCands Jt false ∧
      MixedAnswers Alt (fun ω => (AB.ca : S0.Cand) ∈ ω.subjects false) ∧
      Entailed Jt (fun ω => (AB.ca : S0.Cand) ∈ ω.subjects false) := by
  intro Alt Jt
  refine ⟨?_, ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, fun h => by cases h⟩⟩,
    ⟨⟨_, rfl⟩, fun ω hω => by subst hω; trivial⟩⟩
  ext c; constructor
  · rintro -; exact ⟨_, rfl, trivial⟩
  · rintro -
    cases c
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

/-! ## §7 Two occurrences: joint candidate pairs and sameness -/

/-- Joint candidate pairs for two occurrences. -/
def JointCands (F : Family S) (o₁ o₂ : S.Occ) : Set (S.Cand × S.Cand) :=
  {p | ∃ ω, F ω ∧ ω.subject o₁ = some p.1 ∧ ω.subject o₂ = some p.2}

/-- Both occurrences have the same subject. -/
def SameBearer (o₁ o₂ : S.Occ) (ω : Possibility S) : Prop :=
  ∃ b, ω.subject o₁ = some b ∧ ω.subject o₂ = some b

/-- Both occurrences have subjects, and they differ (revision r3, pre-freeze; review F04). -/
def DistinctBearers (o₁ o₂ : S.Occ) (ω : Possibility S) : Prop :=
  ∃ b c, ω.subject o₁ = some b ∧ ω.subject o₂ = some c ∧ b ≠ c

/-- **Sameness excluded does not entail different bearers** (revision r3, pre-freeze; review F04,
after reviewer scratch S2-C). Occurrence `true` has no subject in the only account: sameness of
bearer is excluded, and "distinct bearers" is not entailed (no account assigns two bearers). -/
theorem excluded_same_not_distinct :
    let F : Family S0 := fun ω => ω = pos false (fun o => if o then none else some .ca)
    Excluded F (SameBearer false true) ∧ ¬ Entailed F (DistinctBearers false true) := by
  intro F
  refine ⟨⟨⟨_, rfl⟩, fun ω hω ⟨b, _, h2⟩ => ?_⟩, fun h => ?_⟩
  · subst hω; simp [pos] at h2
  · obtain ⟨b, c, _, h2, _⟩ := h.2 _ rfl
    simp [pos] at h2

/-- **Under coverage of both occurrences, sameness excluded is different bearers** (revision r3,
pre-freeze; review F04). On an inhabited family covering `o₁` and `o₂`,
`Excluded SameBearer ↔ Entailed DistinctBearers`. -/
theorem excluded_same_iff_distinct_of_covered {F : Family S} {o₁ o₂ : S.Occ} (hne : ∃ ω, F ω)
    (h₁ : Covered F o₁) (h₂ : Covered F o₂) :
    Excluded F (SameBearer o₁ o₂) ↔ Entailed F (DistinctBearers o₁ o₂) := by
  constructor
  · rintro ⟨_, hex⟩
    refine ⟨hne, fun ω hω => ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h₁ ω hω)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h₂ ω hω)
    refine ⟨b, c, hb, hc, fun hbc => hex ω hω ⟨b, hb, ?_⟩⟩
    rw [hbc]; exact hc
  · rintro ⟨_, hd⟩
    refine ⟨hne, fun ω hω ⟨a, ha1, ha2⟩ => ?_⟩
    obtain ⟨b, c, hb, hc, hbc⟩ := hd ω hω
    rw [ha1] at hb; rw [ha2] at hc
    exact hbc ((Option.some.inj hb).symm.trans (Option.some.inj hc))

/-- Projection of joint pairs lies in the marginal. -/
theorem proj_joint_subset (F : Family S) (o₁ o₂ : S.Occ) :
    Prod.fst '' JointCands F o₁ o₂ ⊆ Cands F o₁ := by
  rintro b ⟨p, ⟨ω, hω, h1, _⟩, rfl⟩
  exact ⟨ω, hω, h1⟩

/-- **With coverage of the other occurrence the projection is the marginal.** -/
theorem proj_joint_eq_cands {F : Family S} {o₁ o₂ : S.Occ} (hcov : Covered F o₂) :
    Prod.fst '' JointCands F o₁ o₂ = Cands F o₁ := by
  refine Set.Subset.antisymm (proj_joint_subset F o₁ o₂) ?_
  rintro b ⟨ω, hω, h1⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
  exact ⟨(b, c), ⟨ω, hω, h1, hc⟩, rfl⟩

/-- **Without coverage the projection can lose a marginal candidate.** -/
theorem proj_joint_lt_without_coverage :
    let F : Family S0 := fun ω => ω = pos false (fun o => if o then none else some .ca)
    Prod.fst '' JointCands F false true = ∅ ∧ Cands F false = {AB.ca} := by
  intro F
  constructor
  · ext b; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, ⟨ω, hω, _, h2⟩, _⟩; subst hω; cases h2
  · ext b; constructor
    · rintro ⟨ω, hω, h⟩; subst hω; exact (Option.some.inj h).symm
    · intro h; rw [Set.mem_singleton_iff.mp h]; exact ⟨_, rfl, rfl⟩

/-- Possibility with subjects `x` for occurrence `false` and `y` for occurrence `true`. -/
def pair (w : Bool) (x y : AB) : Possibility S0 := pos w (fun o => if o then some y else some x)

/-- Diagonal, crossed and full families on two occurrences. -/
def Diag : Family S0 := fun ω => ω = pair false .ca .ca ∨ ω = pair true .cb .cb
def Cross : Family S0 := fun ω => ω = pair false .ca .cb ∨ ω = pair true .cb .ca
def Full : Family S0 := fun ω => Diag ω ∨ Cross ω

theorem cands_all (F : Family S0) (o : Bool)
    (ha : ∃ ω, F ω ∧ ω.subject o = some .ca) (hb : ∃ ω, F ω ∧ ω.subject o = some .cb) :
    Cands F o = Set.univ := by
  ext c; simp only [Set.mem_univ, iff_true]; cases c
  · exact ha
  · exact hb

/-- **Same marginals, different joint verdicts on sameness.** -/
theorem diagonal_crossed_full :
    (Cands Diag false = Set.univ ∧ Cands Diag true = Set.univ) ∧
    (Cands Cross false = Set.univ ∧ Cands Cross true = Set.univ) ∧
    (Cands Full false = Set.univ ∧ Cands Full true = Set.univ) ∧
    Entailed Diag (SameBearer false true) ∧ Excluded Cross (SameBearer false true) ∧
    MixedAnswers Full (SameBearer false true) := by
  refine ⟨⟨cands_all _ _ ⟨_, Or.inl rfl, rfl⟩ ⟨_, Or.inr rfl, rfl⟩,
      cands_all _ _ ⟨_, Or.inl rfl, rfl⟩ ⟨_, Or.inr rfl, rfl⟩⟩,
    ⟨cands_all _ _ ⟨_, Or.inl rfl, rfl⟩ ⟨_, Or.inr rfl, rfl⟩,
      cands_all _ _ ⟨_, Or.inr rfl, rfl⟩ ⟨_, Or.inl rfl, rfl⟩⟩,
    ⟨cands_all _ _ ⟨_, Or.inl (Or.inl rfl), rfl⟩ ⟨_, Or.inl (Or.inr rfl), rfl⟩,
      cands_all _ _ ⟨_, Or.inl (Or.inl rfl), rfl⟩ ⟨_, Or.inl (Or.inr rfl), rfl⟩⟩,
    ⟨⟨_, Or.inl rfl⟩, ?_⟩, ⟨⟨_, Or.inl rfl⟩, ?_⟩,
    ⟨⟨_, Or.inl (Or.inl rfl), .ca, rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), ?_⟩⟩⟩
  · rintro ω (rfl | rfl)
    · exact ⟨.ca, rfl, rfl⟩
    · exact ⟨.cb, rfl, rfl⟩
  · rintro ω (rfl | rfl) ⟨c, h1, h2⟩ <;> simp [pair, pos] at h1 h2 <;> cases h1 <;> cases h2
  · rintro ⟨c, h1, h2⟩; simp [pair, pos] at h1 h2; cases h1; cases h2

/-- **Restricting the full family to sameness keeps both marginals.** -/
theorem restrict_full_to_diagonal :
    Records.qualify Full (SameBearer false true) = Diag ∧
      Cands (Records.qualify Full (SameBearer false true)) false = Cands Full false ∧
      Cands (Records.qualify Full (SameBearer false true)) true = Cands Full true := by
  have hq : Records.qualify Full (SameBearer false true) = Diag := by
    funext ω; apply propext; constructor
    · rintro ⟨hω | hω, hs⟩
      · exact hω
      · exfalso; obtain ⟨c, h1, h2⟩ := hs
        rcases hω with rfl | rfl <;> simp [pair, pos] at h1 h2 <;> cases h1 <;> cases h2
    · intro hω
      refine ⟨Or.inl hω, ?_⟩
      rcases hω with rfl | rfl
      · exact ⟨.ca, rfl, rfl⟩
      · exact ⟨.cb, rfl, rfl⟩
  refine ⟨hq, ?_, ?_⟩ <;> rw [hq] <;>
    simp only [diagonal_crossed_full.1.1, diagonal_crossed_full.1.2,
      diagonal_crossed_full.2.2.1.1, diagonal_crossed_full.2.2.1.2]

/-! ## §8 What a record bears on -/

/-- **Bearing without attribution.** If every account supplies a subject, the law holds for every
supplied subject, and every possible law-reading yields the target answer `T` through the stated
correspondence, then `T` is entailed, whatever the subject. -/
theorem bears_on_without_attribution {A : Type} {F : Family S} {Q : S.World → S.Cand → A}
    {Law : S.Content → A → Prop} {o : S.Occ} {T : S.World → Prop}
    (hne : ∃ ω, F ω) (hcov : Covered F o) (hlaw : LawHolds F Q Law)
    (hcorr : ∀ ω, F ω → ∀ b, ω.subject o = some b → Law (S.content o) (Q ω.world b) → T ω.world) :
    Entailed F (fun ω => T ω.world) := by
  refine ⟨hne, fun ω hω => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
  exact hcorr ω hω b hb (hlaw ω hω o b hb)

/-- **A surviving rival leaves the target mixed, not contrary.** Subject `a` in situation `true`
and subject `b` in situation `false`; the target "situation is `true`" follows for `a` and fails for
`b`. The target is mixed: the rival alone neither confirms nor excludes it. -/
theorem rival_gives_mixed_not_contrary :
    let F : Family S0 := fun ω => ω = pos true (fun _ => some .ca) ∨ ω = pos false (fun _ => some .cb)
    Covered F false ∧ MixedAnswers F (fun ω => ω.world = true) ∧
      ¬ Excluded F (fun ω => ω.world = true) := by
  intro F
  refine ⟨by rintro ω (rfl | rfl) <;> rfl, ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, by decide⟩⟩,
    fun h => h.2 _ (Or.inl rfl) rfl⟩

/-- **Without coverage, bearing can fail** (doc reworded in r5 after the 1M01-E1 regression: this is a
countermodel to dropping the coverage premise of `bears_on_without_attribution`, not a claim that
coverage is necessary for every target conclusion). An account with no subject escapes the
correspondence. -/
theorem bears_on_needs_coverage :
    let F : Family S0 := fun ω => ω = pos true (fun _ => some .ca) ∨ ω = pos false (fun _ => none)
    (∀ ω, F ω → ∀ b, ω.subject false = some b → ω.world = true) ∧
      ¬ Entailed F (fun ω => ω.world = true) := by
  intro F
  refine ⟨?_, fun h => absurd (h.2 _ (Or.inr rfl)) (by decide)⟩
  rintro ω (rfl | rfl) b hb
  · rfl
  · cases hb

/-! ## §9 Repairs r2 (case-application findings F4, F9, F10) -/

/-- **Scoped law (F4).** The law is asserted only for subjects in its stated domain `Dom`. -/
def LawHoldsOn {A : Type} (Dom : S.Cand → Prop) (F : Family S) (Q : S.World → S.Cand → A)
    (Law : S.Content → A → Prop) : Prop :=
  ∀ ω, F ω → ∀ o b, ω.subject o = some b → Dom b → Law (S.content o) (Q ω.world b)

/-- A scoped law transfers to an attributed bearer inside its domain. -/
theorem transfer_of_attributedOn_scoped {A : Type} {Dom : S.Cand → Prop} {F : Family S}
    {Q : S.World → S.Cand → A} {Law : S.Content → A → Prop} {o : S.Occ} {b : S.Cand}
    (h : AttributedOn F o b) (hdom : Dom b) (hlaw : LawHoldsOn Dom F Q Law) :
    Entailed F (TransferTo Q Law o b) :=
  ⟨h.1, fun ω hω => hlaw ω hω o b (h.2 ω hω) hdom⟩

/-- **Outside its domain a scoped law transfers nothing.** The law is stated for `ca` only; the
attributed bearer is `cb`; the scoped law holds (vacuously for `cb`) and the conclusion is not
entailed. -/
theorem transfer_fails_outside_scope :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .cb) ∨ ω = pos true (fun _ => some .cb)
    let Dom : S0.Cand → Prop := fun b => b = .ca
    AttributedOn F false .cb ∧
      LawHoldsOn (S := S0) Dom F (fun w _ => w) (fun _ w => w = true) ∧
      ¬ Entailed F (TransferTo (S := S0) (fun w _ => w) (fun _ w => w = true) false .cb) := by
  intro F Dom
  refine ⟨⟨⟨_, Or.inl rfl⟩, by rintro ω (rfl | rfl) <;> rfl⟩, ?_, fun h => ?_⟩
  · rintro ω (rfl | rfl) o b hb hd <;> simp [pos] at hb <;> subst hb <;> cases hd
  · have := h.2 _ (Or.inl rfl); simp [TransferTo, pos] at this

/-- **World-dependent law scope** (revision r3, pre-freeze; case R1). Domain membership `Dom ω.world b`
may vary with the situation, so a family can leave it open whether the bearer is in the law's
domain. -/
def LawHoldsOnW {A : Type} (Dom : S.World → S.Cand → Prop) (F : Family S)
    (Q : S.World → S.Cand → A) (Law : S.Content → A → Prop) : Prop :=
  ∀ ω, F ω → ∀ o b, ω.subject o = some b → Dom ω.world b → Law (S.content o) (Q ω.world b)

/-- A world-scoped law transfers to an attributed bearer whose domain membership is entailed on the
family (revision r3, pre-freeze; case R1). -/
theorem transfer_of_attributedOn_scopedW {A : Type} {Dom : S.World → S.Cand → Prop}
    {F : Family S} {Q : S.World → S.Cand → A} {Law : S.Content → A → Prop} {o : S.Occ}
    {b : S.Cand} (h : AttributedOn F o b) (hdom : Entailed F (fun ω => Dom ω.world b))
    (hlaw : LawHoldsOnW Dom F Q Law) :
    Entailed F (TransferTo Q Law o b) :=
  ⟨h.1, fun ω hω => hlaw ω hω o b (h.2 ω hω) (hdom.2 ω hω)⟩

/-- **Uncertain scope leaves the transfer mixed** (revision r3, pre-freeze; case R1 control). Two
accounts attribute occurrence `false` to `ca`; `ca` is in the law's domain in situation `true` only.
The world-scoped law holds and the attribution is warranted, domain membership is mixed, and the
transfer conclusion "situation is `true`" is mixed. (Minimal model: outside the domain the
conclusion simply fails in that account; the point is that membership is not entailed.) -/
theorem scope_uncertain_mixed :
    let F : Family S0 := fun ω => ω = pos true (fun _ => some .ca) ∨ ω = pos false (fun _ => some .ca)
    let Dom : S0.World → S0.Cand → Prop := fun w _ => w = true
    AttributedOn F false .ca ∧
      LawHoldsOnW (S := S0) Dom F (fun w _ => w) (fun _ w => w = true) ∧
      MixedAnswers F (fun ω => Dom ω.world .ca) ∧
      MixedAnswers F (TransferTo (S := S0) (fun w _ => w) (fun _ w => w = true) false .ca) := by
  intro F Dom
  refine ⟨⟨⟨_, Or.inl rfl⟩, by rintro ω (rfl | rfl) <;> rfl⟩, ?_,
    ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, by simp [Dom, pos]⟩⟩,
    ⟨⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, by simp [TransferTo, pos]⟩⟩⟩
  rintro ω (rfl | rfl) o b _ hd
  · rfl
  · exact hd

/-- **Warranted joint attribution (F9).** Every account of an inhabited family gives occurrence `o`
exactly the subjects `T`. -/
def JointAttributedOn (F : JointPossibility S → Prop) (o : S.Occ) (T : Set S.Cand) : Prop :=
  Entailed F (fun ω => ω.subjects o = T)

theorem jointAttributedOn_jcands {F : JointPossibility S → Prop} {o : S.Occ} {T : Set S.Cand}
    (h : JointAttributedOn F o T) : JCands F o = T := by
  obtain ⟨⟨ω, hω⟩, hall⟩ := h
  ext b; constructor
  · rintro ⟨ω', hω', hb⟩; rwa [hall ω' hω'] at hb
  · intro hb; exact ⟨ω, hω, by rw [hall ω hω]; exact hb⟩

/-- **Equal joint candidate sets, one jointly attributed, one not.** -/
theorem joint_attribution_vs_alternatives :
    let Alt : JointPossibility S0 → Prop := fun ω =>
      ω = (pos false (fun _ => some .ca)).toJoint ∨ ω = (pos true (fun _ => some .cb)).toJoint
    let Jt : JointPossibility S0 → Prop :=
      fun ω => ω = ⟨false, fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    JCands Alt false = JCands Jt false ∧ JointAttributedOn Jt false Set.univ ∧
      ¬ JointAttributedOn Alt false Set.univ := by
  intro Alt Jt
  refine ⟨joint_vs_alternatives.1, ⟨⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩, fun h => ?_⟩
  have h1 := h.2 _ (Or.inl rfl)
  have : (AB.cb : S0.Cand) ∈ ((pos false (fun _ => some .ca)).toJoint).subjects false := by
    rw [h1]; trivial
  simp [Possibility.toJoint, pos] at this

/-- **Attribution read through a grain map (F10).** If every account supplies a subject and every
possible subject maps to the coarse bearer `B`, the coarse attribution is entailed. -/
theorem attributedOn_coarse_of_cands_fiber {C : Type} (π : S.Cand → C) {F : Family S}
    {o : S.Occ} {B : C} (hne : ∃ ω, F ω) (hcov : Covered F o) (hfib : Cands F o ⊆ π ⁻¹' {B}) :
    Entailed F (fun ω => (ω.subject o).map π = some B) := by
  refine ⟨hne, fun ω hω => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
  rw [hb, Option.map_some]
  exact congrArg some (hfib ⟨ω, hω, hb⟩)

/-- **Coarse attribution settled, fine attribution open.** Both candidates map to one whole: the
whole is attributed, and no constituent is. -/
theorem coarse_attributed_fine_open :
    let F : Family S0 := fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => some .cb)
    let π : S0.Cand → Unit := fun _ => ()
    Entailed F (fun ω => (ω.subject false).map π = some ()) ∧ ∀ b, ¬ AttributedOn F false b := by
  intro F π
  refine ⟨attributedOn_coarse_of_cands_fiber π ⟨_, Or.inl rfl⟩
    (by rintro ω (rfl | rfl) <;> rfl) (fun _ _ => rfl), equal_pair_cands_open.2⟩

/-! ## §10 Post-freeze revision r5 (regression finding G1: joint attribution through a law)

Regression readers of 1M03-D1 and 1M03-D2 independently found that a warranted joint attribution
(`JointAttributedOn`) could not be consumed by a law: `LawHolds` and `transfer_of_attributedOn` take
single-subject possibilities only. Two consumptions are distinguished: a law applying to each member
of the joint subject set, and a collective law about the set as a whole. -/

/-- A member law holds on a joint family: whatever subjects a member gives `o`, the content is true of
each subject's state. -/
def JointLawHolds {A : Type} (F : JointPossibility S → Prop) (Q : S.World → S.Cand → A)
    (Law : S.Content → A → Prop) : Prop :=
  ∀ ω, F ω → ∀ o b, b ∈ ω.subjects o → Law (S.content o) (Q ω.world b)

/-- **Member transfer.** With joint attribution to `T` and the member law, the content's indication
holds of each member of `T`. -/
theorem transfer_of_jointAttributedOn {A : Type} {F : JointPossibility S → Prop}
    {Q : S.World → S.Cand → A} {Law : S.Content → A → Prop} {o : S.Occ} {T : Set S.Cand}
    {b : S.Cand} (h : JointAttributedOn F o T) (hlaw : JointLawHolds F Q Law) (hb : b ∈ T) :
    Entailed F (fun ω => Law (S.content o) (Q ω.world b)) :=
  ⟨h.1, fun ω hω => hlaw ω hω o b (by rw [h.2 ω hω]; exact hb)⟩

/-- A collective law at **every** occurrence: in every account, for every occurrence, the content
indicates something of that occurrence's subject set as a whole. This is the stronger form; it also
requires the law at occurrences the consumer does not use, including those with no subjects (r5b
review L1). For one consumed occurrence use `CollectiveLawHoldsAt`. -/
def CollectiveLawHolds (F : JointPossibility S → Prop) (CLaw : S.Content → Set S.Cand → S.World → Prop)
    : Prop :=
  ∀ ω, F ω → ∀ o, CLaw (S.content o) (ω.subjects o) ω.world

/-- **Collective transfer from the all-occurrence law.** With joint attribution to `T` and
`CollectiveLawHolds`, the indication about `T` as a whole is entailed. The occurrence form
`collective_transfer_at` reaches the same conclusion from the weaker premise. -/
theorem collective_transfer_of_jointAttributedOn {F : JointPossibility S → Prop}
    {CLaw : S.Content → Set S.Cand → S.World → Prop} {o : S.Occ} {T : Set S.Cand}
    (h : JointAttributedOn F o T) (hlaw : CollectiveLawHolds F CLaw) :
    Entailed F (fun ω => CLaw (S.content o) T ω.world) :=
  ⟨h.1, fun ω hω => by rw [← h.2 ω hω]; exact hlaw ω hω o⟩

/-- Test member law for controls (r5b, from the post-freeze review's working replacement, D1): the
state of a subject is `(bearer, situation)`; the law says subject `ca` goes with situation `false`
and subject `cb` with situation `true`. -/
def Qp : S0.World → S0.Cand → AB × Bool := fun w b => (b, w)
def LawP : S0.Content → AB × Bool → Prop := fun _ p =>
  (p.1 = .ca → p.2 = false) ∧ (p.1 = .cb → p.2 = true)

/-- **Alternatives do not support member transfer** (r5b; replaces the vacuous r5 control, review
D1). On the alternatives family the member law holds, yet the conclusion about `ca` is mixed. -/
theorem alternatives_no_member_transfer :
    let Alt : JointPossibility S0 → Prop := fun ω =>
      ω = (pos false (fun _ => some .ca)).toJoint ∨ ω = (pos true (fun _ => some .cb)).toJoint
    JointLawHolds Alt Qp LawP ∧
      MixedAnswers Alt (fun ω => LawP (S0.content false) (Qp ω.world .ca)) := by
  intro Alt
  refine ⟨?_, ⟨⟨_, Or.inl rfl, ?_⟩, ⟨_, Or.inr rfl, ?_⟩⟩⟩
  · rintro ω (rfl | rfl) o b hb <;>
      simp [Possibility.toJoint, pos] at hb <;> subst hb <;> simp [LawP, Qp, Possibility.toJoint, pos]
  · simp [LawP, Qp, Possibility.toJoint, pos]
  · simp [LawP, Qp, Possibility.toJoint, pos]

/-- With the same member law, a jointly attributed family entails the conclusion about `ca`
(r5b, reviewer's companion test). -/
theorem joint_member_transfer_entailed :
    let Jt : JointPossibility S0 → Prop := fun ω => ω = (pos false (fun _ => some .ca)).toJoint
    Entailed Jt (fun ω => LawP (S0.content false) (Qp ω.world .ca)) := by
  intro Jt
  refine transfer_of_jointAttributedOn (S := S0) (T := ({AB.ca} : Set S0.Cand)) ⟨⟨_, rfl⟩, fun ω hω => ?_⟩ ?_ rfl
  · subst hω; ext c; simp [Possibility.toJoint, pos, eq_comm]
  · rintro ω rfl o b hb
    simp [Possibility.toJoint, pos] at hb; subst hb; simp [LawP, Qp, Possibility.toJoint, pos]

/-- A collective law asserted at one occurrence only (r5b, review L1): the ordinary scoped form for a
consumer of occurrence `o`. `CollectiveLawHolds F CLaw` implies it for every `o`. -/
def CollectiveLawHoldsAt (F : JointPossibility S → Prop)
    (CLaw : S.Content → Set S.Cand → S.World → Prop) (o : S.Occ) : Prop :=
  ∀ ω, F ω → CLaw (S.content o) (ω.subjects o) ω.world

/-- **Collective transfer at one occurrence** (r5b, review L1). -/
theorem collective_transfer_at {F : JointPossibility S → Prop}
    {CLaw : S.Content → Set S.Cand → S.World → Prop} {o : S.Occ} {T : Set S.Cand}
    (h : JointAttributedOn F o T) (hlaw : CollectiveLawHoldsAt F CLaw o) :
    Entailed F (fun ω => CLaw (S.content o) T ω.world) :=
  ⟨h.1, fun ω hω => by rw [← h.2 ω hω]; exact hlaw ω hω⟩

/-! ## §11 Revision r6 (1March05): relation of the two collective-law forms -/

/-- The all-occurrence collective law gives the occurrence form at every occurrence. -/
theorem collectiveLawHoldsAt_of_collectiveLawHolds {F : JointPossibility S → Prop}
    {CLaw : S.Content → Set S.Cand → S.World → Prop} (h : CollectiveLawHolds F CLaw) (o : S.Occ) :
    CollectiveLawHoldsAt F CLaw o :=
  fun ω hω => h ω hω o

/-- **The all-occurrence form is strictly stronger** (r6; the r5 review's L1 separation, rechecked).
One account jointly attributes occurrence `false` to both candidates and gives occurrence `true` no
subjects. The collective law "the subject set is nonempty" holds at `false`, the joint attribution is
warranted there, yet the all-occurrence form fails because of the unrelated occurrence `true`. -/
theorem collectiveLawHolds_strictly_stronger :
    let J : JointPossibility S0 → Prop := fun ω =>
      ω = ⟨false, fun o => if o then ∅ else Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    let CLaw : S0.Content → Set S0.Cand → S0.World → Prop := fun _ T _ => T.Nonempty
    JointAttributedOn J false Set.univ ∧ CollectiveLawHoldsAt J CLaw false ∧
      ¬ CollectiveLawHolds J CLaw := by
  intro J CLaw
  refine ⟨⟨⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩, fun ω hω => ?_, fun h => ?_⟩
  · subst hω; exact ⟨AB.ca, trivial⟩
  · obtain ⟨c, hc⟩ := h _ rfl true
    exact hc

/-! ## §12 Revision r6 (1March05): occurrence-scoped member law and a same-bearer-set control -/

/-- A member law asserted at one occurrence only (r6; 1March05 review L-M1). The ordinary scoped form
for a consumer of occurrence `o`: `JointLawHolds` also demands the law at every other occurrence
that has subjects. -/
def JointLawHoldsAt {A : Type} (F : JointPossibility S → Prop) (Q : S.World → S.Cand → A)
    (Law : S.Content → A → Prop) (o : S.Occ) : Prop :=
  ∀ ω, F ω → ∀ b, b ∈ ω.subjects o → Law (S.content o) (Q ω.world b)

/-- The all-occurrence member law gives the occurrence form at every occurrence. -/
theorem jointLawHoldsAt_of_jointLawHolds {A : Type} {F : JointPossibility S → Prop}
    {Q : S.World → S.Cand → A} {Law : S.Content → A → Prop} (h : JointLawHolds F Q Law)
    (o : S.Occ) : JointLawHoldsAt F Q Law o :=
  fun ω hω b hb => h ω hω o b hb

/-- **Member transfer at one occurrence** (r6). With joint attribution of `o` to `T` and the member
law at `o`, the content's indication holds of each member of `T`. -/
theorem transfer_of_jointAttributedOn_at {A : Type} {F : JointPossibility S → Prop}
    {Q : S.World → S.Cand → A} {Law : S.Content → A → Prop} {o : S.Occ} {T : Set S.Cand}
    {b : S.Cand} (h : JointAttributedOn F o T) (hlaw : JointLawHoldsAt F Q Law o) (hb : b ∈ T) :
    Entailed F (fun ω => Law (S.content o) (Q ω.world b)) :=
  ⟨h.1, fun ω hω => hlaw ω hω b (by rw [h.2 ω hω]; exact hb)⟩

/-- **The all-occurrence member law is strictly stronger** (r6). One account at situation `true`
gives occurrence `false` the subject `cb` and occurrence `true` the subject `ca`. The member law
`LawP` holds at `false` and fails at `true`. -/
theorem jointLawHolds_strictly_stronger :
    let J : JointPossibility S0 → Prop := fun ω =>
      ω = (pos true (fun o => if o then some .ca else some .cb)).toJoint
    JointAttributedOn J false {AB.cb} ∧ JointLawHoldsAt J Qp LawP false ∧ ¬ JointLawHolds J Qp LawP := by
  intro J
  refine ⟨⟨⟨_, rfl⟩, fun ω hω => ?_⟩, fun ω hω b hb => ?_, fun h => ?_⟩
  · subst hω; ext c; simp [Possibility.toJoint, pos, eq_comm]
  · subst hω; simp [Possibility.toJoint, pos] at hb; subst hb; simp [LawP, Qp, Possibility.toJoint, pos]
  · have := h _ rfl true AB.ca (by simp [Possibility.toJoint, pos])
    simp [LawP, Qp, Possibility.toJoint, pos] at this

/-- Test member law for the same-bearer-set control (r6; from the 1March05 reviewer's stage-1 Q1
answer, recorded before exposure): the state of subject `b` in situation `w` is `w ∨ b = cb`, and
the law says it is `true`. -/
def Qb : S0.World → S0.Cand → Bool := fun w b => w || decide (b = AB.cb)
def LawB : S0.Content → Bool → Prop := fun _ x => x = true

/-- **Joint attribution, not the bearer set, licenses member transfer** (r6; 1March05 review
L-M2). The alternatives family (`{ca}` in situation `true`, `{cb}` in situation `false`) and the
joint family (`{ca, cb}` in situation `true`) have the same possible bearers of occurrence `false`.
The same member law holds on both. The conclusion about `ca` is mixed on the alternatives and
entailed on the jointly attributed family. -/
theorem same_bearers_member_transfer_separates :
    let Alt : JointPossibility S0 → Prop := fun ω =>
      ω = (pos true (fun _ => some .ca)).toJoint ∨ ω = (pos false (fun _ => some .cb)).toJoint
    let Jt : JointPossibility S0 → Prop :=
      fun ω => ω = ⟨true, fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    JCands Alt false = JCands Jt false ∧
      JointLawHolds Alt Qb LawB ∧ JointLawHolds Jt Qb LawB ∧
      MixedAnswers Alt (fun ω => LawB (S0.content false) (Qb ω.world .ca)) ∧
      JointAttributedOn Jt false Set.univ ∧
      Entailed Jt (fun ω => LawB (S0.content false) (Qb ω.world .ca)) := by
  intro Alt Jt
  have hjt : JointAttributedOn Jt false Set.univ := ⟨⟨_, rfl⟩, fun ω hω => by subst hω; rfl⟩
  have hlawJ : JointLawHolds Jt Qb LawB := by
    rintro ω rfl o b -
    simp [LawB, Qb]
  refine ⟨?_, ?_, hlawJ, ⟨⟨_, Or.inl rfl, ?_⟩, ⟨_, Or.inr rfl, ?_⟩⟩, hjt,
    transfer_of_jointAttributedOn hjt hlawJ (Set.mem_univ AB.ca)⟩
  · ext c; constructor
    · rintro -; exact ⟨_, rfl, trivial⟩
    · rintro -
      cases c
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ω (rfl | rfl) o b hb <;>
      simp [Possibility.toJoint, pos] at hb <;> subst hb <;> simp [LawB, Qb, Possibility.toJoint, pos]
  · simp [LawB, Qb, Possibility.toJoint, pos]
  · simp [LawB, Qb, Possibility.toJoint, pos]

end CascadeGen9.BookI.Attribution
