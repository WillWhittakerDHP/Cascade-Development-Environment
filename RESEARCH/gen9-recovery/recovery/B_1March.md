# Gen 9 recovery — B: the Book I ("1March") line

## Coverage note

**Read in full (prose):** `series/1March/CURRENT_1March.md`; `commissions/1March01/{COMMISSION,authority/OWNER_DIRECTION}.md`; `commissions/1March03/COMMISSION.md`; `commissions/1March04/BOOK_I_INVENTORY.md`; `commissions/1March06/{authority/OWNER_DIRECTION,GOVERNOR_SELECTION,intake/*}.md`, `basis/BOOK_I_HANDOFF_r6.md`, `basis/BOOK_I_BOUNDARY_FOR_2March.md`; every `STEWARD_ACCOUNT.md` / `CHECKPOINT.md` in `work/1March01,03,04,06,07,08,09,10` and `work/BookI_Full_Checkpoint03` (incl. `supplement_EC`); `work/1March03/OPENING_ACCOUNT.md`; `work/1March04/deliverables/*` (candidate, handoff, composition results, four-status table); `work/1March06/deliverables/*`, `E1_APPLICATIONS.md`; `work/1March10/freeze/*`; `work/BookI_Full_Checkpoint03/{checkpoint/CP-B1-03_candidate,freeze/FREEZE_CP03,review/DRAFT_FINDINGS_FOR_STAGE2}.md`; queue items 27–38 in `work/1March09/placement/staged/CURRENT.md`.

**Read substantially (first ~150–200 lines, i.e. findings tables and main sections):** reviews `work/1March03/review/REVIEW.md`, `work/1March04/review/REVIEW_STAGE2.md`, `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md`, `work/1March06/review/stage2/REVIEW_STAGE2_RF.md`, `work/1March07/closeout/RULING_VERIFICATION.md`, `work/1March10/review/STAGE2_1M10.md`; staged `BOOK_I_MATRIX.md`, `CROSS_BOOK_MAP.md`, `CHAINS.md` under `work/1March09/placement/staged/`.

**Sampled (grep for exact statements only):** Lean sources (`Attribution`, `Determination`, `Summaries`, `OneStep`, `Coarse`, `Evidence`, `Revision`, `Joins`, `Readings`, `Distinctions_r1`), CP03 audit Lean (`CP03Rival.lean`, `CP03EC_Bridge.lean`), `work/1March04/coverage/CASE_APPLICATION_r2.md` (residual headings), `work/1March04/review/REVIEW_REVISION_r3.md` (N-notes), `work/1March07/closeout/INSTALLATION_PLAN_*.md`.

**Skipped:** all `draw/`, `readings*/`, `ORIGINALS*`, `opened_*`, eligibility/select/close JSON (case narratives and draw ledgers, excluded by the brief); verification logs/dumps (`DUMP_*`, `AXIOMS_*`, `build_*`); manifests, placement diffs, hashes; `work/1March07/closeout/{DISPOSITION_PROPOSAL,T-0001_PLAN}` JSON (governance packaging of findings already read in prose); later review stages 3–4 of 1March06 and `REVIEW_POSTFREEZE_r5` of 1March04 (read only through the accounts that summarize them); 1March04 regression APPLICATION/COMPARISON files (case-bound). `commissions/1March10/` is empty; there is no `STEWARD_ACCOUNT` for 1March07, 1March08 or 1March10 in the folder (returns were chat-only), so those are reconstructed from checkpoints, freezes, reviews and the series entry. 1March02 and 1March05 returns are not held in the folder; 1March08's `Orders.lean` is not in my portion.

**Sorry status:** every Lean file I grepped has no `sorry`; accounts report standard axioms only (`propext`, `Quot.sound`, `Classical.choice`) and clean pinned builds. I did not rebuild anything. Nothing in this line was ever seated in `lean/`; all candidates are "portable, unseated".

**Convention.** Pinned statuses (from inherited `Cascade.lean`, quoted at `work/1March04/deliverables/FOUR_STATUS_TABLE.md:5-13`): for a family `F : σ → Prop` and query `φ : σ → Prop`,
`Inconsistent F := ¬∃ s, F s`; `Entailed F φ := (∃ s, F s) ∧ ∀ s, F s → φ s`; `Excluded F φ := (∃ s, F s) ∧ ∀ s, F s → ¬φ s`; `MixedAnswers F φ := (∃ s, F s ∧ φ s) ∧ (∃ s, F s ∧ ¬φ s)`. `DeterminesOn F obs φ` := equal `obs`-values on `F` force equal `φ`-answers. Dates are 2026.

---

## A. Owner-originated directions and hypotheses

### B-01. Owner directive: complete Book I inference on populated higraphs (six inquiries)
- kind: obligation
- origin: Owner (Will), 2026-11-18, verbatim directive
- sources: `commissions/1March06/authority/OWNER_DIRECTION.md:1-56`; Governor reading `commissions/1March06/GOVERNOR_SELECTION.md:1-27`; outcome `work/1March06/STEWARD_ACCOUNT.md:8-63,119-132`
- books: I (feeding II and "a later book or database query")
- statement: Carry the Book I inference operations "through actual populations of sets organized as higraphs", showing each result "when the alternatives differ in bearer, membership, interface, connection, or grain". Six parts: (1) define when one *presentation* of information refines another; distinguish adding / withdrawing / reinterpreting a record / expanding the register; "which operations can reopen possibilities and which previously settled answers survive"; investigate "the Scott-style question of finite support" incl. the adverse case where every finite stage is mixed and only the limit settles yes; "identify the properties a practical record system would need to avoid that failure". (2) Given a class of admissible observations specified *independently of the answer*, which records/combinations settle a question; when a minimal sufficient option exists, when several incomparable, what justifies uniqueness; whether the mathematics can identify an admissible observation that would distinguish surviving answers. (3) Separate a listed candidate, a possible bearer outside the register, and "no bearer", distinct from unopened and inconsistent; recheck agreement/exclusion/coverage/sameness; register growth and "what correspondence allows an existing reference to survive". (4) Make coarse attribution usable by a second inference; two-stage composition; whole settled/constituent open; apparent join from two fine interfaces with one coarse label; "test overlapping coarse wholes as a nearby case where a single-valued grain map may be too restrictive". (5) Find summaries that "actually save information or work"; keep "some account has a route / every account has some route / one particular route works in every account" separate; when separately stored information can be joined without inventing combinations. (6) One running worked population; "A tree, a disjoint partition, and a single-valued grain map each need a reason when used." Compare pinned Cascade/Mathlib, "Scott's information systems for refinement and finite support, and incomplete-information database work for certain answers and joins". Success test: "trace at least one complete chain from a record, through a change in compatible higraph accounts, to a warranted answer that can serve as the premise of the next inference."
- evidence/status at Gen 9 end: executed as 1March06 (records B-20…B-26 below); Governor-accepted "at the stated formal scope"; release evaluation 1March07 gave QUALIFIED PASS on all capability groups. Parts not met or only formally met: finite support never exercised on drawn material; uniqueness of minimal option not exercised; compact (Cantor-type) finite-support case not proved; no compositional/interface summary; relational (overlap) coarse setting not usable as a premise; Scott's entailment relation/domain completion "not imported"; the "practical record system" property list is only the three sufficient conditions of B-20.
- why it may matter: this is the Owner's own specification of what Book I must deliver to later books; the unmet sub-parts are live obligations independent of Gen 9's encoding.
- importance: high

### B-02. Owner hypothesis: rival higraphic formulations of record / distinction / account
- kind: open-question (Owner foundational hypotheses)
- origin: Owner, 2026-11-19 (Hypothesis Intake entry 2026-11-19-K → queue item 30); separating tests labelled Advisor
- sources: `work/1March09/placement/staged/CURRENT.md:171`; tested in `work/1March09/STEWARD_ACCOUNT.md:58-103,119-131`
- books: I (with II as discriminating tests; prerequisite for III item B-04)
- statement: Owner's words: "The pair may also be record/distinction and an account is just the full set of record/distinction candidate bearer pairings. Or maybe an account is the analog to a candidate bearer with the higraph being record/distinction being the version of set/edge. Or some other variation. The point is: these things aren't well defined". Alternatives preserved without selection: (1) an account = the full set of record/distinction–candidate-bearer pairings ("full" undefined: jointly compatible assignments vs individually possible pairings); (2) an account is the analog of a candidate bearer one level up, with records/distinctions as the analog of sets/edges; (3) other variations open. Advisor (not Owner) separating question: can two accounts have identical individual pairings but different joint possibilities — e.g. two records each admit A and B, one account permits only (A,A),(B,B), another only (A,B),(B,A)?
- evidence/status at Gen 9 end: 1March09 answered the Advisor question formally (B-27): pooled individually-possible pairings are inadequate (`same_marginals_opposite_coherence`); reading (1) is adequate iff "full" means coherent joint configurations, which is exactly the family extended by reading coordinates. "Record type / record formulation: **not earned**" (verdict-equivalent to folding the reading into the account). Reading (2) was not built. No definition chosen by the Owner. CP03 later found the Owner's five candidate definitions (B-05) do not match the formal types.
- why it may matter: the Owner regards the primitives as undefined; any new foundation must say which reading it takes and why.
- importance: high

### B-03. Owner direction: Book II questions may reopen Book I primitives
- kind: obligation / open-question
- origin: Owner, 2026-11-19 (Intake entry J → queue item 31); refinement labelled Advisor
- sources: `work/1March09/placement/staged/CURRENT.md:172`
- books: I, II
- statement: Owner: "we may be able to pose book II questions that can answer them because they change how we view or define some concepts. We may even roll back to Book I to shore-up some of those primitives (are routes, membership, accounts, and distinctions sufficiently or correctly defined?)". Proposed check: for each primitive (route, membership, account, distinction) its types, grain, quantifiers, scope and intended meaning; "A successful proof under an encoded definition is not a defense of its interpretation." Advisor's challenge candidates: particular route vs reachability; immediate vs inherited/account-dependent membership; accounts complete relative to distinctions; expressibility of questions across grain.
- evidence/status at Gen 9 end: "Owner direction to investigate"; not executed as such. CP03 (B-30) is the nearest partial execution for account/record/witness/question/distinction.
- importance: medium

### B-04. Owner hypothesis: states as the higraphic interaction of records and distinctions; "state lifting"
- kind: later-book-intention / conjecture
- origin: Owner, 2026-11-19 (Intake entry L → queue item 38); an Advisor misreading (state as coarser/finer description) was explicitly withdrawn
- sources: `work/1March09/placement/staged/CURRENT.md:197`; `work/1March09/STEWARD_ACCOUNT.md:119-131`
- books: III (Book I prerequisite)
- statement: Owner: "state is an analog to grain so we would get state lifting that works like route lifting or a modification of it"; clarified: "if a candidate bearer is a higraph of sets and edges, we might want to say that an account is effectively a high graph of records and distinctions (as set and edge analogs) then, in the same way that we get routes from the interaction between sets and edges, we may also get states as the higraphic interaction between records and distinctions". I.e. analogy candidate bearer ↔ account; sets/edges ↔ records/distinctions (which is which undefined); routes ↔ states derived from internal incidences rather than preassigned.
- evidence/status at Gen 9 end: no state construction built. 1March09 "earned result (an obstruction)": a joint configuration is not a function of separate record/reading incidence, so "a compatibility component — `C`, or the joint family — must be supplied before 'state lifting' can be stated", and that component "disappears uniformly exactly when `C` is rectangular" (B-27). A drafted analogy between rectangularity and the route-lifting premise `FiberConnected` was **withdrawn** ("Rectangularity is product structure; fiber connectedness is a path property inside one account. No theorem transfers."). Steward's "weakest next statement" (from a reviewer, not built): joint satisfiability of a record set transports along an account correspondence under coverage with per-reading agreement. "First question needing ordered change": whether a coherence premise (one convention) persists across observation conditions.
- why it may matter: explicit Owner intention for how Book III state could arise from Book I structure; the obstruction tells a successor what extra datum is needed.
- importance: high

### B-05. Owner candidate definitions of account / condition / record / question / distinction, and the "operation K"
- kind: open-question / dependency-unestablished
- origin: Owner (candidates carried in a prepared, un-issued packet `BookI_Definition_Construction01 §2`; `K` statement in Intake rev 15 entries R–S, quoted by the Steward); analysis by Steward + reviewer, 2026-11-19
- sources: `work/BookI_Full_Checkpoint03/freeze/FREEZE_CP03.md:16-22`; `work/BookI_Full_Checkpoint03/STEWARD_ACCOUNT.md:33-66`; `work/BookI_Full_Checkpoint03/supplement_EC/STEWARD_ACCOUNT.md:24-40,66-75`; `checkpoint/CP-B1-03_candidate.md:142-143,170-185`
- books: I
- statement: Owner candidates (as paraphrased in the freeze; exact Owner text not in my portion): (1) an account = "the full set of records and distinctions related to a candidate bearer" (an account of a candidate whole); (2) a witness = a description of a *real* physical condition, "not weakened to hypothetical existence"; (3) a record = "pairwise correlation of a candidate bearer and a witness"; (4) a question = "a qualification for inclusion in a distinguished subset of records"; (5) a distinction = "a selection operation … selecting for the witness while restricting the candidate bearer". Separately the Owner stated (verbatim fragments) that a distinction "already has a definition as operation `K`", directing inspection of "the exact established `K` declaration and its existing laws", and that `K_r` (queue item 12) and `Records.Qualification` must not be silently identified with `K`.
- evidence/status at Gen 9 end: **source gap, unresolved.** No declaration named `K` (or documented as the distinction operation) exists in pinned `Cascade.lean` or any Gen 9 Lean tree; the only hits are a local example predicate and bound type variables. The Steward first guessed `K` meant intake entry K and **withdrew** that. Formal-vs-intended mismatch found: Gen 9 has no record type (`Qualification σ := σ → Prop` is the *effect* of a reading); a query acts on accounts so candidate (4) is inexpressible; candidate (2) has no distinct formal expression (B-31); candidate (5) at the subject projection selects a bearer cell, not the witness; candidate (1) re-types accounts and "keeps the pooling hazard live". Proposed first step for the never-issued definition-construction commission: close the `K` source gap, then take B-31 as first mathematical question; ask "whether the Owner's 'selection for the witness' needs a content-indexed distinction rather than a subject-indexed one".
- why it may matter: the Owner's own intended definitions were never reconciled with any formalization in Gen 9. Whatever `K` is, a later pass should check whether the new canonical foundation contains it.
- importance: high

### B-06. Owner regularity hypothesis for interacting distinctions (H-I)
- kind: conjecture → lean-result (at narrowed scope)
- origin: attributed to the Owner by the Steward's freeze ("Owner regularity hypothesis H-I"; the Owner direction file itself is not in my portion) 2026-11-19; exact-scope theorem by Steward; relabelling forced by reviewer
- sources: `work/1March10/freeze/FREEZE_1M10.md:25-47`; `freeze/FREEZE_1M10_R1.md:6-20`; `work/1March10/lean/Distinctions_r1.lean:1-125,313-400,440-520`; `work/1March10/review/STAGE2_1M10.md:29-80`
- books: I
- statement: Question (commission §1): "What structure lets multiple distinctions act upon or disclose one jointly admissible account without silently changing unrelated qualifications, and what kind of witness supports that claim?" H-I: adding a distinction that only adds information within a fixed joint account family leaves every previously *settled* verdict of an unrelated qualification settled the same way; it can only settle what was open.
  Lean (namespace `CascadeGen9.BookI.Distinctions`): `Extends π F F' := ∀ t, F' t → F (π t)` and `CoversOld π F F' := ∀ s, F s → ∃ t, F' t ∧ π t = s` for a projection `π : σ' → σ`.
  - `introduction_only_adds_information`: if `Extends π F F'` and `∃ t, F' t`, then for every `φ : σ → Prop`: `Entailed F φ → Entailed F' (φ ∘ π)`, `Excluded F φ → Excluded F' (φ ∘ π)`, and `(∃ t, F' t ∧ φ (π t)) → ∃ s, F s ∧ φ s`.
  - `pullback_statuses_iff_covers` (no-information law): under `Extends`, (∀ φ, all four statuses of φ on F equal those of φ∘π on F') ↔ `CoversOld π F F'`. Necessity proof idea: use singleton questions `φ := (· = s)` and the Inconsistent/Excluded components.
  - `witnessed_statuses_iff`: witnessing answer `r` of an introduced distinction with constraint `C : σ → ρ → Prop` keeps every status iff `∀ s, F s → C s r`.
  - `sequential_statuses`: coverage and extension compose.
- evidence/status at Gen 9 end: proved in Lean (r1, sorry-free; clean build reported; unseated; Governor-assessed, counted for Book I). Counterexamples kept: `restricted_vocab_no_coverage` (with only constant questions, a non-covering extension keeps all four statuses — necessity needs the full predicate vocabulary); `coupled_second_settles_first` (a later coupled distinction settles a question about an earlier-introduced distinction while every original question is unchanged; "unrelated" is relative to the projection); `repartition_neither` (replacing a distinction by an incomparable one is neither restriction nor extension). Out of scope by construction: re-partition, withdrawal, reinterpretation, expansion along an embedding, non-functional correspondences, state/time change. Reviewer finding that mattered: r0 mislabelled the iff as the regularity law — the iff characterises adding *no* information, whereas H-I needs only `Extends` + inhabitation.
- why it may matter: clean, reusable monotonicity statement; and CP03 showed `Extends ∧ CoversOld ↔ img (graph π) F' = F`, so it is the projection-graph special case of the relational image used for "changing distinctions" (see B-28).
- importance: high

### B-07. Owner hypotheses routed to Books II and III (recorded from the staged queue)
- kind: later-book-intention
- origin: Owner, 2026-11-18/19 (Intake entries A–I, D, E); Advisor glosses are labelled as such in the source and are not Owner positions
- sources: `work/1March09/placement/staged/CURRENT.md:186-196`; `work/1March05/intake/CURRENT_1March05_intake.diff:8-17`; `work/1March09/placement/staged/CROSS_BOOK_MAP.md:32-42`
- books: II, III
- statement (Owner wording):
  - Item 32 (Book II): "one account can admit more than one distinction alone the same route, one distinction with more than one account on the same route, one route with more than one distinction in the same account, or one route with more than one account on the same distinction" — offered to "stay within our current abstractions".
  - Item 33 (Book II; "third Book III opening proposal"): "a set of routes or organized units that can be present in one and not in another".
  - Item 34 (Book II): adjacency and connection ("currently calling this co-membership(?)") "can't be fundamentally different if they can freely switch, they need to be versions of the same thing with a specific organizational feature or pattern that can convert from true to false".
  - Item 35 (Book II; "second Book III opening proposal"): "two wholes that can be either adjacent or connected as a single whole without negating their independent organization as wholes".
  - Item 36 (Book III; "first Book III opening proposal"): "each whole has a degree of freedom more than routes and organization".
  - Item 37 (Book III planning): concern that "expanding the account of state, time, and history in Book III may have propositional or even exponential growth".
  - Items 20/5/24 (Book II): "orientation" (how a participant is situated relative to a reference within a known whole) vs "position" (the slot) vs "location" (reserved for actual-house claims); what a history must preserve to warrant orientation.
  - Book II boundary (quoted Owner statement): "Interface incidence is deferred because no accepted case yet distinguishes organizations that agree at the bearer-relation level. Reopen the adequacy question when location, position, interface evidence, or another later concept distinguishes such organizations or makes a bearer-level summary lose an intended answer."
- evidence/status at Gen 9 end: all "untested; no definition selected". Item 37 links to Book I summary adequacy (B-18) as the intended tool: find "a separating pair of histories whose proposed summary agrees while a consequential query differs" (Advisor suggestion).
- importance: medium (outside my portion's mathematics; recorded because the text sits in my files)

---

## B. Attribution, reference, admission (1March01, 1March04–05)

### B-08. Attribution = entailment of "the subject is b"; its exact premises
- kind: lean-result
- origin: Steward, 2026-11-18 (question posed by Governor commission 1March01)
- sources: `work/1March01/STEWARD_ACCOUNT.md:5-44`; `work/1March04/lean_candidate/CascadeGen9/Books/I/Attribution.lean:129-131`; `work/1March04/deliverables/BOOK_I_CANDIDATE.md:63-92`
- books: I
- statement: Setting: occurrences `Occ`, candidates `Cand`, a `Possibility` with partial `subject : Occ → Option Cand` (eligible and supported), family `F` of possibilities. `Possible F o b := ∃ ω, F ω ∧ ω.subject o = some b`; `Covered F o := ∀ ω, F ω → (ω.subject o).isSome`; `AttributedOn F o b := Entailed F (ω.subject o = some b)`.
  `attributedOn_iff : AttributedOn F o b ↔ (∃ ω, F ω) ∧ Covered F o ∧ ∀ b', Possible F o b' → b' = b`.
  Consuming it needs a law at the point of use (`transfer_of_attributedOn`, scoped forms `LawHoldsOn`, `LawHoldsOnW` with account-dependent domain). Each premise is necessary (`omit_inhabited`, `sole_candidate_without_coverage`, `omit_no_rival`, `transfer_fails_without_law`, `transfer_fails_outside_scope`, `scope_uncertain_mixed`). Non-circular warrant for exclusion: a record about the situation plus the support law (`attributedOn_of_world_record`); restricting by the attribution itself only restates it (`restrict_to_attribution`).
- evidence/status at Gen 9 end: proved in Lean, sorry-free; survives all later drafts unchanged (r6 baseline). `attributedOn_of_world_record`, the locus/responsibility requirement and the first case module were "not carried" into the integrated candidate (`BOOK_I_CANDIDATE.md:~202`). Non-circularity is a modelling premise the types do not enforce.
- importance: high

### B-09. Failed formulation: attribution as *necessary* for a warranted conclusion; the "bears-on" relation (nearest question, never closed in general form)
- kind: failed-formulation + open-question
- origin: Steward claim r1; defeated by reviewer on an evaluation draw; nearest question stated by Steward, 2026-11-18
- sources: `work/1March01/STEWARD_ACCOUNT.md:20-27,94-123,169-172`; `commissions/1March04/BOOK_I_INVENTORY.md:22` (I05); `work/1March04/deliverables/BOOK_I_CANDIDATE.md:87-89`
- books: I (laws: later VI)
- statement: r1 claimed a conclusion about a named bearer is warranted *exactly when* the observation is attributed to it. Counterexample (abstract form of [case id withheld]): a constraint law along a series path `reading ≤ offer ≤ setting` entails a fact about a bearer's setting although the reading cannot be attributed to that bearer as the limiting device; formal counter-model `transfer_without_attribution`. Second shape ([case id withheld]): two series elements, both closed in some world — overdetermination; a single-subject model picks arbitrarily. Distinction named: what an observation is *about* (≤ one subject per possibility) vs the bearers it *bears on* through laws (often several).
  Nearest question (Steward): "Characterize the **bears-on** relation: how an observation constrains the states of several bearers through stated laws (bounds, minima, series paths), with attribution as the special case where the law reads only the subject. A first target: transfer to `b` is entailed exactly when every member satisfies the indicated condition of `b`. Then exhibit attribution and constraint chains as two sufficient routes to that condition."
- evidence/status at Gen 9 end: only sufficiency results exist: `bears_on_without_attribution` (coverage + correspondence for every possible subject ⇒ target settled without subject settled), `bears_on_needs_coverage` (countermodel), `rival_gives_mixed_not_contrary`. "coverage is **not** claimed necessary." A general bears-on characterisation was never stated or proved; later `Laws`/`Patterns` (2March line) treat laws over families generally.
- why it may matter: this is the bridge from records to law-mediated inference about bearers other than the subject — the core of later "laws/confinement" work.
- importance: high

### B-10. Joint attribution, sameness of bearer, and consuming joint attribution through a law
- kind: lean-result (+ counterexamples)
- origin: Steward (1March04 r2–r5b, 1March05 r6); F04 repair proposed by reviewer; 2026-11-18
- sources: `work/1March04/deliverables/BOOK_I_CANDIDATE.md:76-86`; `COMPOSITION_RESULTS.md:5-16`; `commissions/1March06/basis/BOOK_I_HANDOFF_r6.md:15-17`; `work/1March04/review/REVIEW_STAGE2.md:28,100-102`
- books: I
- statement: (a) For two occurrences, the diagonal, crossed and full families have equal marginal candidate sets while `SameBearer` is Entailed / Excluded / Mixed (`diagonal_crossed_full`); restricting full to the diagonal keeps both marginals (`restrict_full_to_diagonal`); projection of joint pairs equals the marginal under coverage of the other occurrence and is strictly smaller without it. (b) `Excluded SameBearer` ⇔ `Entailed DistinctBearers` only when both occurrences are covered (`excluded_same_iff_distinct_of_covered`; countermodel: one occurrence unattributed everywhere). (c) `JointPossibility` (a *set* of subjects per occurrence) and `JointAttributedOn F o T`; equal joint candidate sets do not separate joint attribution from alternatives (`joint_attribution_vs_alternatives`). (d) Law consumption: member law at one occurrence `JointLawHoldsAt` ⇒ transfer to each member of `T`; collective law `CollectiveLawHoldsAt` ⇒ conclusion about the set as a whole; the all-occurrence forms are strictly stronger. Control `same_bearers_member_transfer_separates`: two families with the same possible bearers `{ca, cb}` both satisfying the law — conclusion about `ca` Mixed on the alternatives family, Entailed on the jointly-attributed family ("Joint attribution, not the bearer set or the law, licenses the transfer").
- evidence/status at Gen 9 end: Lean, sorry-free, r6. Not done: witness/distinction/reading interfaces over `JointPossibility` (B-32); weighted or graded shares.
- importance: medium

### B-11. Candidate-set agreement: what equal candidate sets settle (chapter `Agreement`)
- kind: lean-result
- origin: Steward, 1March05 r6, 2026-11-18 (from Owner-directed "Candidate Sets" working papers, inventory I06)
- sources: `commissions/1March06/basis/BOOK_I_CANDIDATE_r6.md` (§11, quoted in my read); `commissions/1March06/basis/BOOK_I_BOUNDARY_FOR_2March.md:25`; `commissions/1March04/BOOK_I_INVENTORY.md:23`
- books: I
- statement: With `Cands F o := {b | Possible F o b}` and adequacy as in B-18: equal candidate sets settle every extensional property of the set on every class; under coverage of `o`, `AttributedOn F o b ↔ Cands F o = {b}` (`attributedOn_iff_covered_cands_eq`), so on inhabited families covering `o` all four statuses of "the subject of `o` is `b`" are functions of `Cands`. Off that class it fails: equal singletons differ on attribution without coverage; equal empty sets differ on exclusion without inhabitedness (an inconsistent family vs an inhabited family with no subject). For joint questions marginals are not adequate even with coverage (`marginals_not_adequate_sameBearer`), while `JointCands` is (`jointCands_adequate_sameBearer`).
- evidence/status at Gen 9 end: Lean, r6; the r6 files themselves are not loose in the folder (they sit inside the 1March06 candidate; `Agreement.lean` is not in `work/1March06/lean_candidate/`, only the six new chapters are).
- importance: medium

### B-12. Reference: name resolution vs position; silent substitution under register transport
- kind: lean-result + counterexample
- origin: Steward, 1March01/1March04, 2026-11-18
- sources: `work/1March01/STEWARD_ACCOUNT.md:42,57-58`; `work/1March04/deliverables/BOOK_I_CANDIDATE.md:47-53`; `commissions/1March04/BOOK_I_INVENTORY.md:19`
- books: I
- statement: Counterexample `position_transport_changes_denotation` / `silent_substitution`: registers of equal length share one position type, so a position index can change denotation silently although both registers are admitted — a per-register admission certificate (MathTest12 `attr_admitted`) cannot detect it. Name resolution survives, exact under admission (`resolve_iff_name`); without admission a repeated name misresolves (`duplicate_name_control`). Transport needs an explicit correspondence `reg' = e ∘ reg` (`transport_of_corresponds`). Three levels kept distinct: proposed name / resolved register referent / warranted physical referent (`resolved_not_physical`: the last needs a correspondence premise `corr`, never derived). A label whose referent varies across accounts is unresolved on the family; a description can identify on its represented domain and fail on a larger one (`identifies_not_upward`).
- evidence/status at Gen 9 end: Lean. Reviewer note: `transport_of_corresponds` is immediate from its premise (packaging). Surviving objection (1March01): labels *inside* records ("leak" LED etc.) are outside name resolution.
- importance: medium

### B-13. Total subject assignment empties families (why the subject map is partial)
- kind: counterexample / limitation
- origin: Steward, 1March01, 2026-11-18
- sources: `work/1March01/STEWARD_ACCOUNT.md:40,57`
- books: I
- statement: Under the MathTest11 interface, every possibility supplies a subject and support for *every* reading. Then one unattributable reading makes the whole family empty and destroys an unrelated valid inference (`total_inconsistent_of_unattributable`, `totality_blocks_unrelated`). With a partial `subject`, the failure stays local.
- evidence/status at Gen 9 end: Lean (1March01 r2). The fix (`Option`) later caused its own problem: `none` merges absent / unlisted / unattributed (B-22, B-31).
- importance: medium

### B-14. Admission and parthood: no hierarchy premise was ever needed in Book I
- kind: limitation / design finding
- origin: Steward; reviewer F07 (results true by construction), 2026-11-18
- sources: `work/1March04/STEWARD_ACCOUNT.md:58-63`; `work/1March04/deliverables/BOOK_I_CANDIDATE.md:55-61`; `work/1March04/review/REVIEW_STAGE2.md:31,82-90`; `work/1March06/deliverables/BOOK_I_1March06_CANDIDATE.md:130-137` (file-relative)
- books: I, II
- statement: "Every Book I inference needs only families of accounts (`σ → Prop`) with per-account relations." Parthood is a separate relation with no hierarchy, acyclicity or partition premise; "No checked inference used one". Admission certifies neither reference (`total_not_faithful`) nor support (`admitted_unsupported`); parthood supplies no step witness. Nesting/overlap/grain are handled by an explicit map π (function) or relation `WithinOn`. "No full higraph formalism (Harel edges between blobs, orthogonal components) is imported: edges are atom-level and account-indexed."
- evidence/status at Gen 9 end: Lean, but the reviewer marked `cyclic_parthood_units`, `step_not_determined_by_parthood`, `admitted_unsupported` as `Iff.rfl`/free-parameter facts — "controls and packaging, not findings". Substantive pair: `incomplete_check_fails` / `complete_check_extends`.
- importance: low

---

## C. Records, verdicts, determination (1March04)

### B-15. Verdict labels are not compositional; five inquiry states
- kind: lean-result + counterexample
- origin: Steward; stage-1 reviewer independently produced the same rival; 2026-11-18
- sources: `work/1March04/deliverables/FOUR_STATUS_TABLE.md:15-26`; `BOOK_I_CANDIDATE.md:17-45`
- books: I
- statement: On `Bool × Bool`, the query pairs `(fst, snd)` and `(fst, ¬fst)` both carry labels (Mixed, Mixed), yet their conjunctions are Mixed vs Excluded and disjunctions Mixed vs Entailed (`labels_not_compositional_and/_or`). Hence any calculus on verdict labels (incl. four-valued evidence logics) is unsound for joint queries; consumers need the joint family, a joint witness or a certified summary. Fifth state `unopened` (no beginning family) distinct from `Inconsistent` (`hasVerdict_exists/_unique`). Qualification `qualify F q := F ⊓ q` commutes at fixed meaning; Entailed/Excluded survive onto an *inhabited* result; Mixed survives iff both answers survive (`qualify_mixed_iff`); negation swaps Entailed/Excluded. Controls: qualifying by the query is circular (`entailed_of_qualify_by_query`); a record of the consequent leaves the antecedent open while the contrapositive is sound; reopening an excluded account is not a restriction; membership can change with the verdict fixed.
- evidence/status at Gen 9 end: Lean. Reviewer: `unopened ≠ inconsistent` is a design decision true by definition. Four-valued logic "compared, not adopted".
- importance: medium

### B-16. Condition-indexed records, persistence vs onset, range readings
- kind: lean-result (premise slots) + counterexamples
- origin: Steward repairs driven by development cases, 2026-11-18
- sources: `work/1March04/STEWARD_ACCOUNT.md:50-56`; `BOOK_I_CANDIDATE.md:42-45`; `BOOK_I_HANDOFF.md:35-40`
- books: I (→ III for time, → later quantity layer)
- statement: A record qualifies the state under *its* observation condition (`atCondition`); carrying it to another condition needs a persistence premise (`transfer_of_persistence`, countermodel without). Persistence over a set of conditions does not settle onset (`persistence_on_not_onset`). Range readings `within`: for monotone `g`, a threshold verdict is Entailed above the range, Excluded below, Mixed when the range straddles; reading a tolerance band as its nominal value overstates (`nominal_vs_range`).
- evidence/status at Gen 9 end: Lean; reviewer: the persistence lemmas "carry no content beyond their premise" — value is naming the slot. Explicitly missing: "time-integrated quantities (volume = rate × time; CO dose)… A later book needs a quantity and law layer"; one-sided bounds (residual R5).
- importance: medium

### B-17. Minimal determining record: a false claim, its repair, and the admissible-class programme (inventory I13)
- kind: failed-formulation → lean-result → open-question
- origin: Steward claim; refuted by reviewer (F01); Owner then made it directive part 2 (B-01); 2026-11-18
- sources: `work/1March04/review/REVIEW_STAGE2.md:25,115-123`; `work/1March04/lean_candidate/CascadeGen9/Books/I/Determination.lean:246-249`; `work/1March04/deliverables/BOOK_I_HANDOFF.md:26-30`; `work/1March06/lean_candidate/Evidence.lean:63-73,122-159`; `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:15-38`; `work/1March06/review/stage2/REVIEW_STAGE2_RF.md:51-70`; `work/1March07/closeout/RULING_VERIFICATION.md:85-98`
- books: I
- statement: False claim (c1/c2): "the coarsest determining record need not exist". Refutation `indicator_coarsest`: for any `F, φ`, the indicator of `φ` determines `φ` and factors through every determining record `r` (`∃ g, ∀ s ∈ F, decide (φ s) = g (r s)`); so unrestricted minimality is trivial, and determining records merely fail to form a chain (`incomparable_determining_records`).
  Repair (chapter `Evidence`): fix a readout class `obs : ι → σ → V` *before* the query; `Settles F obs φ J := DeterminesOn F (comb obs J) φ` for `J : Finset ι`.
  - `settles_iff_separates : Settles F obs φ J ↔ ∀ s t, F s → F t → φ s → ¬φ t → ∃ i ∈ J, obs i s ≠ obs i t`.
  - `exists_minimal` (given some finite settling option; well-foundedness of `Finset`).
  - `minimal_unique_of_inter_closed`: if settling options are closed under `∩`, the minimal one is unique. `necessary_unique_minimal`: if the set of *necessary* readouts settles, it is the unique minimal option.
  - `pair_settles_neither_alone`; `discriminator_of_settles_mixed`; `no_option_of_indistinguishable` (obstruction); `PerformableSettles` / `discriminator_not_performable` (in-class ≠ performable).
- evidence/status at Gen 9 end: Lean, sorry-free. Open/limits: (i) "No formal constraint prevents `obs` from encoding `φ`" — query-independence is an audit discipline (`indicator_in_class_trivial` is the adverse control); two of the library's own controls smuggle the indicator (use `Population.probe_options`/`probe_obstruction` as the genuine examples; `probe_options` proves `Settles` not `MinimalSettles`). (ii) Reviewer's non-existence witness not formalized: `σ = ℚ`, `φ x := x > 0`, admissible records `r_ε := {x ≥ ε}`, ε > 0 — every `r_ε` determines, none is minimal. (iii) Empty family: `∅` is minimal for every query. (iv) Uniqueness never exercised on drawn material. (v) inclusion-minimal *closing levels* with the pinned `KeyLevels`, and "endpoint tests on a declared interval" (inventory I13) never taken up.
- why it may matter: the "what would settle it" inference is the practical output of Book I for an inspector; (ii) and (v) are concrete unproved targets.
- importance: high

### B-18. Summary adequacy = factoring; route summaries
- kind: lean-result + counterexamples
- origin: Owner-directed "Joint Possibilities" adequacy criterion (inventory I19); formalized by Steward; converse supplied by reviewer; 2026-11-18
- sources: `work/1March04/lean_candidate/CascadeGen9/Books/I/Summaries.lean:100-102,136-137`; `work/1March04/deliverables/COMPOSITION_RESULTS.md:18-25`; `work/1March06/deliverables/SUMMARY_MATRIX.md:1-21` (file-relative); `work/1March06/lean_candidate/Joins.lean`; `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:154-178`; `stage2/REVIEW_STAGE2_RF.md:137-148`
- books: I (→ II, III)
- statement: `Adequate 𝒜 sm Qy := ∀ F G ∈ 𝒜, sm F = sm G → (Qy F ↔ Qy G)`; `adequate_iff_factors`: adequate on a class iff the query factors through the summary on that class. Route queries over a family with per-account relation `acc`: `PossibleRoute` (some account), `EveryRoute` (each account has some route), `ParticularRoute` (one route in every account).
  - Pooled union of edges: adequate for none (`pooled_false_route`: account 1 has only `s→m`, account 2 only `m→t`; pool has a route no account has).
  - Common intersection: `particularRoute_iff_common_path : ParticularRoute F acc a b ↔ (∃ w, F w) ∧ ∃ ms, PathIn (Common F acc) a ms b`; but loses `EveryRoute` (`common_loses_route`: `s→m₁→t` vs `s→m₂→t`).
  - `ReachSummary` (set of per-account reachability relations): adequate for Possible and Every, not Particular; strictly coarser than the set of per-account relations (`reach_strictly_coarser`).
  - `OneStep.Examples.union_loses_jointness`: two-way account vs split family of opposite one-way accounts have equal unions of step sets.
- evidence/status at Gen 9 end: Lean. Open: (i) reviewer-required *compositionality* never built — "for glued components, reachability between interface nodes of the glue equals the transitive closure of the union of the component summaries… No interface, cut or compositional summary is provided"; (ii) interface-restricted summary (`I × I`) with the "interface leak" control not built; (iii) `ReachSummary` is just "the per-account answer table of the declared route-query class… the route analogue of the indicator triviality"; (iv) positive adequacy "close to trivial"; I19 exercised on drawn material only in prose. Later (2March03) `RoutePairs` keeps the account with each path; "Bare reachability bits are inadequate after record restriction" (`BOOK_I_MATRIX.md:~377`).
- why it may matter: Owner's item 37 names summary adequacy as the tool against combinatorial growth in Book III; a *useful* certified summary is still missing.
- importance: high

### B-19. Change descends through a readout iff commuting ⇔ determination of post-change readout queries
- kind: lean-result
- origin: reviewer-supplied proof (N4), inserted by Steward in r4; 2026-11-18
- sources: `work/1March04/lean_candidate/CascadeGen9/Books/I/Determination.lean:283-285`; `work/1March04/STEWARD_ACCOUNT.md:55,68`
- books: I (→ III change/state)
- statement: `commute_iff_determines [Nonempty β] {F : σ → Prop} {T : σ → σ} {obs : σ → β} : (∃ T' : β → β, ∀ s, F s → obs (T s) = T' (obs s)) ↔ ∀ c : β, DeterminesOn F obs (fun s => obs (T s) = c)`. Proof idea (←): define `T' v := obs (T s)` for a chosen `s ∈ F` with `obs s = v` (choice), well-defined by determination. Companions: `change_not_descends_without_commute`, `same_visible_effect_different_change` (two account-changes with the same visible effect).
- evidence/status at Gen 9 end: Lean (uses `Classical.choice`); "compiled cleanly but [was] not separately re-reviewed after insertion". The earlier version's commuting premise "restated its conclusion".
- why it may matter: the natural seed for dynamics on readouts (when does an observed-level transition system exist) in a state/time book.
- importance: medium

### B-20. Information order on presentations, four revision operations, finite support (inventory I08)
- kind: lean-result + counterexamples + open-question
- origin: Owner directive part 1; Steward construction; reviewer corrections; 2026-11-18
- sources: `work/1March06/deliverables/BOOK_I_1March06_CANDIDATE.md:33-55` (file-relative); `work/1March06/lean_candidate/Revision.lean:351-396`; `work/1March07/closeout/RULING_VERIFICATION.md:30-65`; `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:42-69,182-201`; `stage2/REVIEW_STAGE2_RF.md:72-84,156-166`
- books: I
- statement: `Pres` = (base family, set of record tokens); `Pres.sem interp` = base ∩ all token interpretations; `PLe P Q := P.base = Q.base ∧ P.recs ⊆ Q.recs` (defined on tokens only).
  - `sem_le_of_le`: `PLe P Q → Q.sem ≤ P.sem`; converse false (`equivalent_not_comparable`: `interp _ s := (s = true)`, `P = ⟨⊤,{false}⟩`, `Q = ⟨⊤,{true}⟩` — semantically equal, incomparable).
  - Joins: `incompatible_refinements` (each consistent, join not); `consistent_join_settles`.
  - Addition preserves Entailed/Excluded given a consistent result. Withdrawal can reopen; `withdraw_redundant_preserves` (if the remaining family already satisfies the token, the family is unchanged). Reinterpretation is non-monotone; preserved if `P.sem new ≤ P.sem old` and consistent. Expansion along an embedding `ι : σ → σ'` can reopen; preserved under closed-world premise `∀ t, F' t → ∃ s, F s ∧ ι s = t`.
  - Finite support: `adverse_limit` on `σ = Option ℕ`: `adverseChain n` contains `none` and all `some m` with `m ≥ n`; decreasing; every stage Mixed for `(· = none)`; each `some k` eventually eliminated; limit entails `(· = none)`. Sufficient conditions for `Entailed (chainLimit F) φ → ∃ n, Entailed (F n) φ`: `finite_stage_of_finite_rivals` (`{s | F 0 s ∧ ¬φ s}` finite), `finite_stage_of_finite`, `finite_stage_of_stabilizes` (`∀ n ≥ N, F n = F N`). Entailment is Scott-open only relative to a query with finite rival set (`scott_open_of_finite_rivals`).
- evidence/status at Gen 9 end: Lean, sorry-free, Governor-accepted. Corrections/limits: Steward account's "withdrawal … preserved **iff** redundant" is false as stated (only "if" proved; if the token was never present withdrawal changes nothing); stabilization is *not* a special case of finite rivals (reviewer counter-chain: constant after stage 1 with infinite stage-0 rival set). Open: (i) compact case — "Cantor space, cylinder records and a query on one coordinate have infinitely many rivals, yet settle finitely" (not covered; a compactness theorem "accounts compact, records closed, query clopen" was the reviewer's expected positive result); (ii) limit inconsistent while every stage inhabited (`Fₙ = {m ≥ n}`) "not treated"; (iii) expansion has "two unconnected models" (`Revision` changes the account type; `Register` grows a register over a fixed world type), `expansion_preserves_of_closed` "is not applied anywhere"; closed-world premise is sufficient, not necessary (query-relative necessary condition unstated); a relational analogue via `Orders.entailed_backward`/`roundtrip_eq_iff` was "read, unchecked: no bridge … was proved"; (iv) reinterpretation and expansion are modelled as parameter changes, not operations on `Pres`; (v) "Not imported: Scott's entailment relation, continuous lattices, domain completion"; MathTest08's token-level Scott comparison never taken up; (vi) finite support never exercised on drawn material.
- why it may matter: (i) is a well-posed theorem that would answer the Owner's "properties a practical record system would need".
- importance: high

### B-21. Safe joins: rectangularity and the multivalued dependency
- kind: lean-result
- origin: Steward, 1March06 (Owner directive part 5; comparison with incomplete-information databases), 2026-11-18
- sources: `work/1March06/lean_candidate/Joins.lean:201-270`; `work/1March07/closeout/RULING_VERIFICATION.md:143-151`; `work/1March04/deliverables/COMPOSITION_RESULTS.md:15-16`
- books: I
- statement: `Rectangular F f g := ∀ w w', F w → F w' → ∃ w'', F w'' ∧ f w'' = f w ∧ g w'' = g w'`. `product_eq_joint_iff : (f '' F) ×ˢ (g '' F) = JointImage F f g ↔ Rectangular F f g`. For `T : Set (A × B × C)`: `MVD T := ∀ a a' b c c', (a,b,c) ∈ T → (a',b,c') ∈ T → (a,b,c') ∈ T`; `natJoin_eq_iff_mvd : natJoin T = T ↔ MVD T`; `mvd_of_fd` (FD `B → C` suffices); `subset_natJoin` always. Dictionary: worlds = accounts; projection = image of the joint family; certain answer = `Entailed`. Earlier: a pair of records can determine a query neither determines alone; pinned `noSpurious_iff_mixingClosed` (keyed rejoin exact iff mixing-closed).
- evidence/status at Gen 9 end: Lean, exact iffs verified by the 1March07 verifier.
- why it may matter: same phenomenon reappears as "rectangular coherence" for records (B-27) and as the joint/marginal obstruction for state (B-04); a single abstraction (product structure of a relation) covers all three — Gen 9 never unified them.
- importance: medium

### B-22. Listed / unlisted / absent bearers; register vs world coverage; register growth
- kind: lean-result + open-questions
- origin: Owner directive part 3; Steward; verifier qualifications; 2026-11-18/19
- sources: `work/1March06/deliverables/BOOK_I_1March06_CANDIDATE.md:68-84` (file-relative); `work/1March07/closeout/RULING_VERIFICATION.md:100-126`; `work/1March06/review/stage2/REVIEW_STAGE2_RF.md:86-100`; `work/1March06/deliverables/HANDOFF_1March06.md:44-51` (file-relative)
- books: I
- statement: World-relative `bear : σ → Occ → Option B` (absent = `none`), injective register `reg : C → B`; slots `ListedAs / Unlisted / Absent` exhaustive and exclusive. The earlier `Option Cand` subject view merges unlisted and absent (`r6view_merges`), so it cannot answer "some bearer exists" (`some_bearer_not_r6`) and hides world sameness (`sameness_hidden_by_unlisted`). A singleton listed set can coexist with a surviving unlisted bearer (`singleton_listed_unlisted_open`); extended summary `ExtCands` certifies listed attribution on inhabited families. `RegisterExhaustive` gives `covered_iff_of_exhaustive`. Growth along a correspondence keeps listed attribution/exclusion (`listed_survives_growth`), silent substitution breaks them.
- evidence/status at Gen 9 end: Lean. Verifier corrections: register coverage ⇒ world coverage *without* exhaustiveness; exhaustiveness is needed only for the converse (the docstring had it reversed; corrected later in the 2March line). Unproved: that `ExtCands` or `RegisterExhaustive` *suffices* for world existence or sameness ("`ExtCands` is per-occurrence and carries no joint information, so it cannot in general certify sameness"); necessity of a correspondence for growth (only sufficiency + one counterexample); `five_states_distinct` is an exhibition across two types, not a five-way disjointness theorem. Open obligations: "Register growth with a non-injective or merging correspondence is not treated"; world coverage means "some bearer exists", while "every bearer is in type `B`" is assumed by choice of `B`.
- importance: medium

### B-23. Coarse attribution usable as a premise; overlap needs a relation
- kind: lean-result + open-questions
- origin: Owner directive part 4; Steward; 2026-11-18
- sources: `work/1March06/lean_candidate/Coarse.lean:118-120`; `work/1March07/closeout/RULING_VERIFICATION.md:128-141`; `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:105-150`; `stage2/REVIEW_STAGE2_RF.md:102-135`; `work/1March09/placement/staged/BOOK_I_MATRIX.md:~374-376`
- books: I (→ II)
- statement: For a function grain map `π : Cand → K`, `coarsen S π` is again an attribution setting and `coarse_attributedOn_iff : AttributedOn (pushF π F) o k ↔ (∃ ω, F ω) ∧ Covered F o ∧ Cands F o ⊆ π⁻¹'{k}`. `two_stage_iff` (composition of grain maps is associative for the attribution query); `whole_settled_parts_open`; `coarse_transfer` (a law indexed by `K` — π-invariance enforced by typing). Overlap: relation `WithinOn R`; `overlap_two_wholes` (within both wholes simultaneously); `no_function_represents_overlap`. Routes: `route_projects` (fine ⇒ coarse), `join_of_witness : h = h' ∨ Route s h h' → …` (shared witness or fine internal route in the same account suffices to realise a coarse join as a fine route). Earlier counterexample `Grain.Examples.projected_join`: two distinct fine contacts with one coarse label give a coarse route with no fine route, refuting the *pinned* `Cascade.Coarsening.RoutesLift` and `ReachExact` for a surjective π; a witnessed internal step repairs the fine route but not `RoutesLift`.
- evidence/status at Gen 9 end: Lean. Limits/open: `no_function_represents_overlap` is for one family and functions into the same whole type ("A set-valued map `Cand → Set K` would represent the overlap"); "No transfer theorem consumes `WithinOn` as the premise of a next inference"; "a relational coarse setting with exclusive attribution is not constructed"; `join_of_witness` is sufficiency only (rulings said "requires"); `route_projects` sends internal steps to coarse self-loops, so its `TransGen` may be a spurious "positive" coarse self-route (CP02 finding); the reviewer's candidate-duplication rival (splitting a shared candidate into `(c, w)` pairs changes identity and flips Entailed/Mixed on fine queries) unaddressed. Later: `Orders.pushF_eq_img` (by `rfl`) places `pushF` as a relational image; "`Coarse` is still not consumed by Book II"; a useful "directional entry-to-exit premise remains open".
- importance: high

### B-24. Populated higraph chain and its honest standing
- kind: lean-result (control) + limitation
- origin: Steward; two BLOCKING reviewer findings repaired; verifier qualifications; 2026-11-18/19
- sources: `work/1March06/deliverables/POPULATED_HIGRAPH.md` (whole file); `work/1March06/STEWARD_ACCOUNT.md:13-23,77-91`; `work/1March06/review/stage2/REVIEW_STAGE2_RF.md:110-124`; `work/1March07/closeout/RULING_VERIFICATION.md:153-215`; reviewer's chain criteria `work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:205-215`
- books: I
- statement: Atoms e1,e2 ∈ A, e3 ∈ B, e4 unlisted; `W ⊇ A ∪ B`, `Z` overlaps A and B; eight accounts k1–k8 each fixing bearer of `o`, of `o'`, and directed edges. Records r1 ("o has a bearer"), r2 ("no edge e4→e3"), r3 ("e3 is not the bearer of o") cut {k1..k8} to {k1,k2,k3,k7}; "bearer of o is in A" goes Mixed → attributed with constituent open; with law hypothesis `LawA` the scoped transfer gives "A feeds B". **Stop:** "the bearer itself reaches e3" is Mixed (k7: bearer e1, only edge e2→e3 — an apparent join) (`chain_stops_at_join`).
- evidence/status at Gen 9 end: Lean; chain "valid for this stipulated edge table, not for every table". History worth keeping: first version was vacuous twice — record r3 *was* the conclusion and the "law" was proved by enumerating the target family and was equivalent to the conclusion there (false one stage earlier). Residual qualifications: `chain_repaired` adds r5 = "the bearer has a direct edge into e3", which "implies the conclusion pointwise, for every edge table" (illustration of the missing premise, not an inference); `law_alone_insufficient` proves mixedness of a *different* proposition than the chain's conclusion; non-implication "conclusion ⇏ law" exists only in reviewer scratch (`review/stage4/scratch/Stage4Copy.lean`, `rf_concl_not_implies_law`); the chain runs on world bearers and "never exercises" the register distinction; most abstract theorems are "never called" by the population ("parallel control", not reuse). The reviewer's nine criteria for a valid record→premise chain (account identity, no pooling, only Entailed becomes a premise, no ∀∃→∃∀, π-invariance, declared scope of adequacy, warrant labels, hypotheses discharged on the populated family, dependency integrity) are a reusable checklist.
- importance: medium

### B-25. Release evaluation of the frozen Book I (1March07)
- kind: limitation / status
- origin: Steward (independent of construction) + verifier subagent, 2026-11-19
- sources: `series/1March/CURRENT_1March.md` (1March07 section); `work/1March07/CHECKPOINT.md`; `work/1March07/closeout/RULING_VERIFICATION.md` (all); `work/1March09/placement/staged/BOOK_I_MATRIX.md:~366-378`
- books: I
- statement/result: 24 fresh evaluation families: "11 successful / 12 qualified / 1 insufficient / 0 adverse; capabilities C1–C7 QUALIFIED PASS; no material defect; documentation-only correction recommended before release". Documentation overclaims found (all later corrected statement-identically in the 2March line): closed-world premise called necessary (only sufficient); coverage direction reversed; "requires a shared witness" (only sufficiency); "only through an explicit correspondence" (necessity unproved); "readout class fixed independently" is a discipline not a theorem; two controls use the query indicator/duplicated readouts.
- evidence/status at Gen 9 end: Book I never released or seated; disposition T-0001 and installation plan "prepared, not enacted". The live `lean/` Book I entry stayed "Destination only" with title "Book I — Bearers, Distinctions, and Records" and stub modules `Books.III`–`Books.VI` (`work/1March07/closeout/INSTALLATION_PLAN_1M06-BookI-F1.md:22-49`).
- importance: low

---

## D. Steps, routes, grain (1March03, 1March04)

### B-26. One-step participation at a grain: results, premises P1–P3, and limits
- kind: lean-result + counterexamples + limitation
- origin: Governor question (queue items 2, 7); Steward construction; reviewer M1–M6 and probe `ProjAll`; 2026-11-18
- sources: `work/1March03/OPENING_ACCOUNT.md:31-115`; `work/1March03/review/REVIEW.md:29-112`; `work/1March03/STEWARD_ACCOUNT.md:7-28,117-131`; `work/1March03/lean_proposed/CascadeGen9/Books/I/OneStep.lean:70-71,122-123,134-135,165-170,214-227`; `work/1March04/deliverables/BOOK_I_CANDIDATE.md:130-146`; `COMPOSITION_RESULTS.md:27-44`
- books: I (→ II routes; → IV interaction for interventions)
- statement: Account = ordered relation `r` on bearers. `RouteVia r I a b := TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a b`.
  - D1/D2: `r a b ↔ RouteVia r ∅ a b`; `direct_iff_robust : r a b ↔ ∀ I, RouteVia r I a b` (monotonicity + D1; within one fixed account only).
  - Interventions need a modularity premise: P3 `ModularIntervention r r' m := ∀ x y, x ≠ m → y ≠ m → (r' x y ↔ r x y)`; step-level P3s and edge-set P3E `ModularStepsIntervention r r' E := ∀ x y, ¬E x y → (r' x y ↔ r x y)` (P3 ⊊ P3s by example; needed for a valve/seal acting on one pipe). Routes: survive an intervention preserving the route's own steps (`routeVia_survives_modularOn`); are lost only by blocking (`route_lost_of_block`: every route passes `m`, `m` has no steps afterwards, no steps added); modularity alone never removes a route; two independent routes (disjoint intermediates) — at most one lost to a modular intervention at one bearer.
  - Grain: `Proj π s A A' := A ≠ A' ∧ ∃ x y, π x = A ∧ π y = A' ∧ s x y`; P1 `LiftLaw` (coarse step = existential projection) vs rival `ProjAll` (every constituent of A steps into A'); the same fine record gives different coarse steps under the two laws (`lift_law_choice_matters`); any functional lift law makes the fine record decisive (`law_determines`); no lift law ⇒ fine record conflates coarse steps; whole-level step Entailed with realizing constituent Mixed (`descent_unsettled`); opposite constituents give both coarse directions.
  - Direction (item 7): three families with "connected" Entailed in all — two-way, split (opposite one-way accounts), confined — give statuses for `a→b` / `b→a` / both: (E,E,E), (Mixed,Mixed,Excluded), (E,Excluded,Excluded). A connection-only record does not determine direction; a record of ordered steps does.
  - Traversal: P2a (observed traversal realised by a route) vs P2b (by a step — "the one-step premise itself"); a direction observed under one operating condition does not transfer to another (`test_direction_not_transferred`).
  - Permitted vs realised: `StepAccount` with `realized ≤ permitted`; condition-indexed permission needed for a pressure-seated seal (`seal_not_condStep`).
- evidence/status at Gen 9 end: Lean r2, sorry-free; "retained at conditional scope with no fresh evaluation of r2". Reviewer: D1 is definitional; P2b conclusion-encoding; `ModularOn` on a route's own bearers is "a restatement-level premise" (N1). Limits: `π` total function = single-level partition (overlapping wholes, multi-level nesting not representable); temporal/installation order outside; a grain that changes between tests has no fixed comparison; residual R6 — "a hazard that touches more than one bearer" violates single-bearer P3. Missing theorem later supplied elsewhere: `RouteVia r I a m → RouteVia r I m b → m ∈ I → RouteVia r I a b` (as `Reach.routeVia_trans`, 2March04).
- why it may matter: P3/P3s/P3E are the embryo of an intervention calculus (Book IV); the lift-law choice is the precise form of "what does a relation between wholes mean".
- importance: high

### B-27. Records combined under a shared reading: marginal vs joint qualification; rectangular coherence (1March09)
- kind: lean-result + open-questions
- origin: Steward chose the question (Owner item 30 as home; Owner-approved commission); blind reviewer independently named the same failure and supplied the decisive rival; 2026-11-19
- sources: `work/1March09/STEWARD_ACCOUNT.md:68-131,176-181`; `work/1March09/lean_candidate_changed/CascadeGen9/Books/I/Readings.lean:137-160,206-240,266-290,343-348`
- books: I (consumer in II: `ReadLinks`)
- statement: Record with interpretation `ι : ρ → Qualification σ`; `marginal ι s := ∃ r, ι r s`. Two records with coherence relation `C : ρ₁ → ρ₂ → Prop`: `jointQ C ι₁ ι₂ s := ∃ r₁ r₂, C r₁ r₂ ∧ ι₁ r₁ s ∧ ι₂ r₂ s`; `marginalQ := marginal ι₁ ⊓ marginal ι₂`.
  1. `jointQ ≤ marginalQ`; marginal Entailed/Excluded are sound on an inhabited joint family, but marginals can turn Entailed into Mixed.
  2. `marginal_hides_inconsistency`: joint family Inconsistent while the marginal family is inhabited and settles queries.
  3. `same_qualification_opposite_verdicts`, `same_marginals_opposite_coherence` (record-level Diag/Cross), `relabel_is_recoherence`: neither the qualification nor the interpretation identifies a record.
  4. `IsRect C` (C is the product of its projections) ⇔ `Lifts C` (`lifts_iff_rect`); `jointQ C ι₁ ι₂ = marginalOn (dom C) ι₁ ⊓ marginalOn (cod C) ι₂` for all interpretations iff `IsRect C` (`joint_eq_of_rect` + `rect_of_coord_eq`, the latter via coordinate interpretations on `ρ₁ × ρ₂`); for one fixed pair of interpretations rectangularity is not necessary; unrestricted equality needs every reading to occur.
  5. Carrying readings inside the account (`σ × ρ₁ × ρ₂`) restores order-free qualification with the same Entailed/Excluded verdicts (`joint_iff_ext`).
  6. `marginal_of_isEmpty`: a record with no reading admits no account.
  7. `image_jointQ_comm`: jointly-read qualification commutes with the image along an account correspondence when each reading has a same-index counterpart per related pair; per-pair agreement of qualifications alone is not enough.
- evidence/status at Gen 9 end: Lean r1, sorry-free, no `Classical.choice`; Governor-assessed "fulfilled at bounded theorem/discovery scope", accepted by Will; unseated. Honest result: the presentation is verdict-equivalent to the reviewer's rival (fold the reading into the account), so no record type was earned; the shared conclusion is "whatever carries a combination of records must retain the reading jointly with the account". Reserved/open: whether `Records.readings` (join of readings) "should carry a usage restriction or be migrated"; "the empty-reading convention" (inconsistent vs uninformative); persistence of a coherence premise across observation conditions; Book II placement of `ReadLinks` disputed and "recorded, not resolved"; a later unassessed report (2March09) that reading a link without a state/opening index "can entail a route the original denies"; 1March10 added `second_record_image_loses` (the joint reading must be retained whenever another record may later read the same distinction).
- importance: high

### B-28. Distinction forms, witnesses, and the bridge to the relational image
- kind: lean-result + generalization-lead
- origin: Steward (1March10) with reviewer rivals; bridge audit by CP03 Steward; 2026-11-19
- sources: `work/1March10/lean/Distinctions_r1.lean:38-125`; `work/1March10/review/STAGE2_1M10.md:52-80`; `work/BookI_Full_Checkpoint03/supplement_EC/CP03EC_Bridge.lean` (whole file); `supplement_EC/STEWARD_ACCOUNT.md:66-75`; `inspection/CP03Rival.lean`
- books: I
- statement: (a) On a fixed account type, an answer map `d : σ → ρ`, a partition of `σ` into cells, and a functional total relation are equivalent encodings; a `Readings.Interp` is a distinction iff its cells partition; "An *operation* is not a further kind of distinction" — operations are answering (restriction), introducing (extension along a projection), re-partition, withdrawal, reinterpretation, expansion. (b) Witnesses: `EachWitness` (∀ account ∃ witness) vs `CommonWitness` (∃ witness ∀ account); common ⇒ each, not conversely except on a single account; individually possible ⇏ jointly possible; pairwise co-possible ⇏ jointly possible (three attributions `x=1, y=1, x≠y` on `Bool×Bool`); a label common to all accounts need not name a common bearer; both transfer across a covered extension. (c) Bridges (audits, not candidate content): `Extends π F F' ↔ img (graph π) F' ≤ F`; `CoversOld π F F' ↔ F ≤ img (graph π) F'`; both ↔ `img (graph π) F' = F`. At `σ := Possibility S`: `CommonWitness F (ω.subject o = some b) ↔ ∃ b, AttributedOn F o b` (by `Iff.rfl`); `Possible F o b ↔ ∃ ω, answer F (subject o) (some b) ω`; `EachWitness F (ω.subject o = some b) ↔ (∃ ω, F ω) ∧ Covered F o`.
- evidence/status at Gen 9 end: (a),(b) Lean r1; (c) compiled audits only. `Distinctions` has **no consumer** ("only the Book I entry imports it"; cross-book entry X-20 blocked). The status laws of B-06 were never transported to general relations (`Orders.img`); "it is a family-level identity only". `IsPartition` is over the whole type; `IsPartitionOn` is the admitted-family form. Excluded by scope: graded support, defeasible defaults.
- why it may matter: unifying `Distinctions` (projection), `Coarse.pushF` (function image), `Correspondence`/`Orders` (relational image) under one "change of account type along a relation" was identified but not done — a direct generalization lead: prove B-06's laws for relations with coverage/agreement.
- importance: high

---

## E. Open rows and deferred extensions

### B-29. Partial questions / applicability across a correspondence; composing correspondences; single-family commutation
- kind: open-question / dependency-unestablished
- origin: Governor-fixed coverage schedule (CP02) with reviewer derivations, 2026-11-19 (mathematics from 2March05/1March08, outside my portion)
- sources: `work/1March09/placement/staged/BOOK_I_MATRIX.md:~387-390` (rows B1-R29–R32); `:322-328` (R24)
- books: I, II
- statement: (R29) "No claim may carry a partial question's answer or applicability across a relation; a dummy 'absent' value changes verdicts" — no transport of applicability or bearer across an account relation was proved; a reviewer argues it fails without a bearer-respect premise ("a definitional argument, not a Lean countermodel"). (R32) Neither branch composes partial relations or represents several candidate warranted relations; the tempting "readable along R;R′ ⇒ readable along R" fails under partiality ("reviewer derivation, unchecked"). (R30 sub-question) an exact *single-family* criterion for a commuting source reading exists only as a reviewer probe (`Stage2Probe.exists_dReading_fixed_iff`, with `constancy_not_necessary`); "the relative-uniform form … is unchecked". (R31) equal families/verdicts do not carry the source witness — "A downstream use must carry the account pair, not the target verdict alone." (R24) general rule "a qualification that factors through any predicate constant on the family keeps all accounts or none" — half present (`qualify_of_not_discriminates`), deferred.
- evidence/status at Gen 9 end: R29 "Unresolved and consequential" (later conditionally established under 2March07 with all premises as hypotheses; reported "premises unexercised"); R32, R24 deferred; R30 sub-question open.
- importance: medium

### B-30. CP03: formal types vs intended readings; no physical content in distinctions
- kind: limitation
- origin: Steward + separated reviewer, 2026-11-19
- sources: `work/BookI_Full_Checkpoint03/STEWARD_ACCOUNT.md:45-66`; `checkpoint/CP-B1-03_candidate.md:59-77,114-145`
- books: I
- statement: Across Book I "the formal object is a *status of possibilities under supplied premises*, not a record, a condition, a record-qualifying question or a witness-selecting operation". Specific pressure point: the subject projection `Possibility.subject : Occ → Option Cand` "carries absence, non-listing and non-attribution in one `none`, and one bearer per occurrence". Not representable: provenance (observed / reported / stipulated — "Book I gives the same `Qualification` either way"); defeasible general claims ("typically", "most likely") — entering them as exact laws "manufactures verdicts"; questions that presuppose part of their answer (a smuggling hazard: the presupposition must be a named premise separate from the query); a boundary choice that reclassifies the *condition itself* (loss vs delivered quantity), i.e. a change of distinction changing a condition's identity, not only its bearer; magnitudes (3 of 5 fresh cases needed quantities).
- evidence/status at Gen 9 end: checkpoint returned for Governor assessment; never placed; the definition-construction commission it gated was never issued in this portion.
- importance: medium

### B-31. Presence of a condition vs its attribution to a candidate (proposed row B1-R36)
- kind: open-question
- origin: reviewer objection, verified in Lean and adopted by Steward, 2026-11-19
- sources: `work/BookI_Full_Checkpoint03/checkpoint/CP-B1-03_candidate.md:64,143`; `inspection/CP03Rival.lean` (last example); `STEWARD_ACCOUNT.md:48-51,105`
- books: I
- statement: Since `EachWitness` at the subject projection ≡ inhabited ∧ `Covered`, "condition present, bearer unresolved" is formally only "every admitted possibility assigns some listed candidate". "The occurrence `o` and its content are indices of the setting; presence is a premise." Owner candidate (2) (a real condition, not weakened to hypothetical) "cannot be stated distinctly … without a presence predicate or a provenance grade". Proposed smallest test: state a world-relative presence predicate beside `subject` and separate a case where no condition is established from one where it is reported.
- evidence/status at Gen 9 end: "Unresolved and consequential"; named "the first mathematical prerequisite" for definition construction. The `Register` chapter's `Absent`/`HasBearer` slots (B-22) are the nearest existing machinery but concern bearers, not conditions.
- importance: high

### B-32. Jointly borne conditions (proposed row B1-R37) and graded responsibility
- kind: open-question
- origin: reviewer (M3) / Steward, 2026-11-19; earlier limits from 1March01, 1March04, 1March06 evaluations
- sources: `checkpoint/CP-B1-03_candidate.md:66,144`; `work/1March01/STEWARD_ACCOUNT.md:96,122`; `work/1March04/deliverables/BOOK_I_HANDOFF.md:54-57`; `work/1March06/E1_APPLICATIONS.md:16`
- books: I (→ quantities)
- statement: `JointPossibility.subjects : Occ → Set Cand` and `JointAttributedOn` exist, but `EachWitness`, `CommonWitness`, `answer`, `Readings` are not stated over them; one condition jointly borne by several constituents has no witness/distinction/record interface. Distinct from *apportioned degree* (graded/shared responsibility: subjects are an unweighted set) and from overdetermination (two sufficient causes).
- evidence/status at Gen 9 end: "Deferred with trigger"; graded responsibility "outside declared scope" throughout.
- importance: medium

### B-33. Extensions that Book I declared outside scope, with first failing clause (later-book needs)
- kind: later-book-intention / dependency-unestablished
- origin: Steward handoffs (1March04–06), confirmed by evaluations and cross-book map; 2026-11-18/19
- sources: `work/1March04/deliverables/BOOK_I_HANDOFF.md:35-58`; `work/1March06/STEWARD_ACCOUNT.md:119-128`; `work/1March09/placement/staged/CROSS_BOOK_MAP.md:64-94`; `work/1March04/review/REVIEW_STAGE2.md:44`
- books: III, IV, VI and unnamed quantity layer
- statement: Needed by cases, not representable in Book I: (1) time-integrated quantities/accumulation (volume = rate × time, dose) — "A later book needs a quantity and law layer"; (2) aggregates, averages, flow magnitudes ("`StepAccount` has no magnitudes; numeric laws enter only as an opaque monotone `g`"); (3) interventions on bearer *features* and operating conditions — the counterfactual reading of a contrast ("had E1 been sealed …"); `contrast_substitute` is non-interventional; (4) position and geometry; (5) temporal or installation order between bearers; "no order of records is represented"; (6) toleranced likeness (`Contrast.Alike` uses exact equality); (7) deontic/responsibility questions and queries with no stated threshold; (8) provenance tags on qualifications; (9) reverse routes under a changed physical state; (10) account-dependent law domain (residual R1). Cross-book map: state-dependent questions → "Reopen when Book III opens"; law warrants — e.g. current conservation is "a Book VI warrant", `LawA` "a later-book law slot"; "Readout versus conserving junction (Book IV)" kept as a challenge for when physical interaction is reached; magnitudes reopen "through X-05 or Books III and IV".
- evidence/status at Gen 9 end: all deferred; the trigger for magnitudes "fired" at CP03.
- importance: medium

### B-34. Paired contrast under homogeneity, and its circularity limit
- kind: lean-result + limitation
- origin: Steward repair (case finding F2); limit by reviewer (F05); 2026-11-18
- sources: `work/1March04/deliverables/BOOK_I_CANDIDATE.md:119-124`; `work/1March04/review/REVIEW_STAGE2.md:29,129-144`
- books: I (→ causal/intervention layer)
- statement: Within one account, bearer-indexed features and outcomes; `Homogeneous`: the outcome is a function of the full feature pair. A paired contrast with alike-ness on the other features locates the difference in the tested feature (`contrast_locates_difference*`); dropping homogeneity or alike-ness admits countermodels; alike-ness known only via a visibility-limited negative gives Mixed; comparative proxies order a property only under a monotone law. Limit: if the tested feature *is* the outcome, homogeneity holds for every outcome map (`homogeneous_trivial_when_feature_is_outcome`), so the result has content only via an independent warrant that the feature split exhausts outcome-relevant differences.
- evidence/status at Gen 9 end: Lean; conditional.
- importance: low

### B-35. Descent between grains = determination; part-to-whole needs an arrangement premise
- kind: lean-result + counterexamples
- origin: Steward; F19 countermodel requested by reviewer; 2026-11-18
- sources: `work/1March04/deliverables/BOOK_I_CANDIDATE.md:147-162`; `COMPOSITION_RESULTS.md:36-38`
- books: I, II
- statement: A qualification descends along `π` exactly when it is constant on realized fibers, equivalently pinned `Determines` (`descends_iff_determines`); statuses then transfer (`status_of_descends` via pinned `status_of_represented`); image membership only records some witness. `π '' (F ∩ G) ⊆ π '' F ∩ π '' G`, strict when two components map to one roof. Law across an edge needs edge and antecedent in **one** account (`across_separate_not_joint`); backward use needs the edge Entailed. A whole-level arrangement property can fail while every constituent passes (`whole_fails_constituents_pass`).
- evidence/status at Gen 9 end: Lean.
- importance: medium

### B-36. Regression finding on earlier MathTest inferences (undirected-pipe modelling)
- kind: limitation / counterexample
- origin: Steward + regression reviewer, 2026-11-18
- sources: `work/1March03/STEWARD_ACCOUNT.md:19-28`
- books: I/II (historical MathTest06–07)
- statement: Two earlier inferences ("a persisting crossfeed defeats the stage-split rival"; reliability of a close-valve test) "depend on reverse steps that the record does not supply" — they inherit an undirected-pipe model. The Lean case reproduces the earlier rival exactly (`mt06_rival_pair`). The Steward's own first application had three defects (self-stop needing P3E, omitted remote loss, one-way pipes).
- evidence/status at Gen 9 end: case module r4, exposed regression only.
- importance: low

### B-37. Comparisons with outside theory: what was and was not taken
- kind: generalization-lead
- origin: Owner directive (comparisons requested); Steward dispositions; 2026-11-18
- sources: `work/1March04/STEWARD_ACCOUNT.md:58-63`; `work/1March06/deliverables/BOOK_I_1March06_CANDIDATE.md:51-55,97-105,134-137` (file-relative); `commissions/1March04/BOOK_I_INVENTORY.md:25-30`
- books: I
- statement: (i) Incomplete-information databases: `Entailed` = certain answer over the family; lost joint possibilities = projection/join phenomena; dependencies (MVD/FD) = the premises preventing invented combinations (taken, B-21). (ii) Scott information systems: token inclusion ↔ consistent sets; observable "φ entailed" is not Scott-open in general; only the query-relative finite-rival analogue proved (B-20). (iii) Four-valued evidence logics: compared, not adopted (B-15). (iv) Harel higraphs: only reflected in projected-join/descent failures. Unused inherited material named in the inventory: pinned `KeyLevels`, `BoundedFamily`, `ChangePreservation`, `SignConvention` equal-readout lemmas, `Confinement` invariant criterion, MathTest04 diagonal criterion.
- evidence/status at Gen 9 end: as stated; no external literature search was made at CP03.
- importance: low

---

## Lean artifacts worth refactoring

All are unseated candidates; all grepped files are sorry-free; clean pinned builds are reported in the accounts (not re-run by me). They import the inherited `Cascade.lean` (not in my portion).

| Path (relative to `/home/claude/gen9`) | Content |
|---|---|
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Records.lean` | qualification, five inquiry states, non-compositional labels, condition indexing, persistence/onset, ranges (r5b; latest loose copy) |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Reference.lean` | name resolution, silent substitution, transport by correspondence |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Admission.lean` | admission chain, parthood kept separate |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Attribution.lean` | `attributedOn_iff`, scoped transfer, candidate/joint sets, sameness, joint attribution through laws (r5b; r6 additions §11–§12 are **not** loose in the folder) |
| `work/1March01/lean_proposed/common/CascadeGen9/Books/I/Attribution.lean` | 1March01 r2: `attributedOn_of_world_record`, `restrict_to_attribution`, totality controls, `transfer_without_attribution` — not carried forward |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Determination.lean` | `indicator_coarsest`, `commute_iff_determines`, pair-determines, answer keys |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Contrast.lean` | homogeneity/contrast and its triviality limit |
| `work/1March03/lean_proposed/CascadeGen9/Books/I/OneStep.lean` | `RouteVia`, robustness, P1/P2/P3/P3s/P3E, `Proj`/`LiftLaw`/`ProjAll`, direction controls (r2; byte-identical copy in 1March04) |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Steps.lean` | route survival/blocking, independent routes, permitted vs realised, condition-indexed permission |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Grain.lean` | descent ⇔ determination, across-edge, projected join refuting pinned `RoutesLift`, part-to-whole |
| `work/1March04/lean_candidate/CascadeGen9/Books/I/Summaries.lean` | `Adequate`, pooled/common, `particularRoute_iff_common_path` (r6 `adequate_iff_factors` not loose) |
| `work/1March06/lean_candidate/Revision.lean` | presentations, four revision operations, finite support |
| `work/1March06/lean_candidate/Evidence.lean` | admissible readouts, `settles_iff_separates`, minimal options, obstruction, performability |
| `work/1March06/lean_candidate/Register.lean` | listed/unlisted/absent, `ExtCands`, `RegisterExhaustive`, growth |
| `work/1March06/lean_candidate/Coarse.lean` | `coarsen`, `coarse_attributedOn_iff`, `two_stage_iff`, `WithinOn`, `join_of_witness` |
| `work/1March06/lean_candidate/Joins.lean` | `ReachSummary`, `Rectangular`, `natJoin_eq_iff_mvd` |
| `work/1March06/lean_candidate/Population.lean` | the eight-account populated control and chain (final, post stage-4) |
| `work/1March06/review/stage4/scratch/Stage4Copy.lean` | reviewer scratch incl. `rf_concl_not_implies_law` (not candidate content) |
| `work/1March09/lean_candidate_changed/CascadeGen9/Books/I/Readings.lean` | marginal vs joint readings, rectangular coherence, extended-account equivalence |
| `work/1March09/lean_candidate_changed/CascadeGen9/Books/II/ReadLinks.lean` | Book II consumer: route entailed from jointly read link records |
| `work/1March10/lean/Distinctions_r1.lean` | distinction forms, introduction along a projection, no-information law, witnesses (r1; the returned r1a is not on disk; r0 kept beside it) |
| `work/BookI_Full_Checkpoint03/supplement_EC/CP03EC_Bridge.lean`, `inspection/CP03Rival.lean` | audit lemmas: `Extends`/`CoversOld` ↔ relational image; witness forms ↔ attribution/coverage (examples, unnamed) |
| `work/1March04/review/scratch/S1…S5*.lean`, `work/1March03/review/probes/*.lean` | reviewer adversarial probes (sources of several adopted theorems) |

Not present in my portion: r6 `Agreement.lean`; 1March08 `Orders.lean`/`OrderUse.lean`; `Laws`/`Patterns`, `Reach`, `Correspondence`, `Lifting`, `Layers` (2March line).
