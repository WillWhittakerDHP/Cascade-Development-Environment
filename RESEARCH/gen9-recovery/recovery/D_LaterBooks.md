# D — Later books (Book III onward) and how Books I/II were conceived relative to them

Recovery from the historical Cascade Gen9 folder only (`/home/claude/gen9`, read-only). All paths are relative to
that folder. No evaluation against the later "Version N" foundation is attempted here.

## Coverage note

**Path abbreviations used below.**

| Abbrev. | Path |
|---|---|
| STRAT | `governing/CASCADE_NEXT_GENERATION_STRATEGY.md` (internal v10, 2026-11-19; v8 science) |
| V4 | `evidence/preparation/future_update/CASCADE_NEXT_GENERATION_STRATEGY_v4.md` |
| V6 | `commissions/MathTest04/basis/proposed_scientific_strategy_v6.md` |
| V8P | `series/MathTest/MathTest08/governance/proposed/strategy_v8_proposed.md` (+ `../STRATEGY_INSERTION.md`, `../strategy_v7_to_v8.diff`) |
| MERGED | `commissions/ForwardStrategyAlignment/amendment/MERGED.diff` (v7 → adopted v8) |
| FSA-OD | `commissions/ForwardStrategyAlignment/authority/OWNER_DIRECTION.md` |
| CUR | `CURRENT.md` |
| INT | `commissions/Repeal_Checkpoints_Definitions01/basis/Gen9_Hypothesis_Intake.md` (revision 15) |
| INT0 | `commissions/HypothesisIntakeSetup/evidence/Gen9_Hypothesis_Intake_revision_0.md` |
| FP | `FUTURE_PLANNING.md` (Gen9 v1, amended 2026-11-18) |
| FP8 | `sources/planning/FUTURE_PLANNING.md` (Gen8 plan, provider r12) |
| PASI | `sources/planning/Post_ASI_Pre_Gen9_Plan.md` |
| B4O / B4F / B4M | `sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md` / `FIRST_INVESTIGATIONS.md` / `SOURCE_AND_REUSE_MAP.md` |
| XMAP | `coverage/CROSS_BOOK_MAP.md` (historical, repealed as governance; kept as record) |

**Read in full:** STRAT; V4 (§1, §7, Notes B–F in full, remainder by diff); V6 (by full diff against V4); V8P (by full
diff against v7) and `STRATEGY_INSERTION.md`; MERGED (strategy hunks in full); FSA-OD; the two strategy copies under
`commissions/*/basis/governing/` (headers only: they are v8 and v9, identical science to STRAT); CUR lines 112–334
(source map, queued work, the whole Common research queue, Cascade 4.0.0, consolidation record); INT entries P–S and
the header (entries D–O read through their verbatim placements in CUR items 30–42); INT0; FP; FP8; PASI lines 1–163,
598–923 (including the complete "Cascade 3.0.0 follow-on mathematics" handoff and the ASI Steward feedback note);
B4O, B4F; B4M §§2–4 and START_HERE (the long §1 tables were read truncated at ~900–1500 characters per row); XMAP;
`lean/CascadeGen9/Books/I–VI.lean`; all `commissions/*/authority/*.md` and `authority/*.md` (the 204-line
InferenceCoverageSystem01 directive was only grepped: it contains no later-book statement).

**Sampled:** PASI lines 163–598 (material Will "brought in": headings and bold theses only);
`sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md` (§9, §11 D–G only);
`sources/planning/GEN8_GOVERNANCE_DOCKET.md` (headings only — consumer/governance, no book mathematics);
`sources/shared/GENERALIZATION_CASES_AND_FINDINGS.md` (intro, closeout rule, heading list of G06–G60; it never names
a book, so it is treated as inherited evidence, not as a later-book statement);
`sources/migration/CURRENT_V3Migration.md` (final disposition and outstanding work) and
`ASI_Sourcebook_V3Migration.md` (baseline B1–B5 and the R08 constructed-participation note); the draft books at
`commissions/MathTest05/reissue/basis/books/` (heads, outline, II.10 "Boundaries", forward references only);
`decisions/LAUNCH_ADAPTATION.md`, root `COMMISSION.md`, `GOVERNOR_ACCOUNT.md` (book mentions only); tree-wide grep for
"Book III…VII", "later book", "progression of the books" with follow-up reads in `work/2March08`, `work/2March09`,
`commissions/1March03/placement`, `commissions/1March06/basis`, `series/MathTest/MathTest08`.

**Skipped:** case-bank narratives, draw ledgers, hashes/placement mechanics; the Books I–II mathematics itself
(other investigators); the body of the G06–G60 findings and of the migration sourcebook.

**Attribution caveats that apply throughout.**
- The strategy document (all versions) is Governor-drafted prose "incorporating Will's directions"; v8 is "adopted by
  Will". Its wording is therefore *Owner-adopted Governor text*, not Will's own words, unless a quotation is shown.
- FSA-OD is filed as the Owner direction but is written about Will in the third person ("Will's direction of
  November 17…"); treat its sentences as Owner-issued, wording probably prepared for him.
- The Common research queue items 1–26 entered CUR from a Governor-held note
  (`Gen9_Research_and_Governance_Notes.md` v2, CUR:332). No Owner quotation for them is in the folder. Their origin
  is recorded as **unclear (Governor-maintained queue, Owner-approved as research leads)** unless a later Owner
  intake entry amended them.
- Intake entries D–S (CUR items 30–44) carry verbatim Owner quotations *and* clearly labelled "Advisor" material.
  Only the quoted sentences are Will's.
- The Book IV outline and the Books I–III drafts are "Fable" experiments: Claude-authored returns made before Gen9
  launch. Origin **Steward (pre-Gen9 book experiment)**; no Lean was built for the Book IV return.

---

# Part 1 — Chronological account of the proposed book architecture

## 1.1 Table of versions

| # | Date | Source (path:lines) | Architecture stated | Stated reason for the sequence | Who is speaking |
|---|---|---|---|---|---|
| 0a | before 2026-11-12 (Gen8/ASI) | PASI:70–72 | No books yet. After "state and time and composition" (ASI), the question is the next "contentful step toward accounting for a house". | Physical meaning has to be added to the state/time mathematics. | **Will** (verbatim) |
| 0b | same | PASI:598–632 | Three candidate "scientific ideas": driving differences and resistance; transfer, storage and balance; material behaviour and transitions. Will's emphasis: "pressure and elevation, passage conditions, resistance, and possible accumulation"; relations like "above, upstream, or supported by". | "When we have state and time we need to start connecting them to more raw physical principles and real-world conditions". | Table is assistant text Will endorsed ("the most important next candidates"); the emphasis paragraph is **Will** |
| 0c | 2026-10-27 … 11-13 | FP8:19–21, 42–48, 72–78 | Gen8 order: requirements audit → **Abstract Interaction Analysis** → **Domain Analysis** (toolkits across thirteen home domains) → consumers. | Interaction mathematics before domain physics; audit of what earlier results consume first. | Governor plan recording Owner directions of Oct 27 and Nov 13 |
| 0d | before 2026-11-15 | drafts at `commissions/MathTest05/reissue/basis/books/` (BOOK_I_Records.md:1, BOOK_II_Organization.md:1–7, 488–503); B4O:1–3 | Fable drafts: **Book I — Records**; **Book II — Organization** (fixed organization only); a Book III first draft (state/time/histories; not in folder); **Book IV — Abstract Interaction Analysis** (outline only). "later book on dynamics", "later book on interaction", and a "language" destination are named as boundaries. | II.10: availability becomes passage only with five further premises; (i)–(iii) is "interaction", (v) is "dynamics". | Steward (book experiments) |
| 0e | before 2026-11-15 | B4O:61–99; STRAT:315 | Two "parent shapes" tested by the Book IV outline: *connection → stress → release*; and *participants and interfaces → present and time → assemblies → combined behaviour → records*. An earlier Book IV title **"Interfaces, Stress, and Release"**. | — | Parent shapes: unclear (the "parent discussion", Owner/Governor); test: Steward |
| 1 | 2026-11-15 | V4:123–161, 288–296 (strategy v1–v4; v5 adds only a planning row) | Six books: **I Bearers, Distinctions, and Records; II Organization, Connections, and Routes; III Time, States, and Histories; IV Interfaces and interaction, including passage, loading, storage, stress, and release; V Materials, Laws, and Deterioration; VI Performance, Norms, and Failure.** One Lean entry file per book; A/B pattern (develop a subject, then apply earlier books to it). | "Stabilize foundations in dependency order while continuing complete physical cases through later, provisional books… Waiting for Book I to be declared finished before examining later subjects would hide some of its strongest tests." (V4:151) | Governor draft, accepted by Will as launch strategy |
| 2 | 2026-11-15 | V6:73, 104–106 (proposed v6, MathTest04 trial; never the controlling text) | Same six titles. New paragraph: "Advance through the books by dependencies revealed in the work." Early inquiries ask what bearers, distinctions and records must support; later cases press that account "while asking about membership, connections and routes"; "Histories begin with an identified organization and sufficient formation conditions for the claim"; interaction "becomes the question when a history or a conclusion needs the behavior of connected participants, for example balance, loading, storage or discharge." | Dependency revealed by a question, not a fixed ladder. | Governor proposal |
| 3 | 2026-11-16 | `commissions/MathTest05/reissue/authority/Gen9_Governor_Relay_Bearers_and_Organization.md`:13–29; `…/OWNER_DIRECTION.md`:7 | "MathTest and the later books": Book I §1.1 defers persistence; Book II can ask which memberships, adjacencies, connections, roles are preserved; Book III "what belongs in each history across an edit"; Book IV "which connected bearers participate in the physical interaction". | "Let the later question expose the exact premise or distinction the earlier account needs." | Governor relay of Owner direction; Will's own added sentence at OWNER_DIRECTION.md:7 |
| 4 | 2026-11-16 | V8P:155, 367–405 (proposed "v8" from MathTest08; **not** the v8 that was adopted) | Six titles unchanged. Adds Note L "Foundational comparisons", whose step 5 requires proving "at least one later-book result on each side" and step 10 "Reopening" when "a later book exposes a missing distinction or premise". | A foundation is judged by what later books can use under weaker premises. | Steward proposal answering Will's MathTest08 direction (`commissions/MathTest08/authority/OWNER_DIRECTION.md`:31–35) |
| 5 | 2026-11-17 (placed 11-18) | MERGED:293–310; STRAT:143–185; FSA-OD:5 | Six titles unchanged, but the progression is rewritten as **forward construction**: Book I = observation, attributable content, candidate bearers, restriction, existence, disagreement; Book II = organization applied to organized candidates (membership → immediate co-membership → adjacency → location "suggest questions in order"); Book III "adds state, time and histories to the structure reached in I and II"; Book IV "investigates physical interaction on that basis, including how air, heat and water can participate in a system without requiring each participant to be a bearer". | "Advance into the next subject from the mathematics established in the preceding work." (STRAT:175). Deleted: the v4 sentence about running cases through later provisional books. | Owner-adopted Governor text |
| 6 | 2026-11-18 | `commissions/1March03/placement/QUEUE_ENTRY.md`:5–13; CUR:150–283 | Research queue grouped by book: Book I (candidates, evidence, warranted relations); **Book II — membership, organization, and orientation**; **"Book III and later — participants, histories, and evidence of role"**; **Book IV — physical interaction**; **"Book VI — laws and confinement"**; **"Book placement open — visibility, legibility, and knowledge of condition"**. Endpoint: **Cascade 4.0.0** after "the full March series across all its books". | CUR:152 "The subjects and prerequisite order below organize the leads." The original seven items form a ladder: attribution → one-step participation → whole-level inference → membership → connection → membership + history → location → membership + stress → evidence of role. | Governor-maintained queue (origin unclear); Cascade 4.0.0 is "Owner direction" (CUR:287) |
| 7 | 2026-11-18 | INT0:24–46; CUR:220–228, 266 | Owner renames "location relative to the assembly" to **orientation** (Book II) and reserves **location** for actual-house claims with book placement open. Book II boundary: bearer-level relations first; incidence/interfaces deferred until a query distinguishes arrangements. | Location "triggers the test; it does not decide the answer" (CUR:222). | Owner proposals A–C; boundary note is a Governor ruling on Owner direction |
| 8 | 2026-11-19 | CUR:239–245; INT:157–175; `commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md`:5; `commissions/2March08/authority/OWNER_DIRECTION.md`:1, 73 | Book III opening explored by Will in a run of hypotheses (intake D, E, L, M, N, O, P, Q): a whole's extra degree of freedom; candidate states; states as organization at different times; members / entry conditions / order; ordered observations; a non-circular start. **Presence** "may be a book four or five concept". | State variables are "a new variable fact, which is not dependent on anything in book one or book two" (CUR:243), so they belong in Book III and must not back-define Book I. | **Will** (quoted); Advisor material labelled |
| 9 | 2026-11-18/19 | STRAT:400–401 | v9 (coverage pointers) and v10 (their repeal). "every v8 scientific decision [is] unchanged". | — | Owner directives; no architectural change |

## 1.2 Prose account

**Before Gen9.** The later-book subjects predate the word "book". Will's opening question in the Post-ASI discussion
is the root of what became Books IV–VI:

> "We'll know all about state and time and composition and stuff. What would be the next contentful step toward
> accounting for a house?" — PASI:72 (Will)

and his own steer on content:

> "especially especially things in the vein of 'pressure and elevation, passage conditions, resistance, and possible
> accumulation' and other near-physics understandings. When we have state and time we need to start connecting them
> to more raw physical principles and real-world conditions like 'this one thing is above, upstream, or supported by
> that'" — PASI:632 (Will)

The assistant's elaboration (PASI:642–698) proposed three strands "allowing their dependencies to determine the
order": (1) position, contact, passage, exposure; (2) driving conditions and response; (3) storage, balance, changes
of regime; with a water cluster (basin, supply, outlet) as first investigation, giving the chain
"organization → interaction → accumulation → changed conditions → further interaction". This is assistant text, not
Will's, but it is the clearest pre-Gen9 statement of what the interaction/material books were expected to contain.
In parallel Will asked that a list of Cascade 3.0.0 follow-on theorems be kept "for planning" (PASI:708–716); that
list is the origin of the FUTURE_PLANNING §2 leads (Part 3, group F).

**The Fable book experiments** produced the first actual "books": Book I *Records* and Book II *Organization*
(second drafts, source-bound to Cascade 3.0.0), a Book III first draft (not in the folder; known through STRAT Note F
and B4O), and a Book IV *outline*. Three findings from them shaped every later version (STRAT:181, 327–339): static
assembly does not supply a lawful present or history without added premises; the "connection → stress → release"
ladder fails; and the worked thermal connector is a readout, not a conserving junction.

**Strategy v1–v4 (Nov 15)** fixed the six provisional titles. Note E (V4:288–296, unchanged in STRAT:313–321) is the
key qualification on the later books: the Book IV wording "deliberately leaves the earlier 'Interfaces, Stress, and
Release' sequence open"; "General mathematics about laws may be needed in Books III or IV even if particular material
laws, their applicability, and deterioration belong in Book V. The Books V–VI boundary also remains a subject of
testing." In v4 the books were to be developed *concurrently*: complete physical cases would run through later
provisional books while Books I–II stabilised.

**v6 (proposed, Nov 15)** kept the titles but replaced the fixed movement with "advance through the books by
dependencies revealed in the work" and gave the first explicit statement of what makes Book III and Book IV start.

**v8 (adopted Nov 17)** is the decisive change of sequence logic. The concurrent-cases sentence was deleted
(MERGED:293) and replaced by strictly forward construction from "observations whose content can be attributed to
candidate bearers" (STRAT:9). The direction filed as Will's reads: "Each later subject builds on the actual earlier
mathematics. A reached obstruction can send the work back to the first missing distinction." (FSA-OD:5). The
readout-versus-conserving-junction investigation moved from "an early focused investigation" (V4:159) to "a
challenge for the point at which physical interaction is reached" (STRAT:183). Two later-book possibilities are named
as *not yet earned*: "Identity by role or location and inference about an unobserved condition are later
possibilities to be earned" (STRAT:173).

**The research queue (Nov 18–19)** is where the later-book architecture is most concrete, and where it *diverges from
the strategy table*. The queue has a "Book VI — laws and confinement" group (CUR:251–254) holding "Laws qualify
histories" and "Confinement in time, space and direction", whereas the strategy table puts *Laws* in Book V and gives
Book VI to *Performance, Norms, and Failure*. Steward work in the 2March series follows the queue's usage
("`ClosureLaw`: current conservation (a physical warrant, Book VI)", XMAP:83–90). No document reconciles the two;
Note E's "V–VI boundary remains a subject of testing" is the only cover. Book V has **no** queue item at all. The
queue also introduces a seventh, unplaced subject — visibility, legibility and deterioration of knowledge — which
"may fit together in one existing book, warrant a later book beyond the current candidates, or begin with a small
result near lifting and mature across several books" (CUR:264).

**Will's Book III thinking (Nov 19)** evolved within a single day, and the order matters:
1. (E) "each whole has a degree of freedom more than routes and organization" (CUR:239).
2. (L) state by analogy with route: "an account is effectively a high graph of records and distinctions (as set and
   edge analogs) then, in the same way that we get routes from the interaction between sets and edges, we may also
   get states as the higraphic interaction between records and distinctions" (CUR:241); then "We would have candidate
   bearers and candidate states."
3. 1March09 obstructed the specific derivation (equal marginals, different joint coherence). Will accepted the
   rejection: "I accept. the rejection of the idea and the reaffirmation of accounts records and distinctions… that
   shift means that we will be introducing some new definitions in book three in order to try this high graph out"
   (`commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md`:5).
4. (M) "the question about state is a question about the organization at different times" (CUR:242); organization is
   elaborate and direction-neutral, time is linear; is A→B→A cyclicity significant?
5. (N) members / entry conditions / order — "That's closer but still wrong" — and the placement refinement that
   state degrees of freedom are new Book III primitives (CUR:243).
6. (O) "re-description is is an ordering of observations that can allow different distinctions to appear" (CUR:244).
7. (P) "future physical response cannot be the entry point into state because response is a kind of state, so we
   would have a circular definition… We are still dealing with sets of candidate bearers and some other new set that
   will become something like state" (CUR:245).
8. (Q) Harel statecharts as prior art once the candidate layer is independently earned (INT:167–175).
The last Owner instruction on sequence is: "Do not begin Book III state construction as a substitute for answering
this Book II question" (adjacency and connection) — `commissions/2March08/authority/OWNER_DIRECTION.md`:73.

**State at the end of Gen9.** `lean/CascadeGen9/Books/III.lean`–`VI.lean` are five-line doc-comment stubs
("Destination only: no established Gen9 content is claimed in this entry yet"); the stub titles are "Time, States, and
Histories", "Interfaces and Interaction", "Materials, Laws, and Deterioration", "Performance, Norms, and Failure".
No Book III–VI mathematics was constructed in Gen9. Everything below is intention, lead, paper sketch or inherited
anchor.

---

# Part 2 — Per intended book: subjects and questions

## Book I (as conceived relative to later books)
- Supplies **premise slots, not physical laws**: homogeneity, persistence, blocking, scoped laws, traversal,
  modularity, correspondence; "A later book consuming them must warrant each premise in its own subject matter"
  (`commissions/1March06/basis/BOOK_I_HANDOFF_r6.md`:6). Steward text.
- Will's requirement that Book I results be shown usable downstream: "A proof about an arbitrary family of accounts
  is the first half of the work. The second half is showing what a later book can actually infer from the populated
  higraphs." (`commissions/1March06/authority/OWNER_DIRECTION.md`:5).
- Explicit hand-forward: "Carry the hypothesis that attributable content ultimately concerns state or history to
  Book III" (CUR:169, item 12).
- Things Book I says it does **not** have and a later book must supply
  (`BOOK_I_HANDOFF_r6.md`:38–60): time-integrated quantities; interventions on bearer features; position and
  geometry; magnitudes/aggregates; temporal or installation order; graded responsibility; toleranced likeness.
- Persistence deferral (Fable draft, BOOK_I_Records.md:64): with a carrier X_t per stage, "sameness of a bearer at two
  stages is extra structure, a correspondence between X_t and X_t′, and whether it is a function, a partial function
  or a relation is a law of the history."
- Candidate to *move into* Book I from the interaction material: `Cascade.ValueInUse` (B4O:431–435).

## Book II (as conceived relative to later books)
- Fixed organization only; availability, never passage (BOOK_II_Organization.md:7, 488–503).
- Bearer-level membership and account-indexed relations first; interface incidence deferred until a query needs it;
  location/relative position triggers an adequacy test (CUR:220–222; XMAP:34–75).
- Items that hand forward: orientation and history (items 20, 5); organizational versus exercised role (item 21);
  state-dependent questions "outside the Book II scope… Reopen when Book III opens" (XMAP:80–81).

## Book III — Time, States, and Histories ("participants, histories, and evidence of role")
Sources: STRAT:150, 173; CUR:235–245; INT:157–175; STRAT:331–339; B4O:36.
1. Candidate participants whose identification depends on a relation, passage, state or interval (item 15).
2. A candidate-**state** layer beside candidate bearers; whether bearer–state candidates are independent sets or a
   joint relation (items 38, 39, 42).
3. A whole's additional degree of freedom beyond routes and organization (item 36).
4. State as "organization at different times"; linear time versus direction-neutral organization; recurrence
   A→B→A, A→B→C→A (item 39).
5. Members / entry conditions / order for state candidacy; whether four-valued inference survives (item 40).
6. Ordered observations and redescription; adjacent-at-t₀ versus connected-at-t₁ (item 41).
7. Non-circular starting point: no definition of state by future response (item 42).
8. Growth: does state/time/history cause exponential growth in propositions or histories; which correlations must a
   query-relative summary retain (item 37).
9. Harel statecharts as prior art, after the layer is earned (INT Q).
10. Membership + stress → evidence of role; steady load without change (item 6).
11. Inherited: lawful present and lawful history need formation and gluing premises beyond static assembly; the
    "middle known only by a key" comparison shared by four constructions; history's own event list versus a
    separately produced record (STRAT:331–339).
12. Persistence of bearers across replacement (Fable Book I deferral; MathTest06 "A Book III correspondence for
    bodies across replacement", `series/MathTest/MathTest06/CASE_EVIDENCE.md`:244).
13. Time-indexed presence; a state/opening index on link records (2March09 findings).
14. General mathematics about laws "may be needed in Books III or IV" (STRAT:317).

## Book IV — Interfaces and interaction (passage, loading, storage, stress, release)
Sources: STRAT:152, 173, 183, 315, 334–337; CUR:247–249; B4O; B4F; PASI:598–698; BOOK_II_Organization.md:488–503.
1. How air, heat and water participate "without requiring each participant to be a bearer".
2. Readout coupling versus conserving junction (item 26).
3. Compatibility, balance and response at a junction; closure as a supplied premise.
4. Port relations with dual hold/slip sections; passage, driving difference, transfer, sustained load as four
   separate predicates.
5. Operating points: existence, uniqueness, bounds; junction line versus port-relation line.
6. Assemblies and what survives hiding an interior; indeterminate assemblies.
7. Families over settings/branches/sources; non-monotone "release".
8. Interaction along a history: derived connector, storage bridge, relaxation, stability.
9. Transitions: what a release needs beyond incompatibility.
10. Records of interaction (preserves / loses / introduces).
11. Direction: from the connection, the operating conditions, or both (item 7 later-books lead, CUR:175).
12. Will's physical agenda: pressure and elevation, passage conditions, resistance, accumulation; "above",
    "upstream", "supported by".
13. Presence, possibly (Will: "a book four or five concept").

## Book V — Materials, Laws, and Deterioration
Sources: STRAT:153, 317; B4O:310, 338, 350; PASI:608–622. **No queue item.** Intended content is only indicated:
1. Particular material laws, their applicability, deterioration (STRAT:317).
2. The three "hard divisions" from the Book IV outline, each naming equipment Book IV cannot supply: stiffness or
   leakage laws to split load between two blockers; a content law (level × area) and column inertia for storage;
   failure thresholds, deterioration of a capacity, adequacy criteria.
3. "Material behavior and transitions" (deformation, yielding, condensation, freezing): PASI:612.
4. Presence, possibly (see Book IV item 13).

## Book VI — "Performance, Norms, and Failure" (strategy) / "laws and confinement" (queue)
Sources: STRAT:154, 110; CUR:251–254; XMAP:83–90; PASI:137.
1. Laws qualify histories of candidate participation (item 22).
2. Confinement in time, space and direction (item 23).
3. Warrants for law premises carried by earlier books (`LawA`, `ClosureLaw`, `HostLaw`, `ReadingLaw`).
4. Performance against a named function or requirement; "Failure" with named subject, function, criterion, scope
   (STRAT:106, 110); component unavailable while the assembly still serves, or intact assembly missing a requirement
   (STRAT:299).

## Placement open / possible further book
1. Visibility and legibility, starting at lifting (item 24); actual location.
2. Deterioration in knowledge of condition; Shannon entropy (item 25).

## Endpoint
Cascade 4.0.0: reinterpret or rewrite pinned Cascade 3.0.0 after all books, with a running correspondence
(CUR:311–315; FP:59–63).

---

# Part 3 — Records

## Group A — Architecture and sequence

### D-01. The six-book provisional architecture
- kind: later-book-intention
- origin: Governor draft, accepted by Will as launch strategy 2026-11-15; retained through Owner-adopted v8 (2026-11-17)
- sources: V4:123–134; STRAT:143–169; `lean/CascadeGen9/Books/III.lean`–`VI.lean`
- books: I–VI
- statement: Provisional order I Bearers, Distinctions, and Records; II Organization, Connections, and Routes;
  III Time, States, and Histories; IV Interfaces and interaction (passage, loading, storage, stress, release);
  V Materials, Laws, and Deterioration; VI Performance, Norms, and Failure. One Lean entry file per book; later books
  import only the earlier mathematics they use; imports acyclic; each reusable result has one primary home "at the
  earliest point where its actual required structure is available"; conceptual, proof and import dependencies kept
  distinguishable; "A/B pattern" = develop a subject, then explicitly apply earlier books to it.
- evidence/status at Gen 9 end: Books III–VI are empty stubs. Titles explicitly provisional ("Books are destinations
  for mathematics, not a fixed ontology", STRAT:313).
- why it may matter: the only complete title list; the placement rule ("earliest book whose assumptions support
  it") is the operative criterion for relocating any recovered result.
- importance: high

### D-02. Change of sequence logic: concurrent cases (v4) → dependency-revealed (v6) → forward construction (v8)
- kind: later-book-intention
- origin: v4 Governor/accepted; v6 Governor proposal; v8 Owner-adopted 2026-11-17
- sources: V4:151; V6:73; MERGED:293–298; STRAT:171–175; FSA-OD:5
- books: all
- statement: v4: stabilise Books I–II in dependency order *while* running complete physical cases through later
  provisional books, because waiting "would hide some of [Book I's] strongest tests". v6: advance by dependencies
  revealed; "Histories begin with an identified organization and sufficient formation conditions for the claim";
  interaction begins "when a history or a conclusion needs the behavior of connected participants". v8: begin at
  observations with attributable content and candidate bearers; each next subject starts "from the mathematics
  established in the preceding work"; a reached obstruction may backfill an earlier book; a downstream use "cannot
  choose the target, supply a premise or require that a successful construction exist" (STRAT:19).
- evidence/status: v8 controlling at Gen9 end. The v4 rationale (later books are the strongest tests of earlier
  ones) was dropped from the text but never refuted; Will's MathTest08/09 directions still ask for later-book
  consequences as the test of a foundation (`commissions/MathTest08/authority/OWNER_DIRECTION.md`:25–29;
  `commissions/MathTest09/authority/OWNER_DIRECTION.md`:7).
- why it may matter: two different justifications for the order exist; a successor programme must choose whether
  later-book pressure is admitted before earlier books are stable.
- importance: high

### D-03. v8 forward statements about Books III and IV; two "later possibilities to be earned"
- kind: later-book-intention
- origin: Owner-adopted Governor text, 2026-11-17
- sources: STRAT:173; MERGED:296
- books: III, IV
- statement: (a) Book III adds state, time and histories to the structure reached in I and II. (b) Book IV
  investigates physical interaction on that basis, "including how air, heat and water can participate in a system
  without requiring each participant to be a bearer". (c) "Identity by role or location and inference about an
  unobserved condition are later possibilities to be earned."
- evidence/status: intention only. (b) is the adopted form of item 15 (D-10) and of the Owner's later
  "candidate participants" generalisation (INT:179).
- why it may matter: (b) and (c) are explicit capability targets: a participant that is not a bearer; identity
  licensed by role or location; inference to an unobserved condition.
- importance: high

### D-04. Book IV title and ladder left open; "release" is four objects
- kind: failed-formulation
- origin: ladder: unclear (parent discussion); refutation: Steward (Book IV outline); adopted qualification: Governor/Owner (Note E)
- sources: B4O:61–91; B4M:109–123; STRAT:315, 335
- books: IV
- statement: The ladder "connection → stress → release" read as three rungs every interaction climbs fails.
  Counterexamples: (1) sustained transfer with no release: a two-leg junction with T = 1, q_in = q_out = 1 at every
  instant; (2) sustained load with no passage: a seated valve holding drop 5 at flow 0, or a bearing with reactions
  c₀σ + k₁·max(σ − g₁, 0) = P at constant settlement σ; (3) a flow that starts because a source is *removed* (an
  unseated valve with source P = −5 opposing tank drive D = 5: flow 0 until the source is switched off). "Release"
  splits into: a transfer occurring (i ≠ 0 at a present); a regime boundary crossed in a family (zero-flow solution
  exists iff drive lies in the hold set); a restraint or setting edited (an event); a stored difference decaying (an
  interval plus a storage account). Proposed replacement order: what can be connected; which joint conditions are
  possible (compatibility, balance, law) with passage and holding as dual coordinates; how the possible set moves
  across a family; what follows along a history.
- evidence/status: paper argument and finite checks (`sources/book_experiments/BookIV/checks/book4_checks.py`, 36
  items); no Lean. Adopted into the strategy only as "the final title is not settled".
- why it may matter: fixes what a Book IV must make expressible ("Sustained loading, steady transfer, storage, and
  interaction without a release event must fit naturally").
- importance: high

### D-05. Laws: where they live, and the unreconciled Book V / Book VI split
- kind: open-question
- origin: Note E Governor/Owner-accepted; queue heading unclear (Governor-maintained queue); Steward usage in 2March02
- sources: STRAT:317; CUR:251–254; XMAP:83–90; `work/2March02/STEWARD_ACCOUNT.md`:149
- books: III, IV, V, VI
- statement: Strategy: general mathematics about laws may be needed in Books III or IV; particular material laws,
  applicability and deterioration belong in Book V; "The Books V–VI boundary also remains a subject of testing."
  Queue: a group headed "Book VI — laws and confinement". Steward: conservation of current is "a physical warrant,
  Book VI".
- evidence/status: unresolved inconsistency in titles at Gen9 end; Book V has no queued question.
- why it may matter: any successor must decide whether "law" is (i) an abstract premise form (Book I already has
  `LawHoldsOn`-style slots), (ii) a qualification on histories (queue item 22), (iii) a material relation (Book V)
  or (iv) a norm against which performance is judged (Book VI). Gen9 used the word for all four.
- importance: high

### D-06. Cascade 4.0.0 full-series endpoint
- kind: later-book-intention / obligation
- origin: Owner direction for the full March series (so labelled), recorded 2026-11-18
- sources: CUR:287, 311–315; FP:59–63
- books: all
- statement: After the full series across all books, reinterpret or rewrite pinned Cascade 3.0.0
  (`lean/Cascade.lean`, 67,189 lines, SHA-256 2b7e2310…) into Cascade 4.0.0. "Keep a running correspondence to the
  inherited declarations, meanings, and guarantees, including where the newer account preserves them, changes the
  premises, or changes what can be inferred."
- evidence/status: not begun.
- why it may matter: states that the books were meant to *replace* inherited Cascade, with an explicit
  preservation/weakening/strengthening correspondence per inherited declaration.
- importance: high

### D-07. A possible further book for visibility, legibility and knowledge of condition
- kind: later-book-intention
- origin: unclear (Governor-maintained queue; described as "research leads", CUR:287)
- sources: CUR:158, 256–264
- books: placement open
- statement: "Visibility and legibility may fit together in one existing book, warrant a later book beyond the current
  candidates, or begin with a small result near lifting and mature across several books. Follow the mathematics as
  with higraphs and the four verdict statuses." Possible dependencies named: lifting, records, histories.
- evidence/status: open; see D-44, D-45.
- importance: medium

### D-08. Presence as a Book IV/V concept; candidate bearer versus bearer
- kind: later-book-intention
- origin: Owner (Will), 2026-11-19
- sources: `commissions/2March08/authority/OWNER_DIRECTION.md`:1, 7–9; `commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md`:17
- books: IV, V (hypothesis); I–II (constraint)
- statement: Will: "presence if it's what I think it is right now, may be a book four or five concept once we can
  establish the difference between a candidate bearer and a bearer." And: "We have not established a general way to
  identify which candidate is a bearer, or to identify the same bearer across accounts, distinctions, grains, or
  organizational descriptions. We do not yet have settled accounts of identity, boundary, location, role, adjacency,
  or connection sufficient to make those claims." A type variable, finite name, projection, presence predicate or
  subject correspondence is a formal premise, never an earned identification.
- evidence/status: placement hypothesis only; Book II used *stipulated* presence predicates (2March07 controls).
- why it may matter: names an unbuilt distinction (candidate bearer → bearer) as prerequisite to presence, and lists
  six notions (identity, boundary, location, role, adjacency, connection) Will regarded as unearned.
- importance: high

### D-09. Bearer, location and role as separable identities; what each book asks of them
- kind: later-book-intention / open-question
- origin: Governor relay of Owner direction, 2026-11-16; one sentence verbatim Will
- sources: `commissions/MathTest05/reissue/authority/Gen9_Governor_Relay_Bearers_and_Organization.md`:13–29; `…/OWNER_DIRECTION.md`:7
- books: I–IV
- statement: For two records ask separately whether the evidence forces the same physical bearer, the same location,
  or the same role. Controls (abstractly): a sheet replaced under repeated wetting of one bay; a marked unit moved to
  another position and role, versus a replacement taking the same role at the same position; an old line abandoned in
  place while a new one takes the same role on a neighbouring alignment (both bearers coexist; the role passes).
  Proposed premise to retain: "what evidence of shared position in an assembly licenses co-reference, and which
  replacement or rearrangement defeats it?" Assignments of a bearer to a place, connection or role "can have a period
  of validity". Book II asks which memberships/adjacencies/connections/roles are preserved; Book III "what belongs in
  each history across an edit"; Book IV "which connected bearers participate in the physical interaction". Will:
  "We need to be open to more things than identifier location and role. We can't say what a bearer is yet".
- evidence/status: explored in MathTest05–06 at Books I–II only; the Book III/IV questions never taken up.
- importance: medium

## Group B — Book III

### D-10. Candidate participants with state, history and duration (queue item 15)
- kind: generalization-lead
- origin: unclear (Governor-maintained queue, 2026-11-18); generalisation "from candidate bearers to candidate participants" later attributed to Will (INT:179)
- sources: CUR:237; INT:179
- books: III (carried to VI by item 22)
- statement: Generalise the candidate domain from physical bearers to participants "whose identification can depend on
  a relation, passage, state or interval": a voltage across a pair of terminals; air or water passing an opening
  while its material constituents change; weight loading an assembly across an interface. "Let the evidence and
  question determine what has to persist." Test which Book I results carry over unchanged (record qualifications
  K_r, candidate-set agreement S_a = S_b, joint possibilities), which need explicit state, history or duration, and
  which depend on later physical laws.
- evidence/status: untested. The Book IV outline's role/occupant proposal (D-32) and P-ROLE are the only attempts.
- why it may matter: this is the precise transfer question for Book I machinery: is "candidate" parametric in what
  kind of thing a candidate is?
- importance: high

### D-11. A whole's additional degree of freedom (item 36, intake E)
- kind: conjecture / open-question
- origin: Owner, 2026-11-19 (Advisor elaboration labelled)
- sources: CUR:239
- books: III (dependent on I–II sufficiency)
- statement: Will: "each whole has a degree of freedom more than routes and organization". Question: can two
  descriptions agree on organizational membership and routes yet differ on a consequential condition or permitted
  behaviour of a whole? What is the weakest additional freedom, and is it already expressible by a different
  account, distinction, pattern or link qualification? Advisor's open/closed valve control and the label "state of
  an organized whole" are to be tested, not adopted. If the contrast is static and expressible in I/II it does not
  need Book III; if it concerns persistence or permitted futures, the extra temporal premise must be identified.
- evidence/status: untested.
- importance: high

### D-12. Growth of the account under state, time and history (item 37, intake D)
- kind: open-question
- origin: Owner concern, 2026-11-19; Advisor suggestion labelled
- sources: CUR:240
- books: III (planning); I (summary adequacy)
- statement: Will: "I'm a little afraid that we might see a trend that expanding the account of state, time, and
  history in Book III may have propositional or even exponential growth". Questions: does adding state/time/history
  multiply independent propositions, compatible configurations or histories, or the mathematics needed? Which
  correlations must a query-relative summary retain? Advisor test: find a separating pair of histories whose proposed
  summary agrees while a consequential query differs.
- evidence/status: untested; "not a proved compression result".
- why it may matter: ties Book III directly to Book I summary adequacy (a summary suffices for a query on a class iff
  equal summaries give equal answers).
- importance: medium

### D-13. States from the record–distinction higraph of an account; candidate states (item 38, intake L)
- kind: conjecture (specific form obstructed) + later-book-intention
- origin: Owner, 2026-11-19; obstruction by Steward (1March09), accepted by Will
- sources: CUR:241; `commissions/2March07/authority/1M09_GOVERNOR_ASSESSMENT.md`:3–10; `commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md`:5
- books: III; prerequisite Book I formulation; Book II route lifting as comparator
- statement: Analogy proposed by Will: candidate bearer ↔ account; sets and edges ↔ records and distinctions (which is
  which left open); routes arising from set–edge interaction ↔ states arising from record–distinction interaction;
  hence "state lifting that works like route lifting or a modification of it". Elaboration: "We would have candidate
  bearers and candidate states… just as we don't always know the bearer when we make an observation, we also don't
  know the state". Open: are admissible bearer–state combinations independent candidate sets or a joint relation? A
  record may support (bearer A, state wet) and (bearer B, state dry) without the crossed pairings.
  Obstruction (1March09-C1, bounded theorem scope): separate marginal qualifications can have **equal marginals with
  different joint coherence and different verdicts**: marginal composition can lose a shared-reading correlation,
  turn Entailed into Mixed, and conceal an empty joint family; marginal Entailed/Excluded transfers to the joint
  family only with explicit joint inhabitation; the uniform restricted-marginal identity holds exactly for
  *rectangular* coherence. So a state built from separate record/distinction incidences needs an explicit
  compatibility component. "The attempted equation of rectangularity with route fiber connectedness is withdrawn."
- evidence/status: the specific derivation is rejected as Book I/II mathematics; "candidate state" survives as a
  Book III lead; the Advisor's earlier "state as coarser description" reading is withdrawn. Lean: 1March09-C1
  (`Readings`, `ReadLinks`), portable, unseated (see Lean artifacts).
- why it may matter: establishes that any state-candidacy layer must carry joint (not marginal) structure, and gives
  the exact condition (rectangularity) under which marginals suffice.
- importance: high

### D-14. State as organization at different times; linear time; recurrence (item 39, intake M)
- kind: conjecture / open-question
- origin: Owner, 2026-11-19; Advisor separating questions labelled
- sources: CUR:242
- books: III (Book II dependency; possible Book I repair)
- statement: Will: "the question about state is a question about the organization at different times." Organization
  is built elaborately from sets to host varied orientations and "multiple forces on each bearer"; time is linear.
  State "may be built from sets rather than edges of a higraph, or may need a restriction/qualification making
  changes linear". Is cyclicity significant for A→B→A or A→B→C→A? Do not require temporal order to arise from
  organizational edges. Advisor distinctions worth keeping: instantaneous organization versus valuation on an
  organized bearer versus compatible combination; a time-indexed selection of candidate states with several
  histories possible; successive states related by an admissibility relation, a law, or mere record consistency.
  On recurrence: if A names the same full state, the *state-transition graph* has a directed cycle while the
  time-indexed sequence does not; if A is only an observational class, the full states may differ and there need be
  no cycle at the finer level; a single return does not license a stationary transition rule.
- evidence/status: untested; no state construction, cycle axiom or dynamics selected.
- importance: high

### D-15. Members, entry conditions and order for state candidacy; Book III placement (item 40, intake N)
- kind: conjecture (self-declared unsatisfactory) + later-book-intention
- origin: Owner, 2026-11-19
- sources: CUR:243
- books: III; dependencies on I/II "to be determined"
- statement: Will: the higraphic approach gives "sets with distinction-based, restrictive entry conditions creating a
  combined membership and ordering structure" usable "through well-formed 4-value inferences. States need some
  inferential structure like this, so the questions would be 1) what are the members? Degrees of freedom, like
  activation 2) what are the entry conditions? Groupings admitted by candidate bearers; and 3) what are the ordering
  structures? One-dimensional and one-way. That's closer but still wrong". Placement: these "belong in book three
  instead of book one, because that would leave the record/distinction/account formulations from book one alone, and
  … introduce the concept of additional degrees of freedom, which … introduces a new variable fact, which is not
  dependent on anything in book one or book two". Research form: are state variables new primitives over an
  arbitrary bearer while attribution, restriction, organization and joint inference still use inherited I/II
  interfaces? Does four-valued inference (entailed / excluded / mixed / inconsistent) survive, and under which added
  premises? Advisor: is activation a member or a coordinate with values; does organization fix which coordinates
  exist, which combinations are admissible, or both; admission by law versus restriction by record; one-way time
  does not make state change irreversible or deterministic.
- evidence/status: untested; "the three-part assignment is not installed as a definition".
- importance: high

### D-16. Ordered observations, redescription and candidate organizational states (item 41, intake O)
- kind: conjecture + lean-result (static preconditions) + counterexample
- origin: Owner correction, 2026-11-19; Lean by Steward (2March08); adverse case by Steward (2March09)
- sources: CUR:244; `work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean`:161–170; `…/Books/II/AdjConn.lean`:92–100, 1034–1041; `work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md`:28, 50–56; `work/2March09/STEWARD_ACCOUNT.md`:182–200
- books: III (Book II dependency)
- statement: Will: "re-description is is an ordering of observations that can allow different distinctions to appear…
  you look at it at one point in time and two wholes are adjacent given on a given distinction, and you look at it
  at another point in time and those same wholes are connected on that distinction". Use this as a discriminating
  case for an independently established candidate layer, not a definition of state. Questions: temporal extension
  of redescription, a separate ordered-record operation, or both; what warrants that the wholes and the distinction
  are the same across times; changed relational fact versus changed description versus improved knowledge.
  Lean static preconditions (2March08-C1, sorry-free per file header, unseated): `Layers.status_swap`: for
  `F φ : Bool → Prop`, each of Entailed, Excluded, MixedAnswers, Inconsistent is invariant under swapping the two
  accounts — "the statuses ignore any order of the accounts"; `AdjConn.no_order_in_family` and
  `forget_links_identifies`. Consequence recorded: "A before/after reading of a family needs added order structure".
  Adverse case (2March09 draw item 1.5, abstractly): link warrants carry no state/opening index; combining
  before-intervention and after-intervention link records would entail a route that the original evidence denies.
  Repair direction: a coherence relation that excludes cross-state pairs.
- evidence/status: Owner hypothesis untested; static preconditions proved; adverse case retained, repair not built.
- why it may matter: shows concretely that Book II verdicts over families are order-blind, so time is genuinely new
  structure, and that link records need a state index before they can be composed.
- importance: high

### D-17. Non-circular starting point for Book III (item 42, intake P)
- kind: obligation (methodological constraint)
- origin: Owner, 2026-11-19
- sources: CUR:245; INT:157–165
- books: III
- statement: Will: "future physical response cannot be the entry point into state because response is a kind of
  state, so we would have a circular definition. additionally we build logical structures that we can use in the
  future, but we can't build a logical structure based on a future use because that would be circular. We are still
  dealing with sets of candidate bearers and some other new set that will become something like state". Begin with
  the inherited candidate-bearer sets and an additional, not-yet-defined candidate family; study its members,
  admission, relation to bearers and inferential operations before calling it state. Separating questions: can the
  bearer family and the new family be jointly restricted by records with distinct scopes; does the new family need
  indexed members, compatible pairings with bearers, or another relation?
- evidence/status: constraint adopted for the queue; no construction.
- why it may matter: excludes behavioural/bisimulation-style definitions of state as the *entry* construction.
- importance: high

### D-18. Harel statecharts as Book III prior art (intake Q)
- kind: opportunity
- origin: Owner, 2026-11-19
- sources: INT:167–175 (pending at revision 15; **not** placed in the CUR queue)
- books: III
- statement: Once Book III has independently built a candidate-state family, its relation to bearers, and ordered
  occurrences, examine Harel statecharts for hierarchical states, orthogonal/concurrent components, transition
  structure, history mechanisms and abstraction across levels. Constraint: statecharts start with states,
  transitions and events given; do not import those as the foundation or let transition behaviour define state.
- evidence/status: pending intake entry; easy to lose because it never reached CURRENT.md.
- importance: medium

### D-19. Inherited Book III findings: formation, gluing, the keyed middle, event list versus record
- kind: dependency-unestablished / limitation
- origin: Steward (Fable Book III first draft), as reported in the strategy
- sources: STRAT:181, 331–339; B4O:36, 57
- books: III (and IV)
- statement: (a) "Static assembly does not by itself supply a lawful present or lawful history; formation and gluing
  need additional premises." (b) Four constructions "share a comparison involving a middle known only by a key,
  while retaining different sufficient premises" — a reuse lead with "a precise integration obligation";
  correspondence to the original Mathlib-dependent definitions was not mechanically established. (c) Several examples
  with matching endpoints were rejected as one theorem "because they concern different witnesses and questions".
  (d) Possible gap between "a history's own ordered event list and a separately produced record". (e) Book III's
  present of an organized whole has a shared assignment σ borne by no single member; a whole exists iff one centre
  suits every member; with a real balance that is only necessary, and "existence and uniqueness of a formed
  completion under a balance law" was handed to Book IV.
- evidence/status: reported findings at the verification level of the Fable return; the Book III draft is not in
  the folder.
- importance: medium

### D-20. Missing concepts found by later draws: time-indexed presence; additive whole-to-member inference
- kind: dependency-unestablished
- origin: Steward (2March09), 2026-11-19
- sources: `work/2March09/STEWARD_ACCOUNT.md`:206–227
- books: III; "no current home"
- statement: (a) Presence is time-indexed in real cases; the Book II presence predicate has no time index. (b) A
  whole-to-member inference "by additivity of a conserved quantity, not reach" is not expressible in the reach-only
  projection. Recorded as open leads: "time-indexed presence (Book III, item 41) and quantitative whole-to-member
  inference (no current home)".
- evidence/status: open leads; (b) connects to balance (D-26) and to magnitudes "outside the Book I scope" (XMAP:77).
- importance: medium

### D-21. Persistence, onset, accumulation and intervention: what Book I hands forward
- kind: dependency-unestablished
- origin: Steward (1March05 r6 handoff)
- sources: `commissions/1March06/basis/BOOK_I_HANDOFF_r6.md`:38–60
- books: I → III/IV/V
- statement: Formal in Book I: interval persistence; onset is a separate premise (`persistence_on_not_onset`).
  Missing: time-integrated quantities (volume = rate × time; dose) — "A later book needs a quantity and law layer";
  the counterfactual reading of a contrast needs "an intervention on a bearer feature" (`contrast_substitute` is
  non-interventional only); position and geometry; magnitudes; temporal or installation order between bearers;
  graded or shared responsibility; overlapping coarse bearers; toleranced likeness.
- evidence/status: identified extensions, each with "a first failing clause".
- importance: medium

### D-22. Membership + stress → evidence of role; organizational role versus exercised role (items 6, 21)
- kind: open-question
- origin: unclear (Governor-maintained queue, 2026-11-18)
- sources: CUR:238, 229; `commissions/1March03/placement/QUEUE_ENTRY.md`:10
- books: II → III/IV
- statement: Item 6: given where a participant belongs, what can a load or driving difference (tension, compression,
  pressure difference) tell us about its role? Include steady conditions (a member carries load, a boundary sustains
  a difference) and cases where the whole's contribution is established while the participating parts stay unsettled.
  Item 21: relate "what an arrangement equips a participant to do" to "the contribution it actually makes under a
  load, driving difference or operating condition". A replacement may occupy the same position and take over a role;
  an installed participant may stay while its contribution changes. Identify which claim organization establishes
  and which needs a state or history.
- evidence/status: untested.
- why it may matter: a precise I/O specification for the Book II → III/IV interface: (organization) ↦ capacity-type
  claims; (organization + state/history) ↦ exercised-contribution claims.
- importance: high

### D-23. Membership and history as evidence of orientation; location as an adequacy trigger (items 20, 5; X-04, X-05)
- kind: open-question
- origin: Owner proposals A, B, 2026-11-18; boundary wording Owner-stated (quoted in XMAP), refinement by reviewer/Steward
- sources: INT0:24–38; CUR:220–228; XMAP:34–75
- books: II (history-dependent); later books
- statement: "Orientation" = how a participant is situated relative to a specified reference (landmark, ordering,
  direction) within a known whole; "position" = the slot. Which orientations are warranted across compatible
  accounts; what records of membership, moves or replacements distinguish two surviving assignments; moving or
  rotating the whole is a control. Item 5: "What must a history preserve to warrant the relationship…? Include the
  case where the same history leaves two positions or two relations to the reference possible." Owner boundary
  statement (XMAP:37): interface incidence is deferred "because no accepted case yet distinguishes organizations
  that agree at the bearer-relation level. Reopen… when location, position, interface evidence, or another later
  concept distinguishes such organizations or makes a bearer-level summary lose an intended answer." Proposed
  operative trigger (reviewer): a non-vacuous witness pair of complete accounts agreeing on every represented
  membership and relation but differing on an intended query; or a lossy summary; or a later concept (location,
  orientation, history, role, interface evidence, quantity) separating identified accounts; or a challenged
  threshold. Finding: location or relative position was consequential in 7 of 10 sampled records, each time carried
  either by a finer existing bearer description or by a metric plus a stipulated threshold; whether the metric
  belongs to Book II position or to Books III/IV quantity is "an open choice".
- evidence/status: X-04 "not fired"; X-05 deferred research lead. No unique least repair should be presupposed
  (Book I `incomparable_minimal_options`).
- importance: medium

## Group C — Book IV

### D-24. Readout coupling versus conserving junction (queue item 26; conjecture P-READ)
- kind: counterexample + conjecture + obligation
- origin: Steward (Book IV outline); queued by Governor; adopted in strategy as a challenge for Book IV
- sources: CUR:249; STRAT:183, 336; B4O:223–225; B4F:109–115, 130; XMAP:92–93; V4:159
- books: IV (touches Book III §17.2)
- statement: Two kinds of shared assignment σ at an interface. *Readout coupling*: σ is a tuple of readouts, each
  slot fixed by one member; the "balance" is a joint admissibility relation; nothing is summed
  (`valid_sigma_eq`, CoupledFormation). *Conserving junction*: σ is fixed only jointly by all members through an
  additive balance (`thermal_sigma_not_member_function`, ThermalFormation). Worked counterexample: initiator
  junction with reference 15, cold branches of conductance [1, 1], temperature 5 (balance 1·(15 − 5) = 2·5); passive
  junction with reference 5, branches [3, 1], temperature 1. Connector: "passive reference = initiator temperature".
  The passive hot leg draws 1·(5 − 1) = 4 units from the initiator's junction, absent from the initiator's balance.
  Solved as one conserving assembly the temperatures are 75/19 and 15/19, not 5 and 1. So the connector is a supplied
  premise that the passive junction does not load the initiator; it does not refute any theorem stated for an
  arbitrary supplied connector. **Conjecture P-READ:** a readout coupling is a pair of junctions, one per readout,
  at each of which the writer has a fixed-drop law and every reader has the zero-flow law; then equality of read and
  written value follows from compatibility, and non-loading from the reader's law plus balance. Queue obligation:
  recover the actual connector definition and its consumers; determine where the interpretation needs a
  load/conservation relation; resolve by defended interpretation, correction, added premise, conserving
  construction, or scope restriction.
- evidence/status: paper + finite check (items F1–F3); P-READ fails on the thermal pair by 4 units (so that pair
  "exhibits the premise") and is untested on the valve whole. Not Lean. In v4 it was to be "an early focused
  investigation"; v8 deferred it to when interaction is reached. Never executed.
- why it may matter: decides whether Book IV has one or two interface kinds (Modelica flow versus causal
  connectors), and whether indicator records are "participants with a law" (zero-flow relation read as seated valve,
  open switch, ideal indicator).
- importance: high

### D-25. Hold sets and slip sets: passage and sustained load as one object (Theorem 3.2 / I.2; P-HOLD)
- kind: paper-proof + counterexample
- origin: Steward (Book IV outline)
- sources: B4O:229–261; B4F:15–47, 66; anchors `Cascade.Arithmetic.SumFirst` / `SumSecond` (B4O cites Cascade.lean L55451 / L55447)
- books: IV
- statement: K a linearly ordered commutative ring; a port relation L ⊆ K × K between drop v and flow i. Hold set
  Z(L) = {v : L(v, 0)}; slip set F(L) = {i : L(0, i)}. L is *sign-passive* if L(0, 0) and v·i ≥ 0 for all
  (v, i) ∈ L. Series: (v, i) with v = v₁ + v₂, L₁(v₁, i), L₂(v₂, i). Parallel: i = i₁ + i₂ at common v.
  (a) Z(series) = Z(L₁) + Z(L₂) and F(parallel) = F(L₁) + F(L₂) (Minkowski sums), no hypothesis.
  (b) If both are sign-passive: Z(parallel) = Z(L₁) ∩ Z(L₂) and F(series) = F(L₁) ∩ F(L₂).
  (c) (b) fails without sign-passivity: L₁ = {(1, 1)}, L₂ = {(1, −1)} in parallel hold drop 1 by circulating flow;
  neither holds it alone.
  Proof of (b): if v is held by the pair, i₁ + i₂ = 0, v·i₁ ≥ 0 and v·i₂ = −v·i₁ ≥ 0, so v·i₁ = 0; v ≠ 0 gives
  i₁ = i₂ = 0; v = 0 uses L(0, 0). Dual for slip. Catalogue: zero-drop law Z = {0}, F = K; zero-flow law Z = K,
  F = {0}; resistive Z = F = {0}; fixed drop V: Z = {V}; one-way with threshold θ: Z = (−∞, θ]. Corollary I.3: in a
  series chain at zero flow with total drop V, member j's drop is determined iff every decomposition of V into held
  drops gives j the same share; sufficient that every other member holds at most one value. Four predicates kept
  apart: passage possible (L allows some i ≠ 0); driving difference present (v ≠ 0); transfer occurring (i ≠ 0);
  load sustained (v ≠ 0, i = 0, v ∈ Z(L)).
- evidence/status: paper proof; finite checks A1–A8, J1; placeholder P-HOLD = "four Lean lemmas against the unchanged
  `Cascade.Arithmetic` definitions"; test: (b) should need only `L 0 0` and `0 ≤ v * i`. Not formalised.
- why it may matter: the proposed primary object of Book IV; exchanges series with parallel under coordinate swap.
- importance: high

### D-26. Balance as accounting with a supplied closure premise; the power identity as a closure test (Prop. 2.1)
- kind: paper-proof + limitation
- origin: Steward (Book IV outline), on inherited Cascade/ASI declarations
- sources: B4O:55, 199–221; B4M (reuse ledger) 84–107
- books: IV (Book I part isolated)
- statement: A junction is a `Cascade.Balance.Tally` indexed by the incidence pairs at the junction (flows counted into
  the junction, total 0); the one unresolved flow is identified exactly under completeness
  (`Cascade.Balance.singleton_complete_identified`; domain form `Cascade.PortLaws.Junction.junction_flow_identified`).
  Premise: every attached part listed, each once, in the into-junction sign; each clause has an inherited
  counterexample (unlisted branch: flows 3 and −5 observed, third is 2 or 3; duplicate branch; unconverted sign).
  "Closure is supplied in every one of these statements. Nothing in the source *establishes* it." Book I part: "at
  most one answer" is determination by a constant record on admissible pairs; the balance model adds that the family
  is a coset of a subgroup, so determination of an additive question is a kernel inclusion.
  **Proposition 2.1:** on a graph with potentials σ and part flows i, Σ_parts (drop × flow) =
  Σ_junctions σ(x) × (net unaccounted outflow at x); under closure everywhere the left side is 0. Proof: expand each
  drop as a difference and regroup by junction. Corollary: if every element has v·i ≥ 0 and one has v·i > 0 whenever
  i ≠ 0, the sum vanishes only at i = 0 (two-line proof of `Cascade.PortLaws.no_source_no_flow`). The argument uses
  only the sign of v·i, so it applies where the product is not a power (temperature × heat flow).
- evidence/status: paper; finite items D1, D2. Not Lean.
- why it may matter: a candidate *derived* test for the closure premise that every inherited balance result assumes.
- importance: high

### D-27. Junction line versus port-relation line: the bridge (B1–B3; P-BRIDGE, P-UNIQ)
- kind: paper-proof + dependency-unestablished
- origin: Steward (Book IV first investigations)
- sources: B4F:72–131; B4O:23, 57, 265–288; STRAT:337
- books: IV (discharges a Book III handoff)
- statement: Two inherited developments never cite each other: a junction line (organized whole, shared assignment,
  `Functional`, `SlopeAgg`; over ℝ; has existence and Lipschitz regularity) and a port-relation line
  (`Cascade.Arithmetic` pair relations, the domain companion; over ℤ; has uniqueness under weaker hypotheses, a
  maximum principle and comparison). **B1:** for junction x with parts k each having a far reference e_k, gate s_k
  and law L_k (shifted so it reads the junction value P), the organized whole W_x with shared assignment P, member
  responses f_k, member law "f_k allowed by the gated law at P" and balance Σ f_k = 0 has a formed present (P, f)
  iff f witnesses `Cascade.Arithmetic.GatedSum ms law s P 0`. **B2:** W_x is `Functional` iff every gated law is
  right-unique in the flow; a zero-drop member is not functional. **Combined target theorem:** for monotone
  functional members with one strictly increasing conducting member and a continuous pooled response of positive
  slope, a formed present exists, is unique, lies between the references, and its junction value does not rise when
  a further branch is switched to conducting. Worked check: hot leg from reference 2 with flow 2 − T, cold leg to 0
  with flow T gives T = 1 in all three presentations; with the cold leg non-conducting the junction floats to 2.
  Limits: B1 assumes each part meets the junction in one terminal and has no storage; three-terminal parts need a
  relation on two drops and two flows (not attempted); a non-additive balance breaks it.
- evidence/status: paper; finite K1–K3. P-BRIDGE proposed as one Lean file by unfolding; P-UNIQ by composing
  `Cascade.Arithmetic.inter_zeroSecond_gatedSum_unique` with `Functional.completionUnique_iff_sigma`. Strategy
  standing: "a research proposal, not an established universal reduction".
- why it may matter: "decides whether Book IV's primary object is the junction present… or the port relation".
- importance: high

### D-28. Transfer from ℤ to an ordered ring; integrality counterexample (P-RING)
- kind: dependency-unestablished + counterexample
- origin: Steward (Book IV first investigations)
- sources: B4F:53–67; B4O:263, 318
- books: IV
- statement: Claim: every theorem of the `Cascade.Arithmetic` pair-relation section whose proof uses only order and
  ring axioms holds over any linearly ordered commutative ring. The inherited header says "no statement transfers to
  real-valued or other ordered data". Counterexample to existence over ℤ: source 12 − v = i with parallel branches
  of resistance 2 and 3 has its operating point at v = 72/11. Consequence: the reuse of Book I's interval-endpoint
  status theorem over gate settings fails over ℤ because an end of the interval may have no operating point
  (with E = 12, r = 1 and two branches of resistance 2 the values at the four settings are 12, 8, 8, 6, and
  "≥ 7" is entailed over [FF, TF] and mixed over [FF, TT]).
- evidence/status: open; test proposed: re-elaborate the section with ℤ replaced by a variable ring; a theorem that
  breaks elsewhere than integer decision steps "uses discreteness, and that would be a finding".
- importance: medium

### D-29. Node versus difference presentations; "constructed participants" and loop laws (Prop. 3.1)
- kind: paper-proof + limitation
- origin: hypothesis: Owner directive of 2026-11-04 ("constructed participant"; ΔAB + ΔBC = ΔAC), not in folder; proposition: Steward
- sources: B4O:129–141; B4M row "Owner directive and supplement of 2026-11-04"; `sources/migration/ASI_Sourcebook_V3Migration.md`:472–486
- books: IV (and III item 15)
- statement: Connected organization with n junctions and m storage-free two-terminal parts. Node presentation N:
  n − 1 potentials + m flows; m laws + n − 1 balances. Difference presentation E: each drop is its own coordinate
  (a constructed participant); m drops + m flows; m laws + n − 1 balances + m − n + 1 loop laws. **Prop. 3.1:** if
  every part law reads potentials only through the drop, σ ↦ (σ(x) − σ(y)) is a bijection between admissible
  conditions up to choice of reference; dropping one loop law lets E admit conditions no potential assignment
  produces (4 solutions against 1 in the test network). Proof: a family of drops is a coboundary iff it sums to zero
  around every cycle. Failure of the reference-free premise: for a drained pipe the seat load is an absolute level
  against air (`seatLoad_drained`, `fill_decides_load`), which the difference presentation cannot state without
  readmitting a node. E composes better in series, N in parallel and at junctions of multiplicity > 2.
- evidence/status: paper; finite E1–E3. The Owner's constructed-participant directive is "hypothesis, not adopted
  theory"; the coordinate-versus-participant question was left open in ASI.
- why it may matter: the concrete mathematics behind "a voltage across a pair of terminals" as a candidate
  participant (D-10): a derived participant is legitimate only with its cocycle condition.
- importance: high

### D-30. The seat load at two boundaries (Prop. A.1 / Cor. I.4)
- kind: paper-proof (reconciliation of two inherited results)
- origin: Steward (Book IV outline)
- sources: B4O:375–377; B4F:49–51
- books: IV
- statement: Loop: reservoirs with drive D, seated valve, passing pipe, source on with strength P. Unique solution:
  flow 0, seat drop D + P, pipe drop 0, source drop −P. A separately defined hydrostatic "seat load" equals D for a
  full pipe. At D = 0, P = 5 they are 5 and 0. Reconciliation via `Cascade.PortLaws.zeroSecond_takes_drop`: if one
  element has the zero-flow law and every other listed element allows no drop at zero flow, the zero-flow element
  carries the total drop of the list. Applied to [valve, pipe] with total D + P it gives the loop value; applied to
  [valve, pipe, source] with total D its hypothesis fails, since a fixed-drop element with P ≠ 0 holds a nonzero drop
  at zero flow. Missing boundary premise = *source placement*: port difference equals reservoir drive iff every
  element between the far port and the far reservoir is zero-flow-zero-drop. Side finding: `port_diff_eq_drive` is
  an arithmetic identity whose mode hypothesis is unused in its proof.
- evidence/status: reading + finite B1–B3.
- importance: medium

### D-31. The storage bridge; bracket law that glues; relaxation and stability (S1; P-STORE-*, P-STAB, P-HIDE-STORE)
- kind: paper-proof + conjecture + dependency-unestablished
- origin: Steward (Book IV first investigations)
- sources: B4F:136–183; B4O:328–340, 419–427
- books: IV (uses III interval laws; boundary with V)
- statement: Inherited two-reservoir work has both ends — steady flow at a present; effect of a level change on the
  drive — and declares the link missing ("flow → transferred volume → updated operands → re-solved loop").
  **Grade 1 (bracket law):** for a store with area a, level z, net inflow q, a profile is admissible on [s₀, t₀]
  when for all s ≤ t: (t − s)·inf_{[s,t]} q ≤ a·(z(t) − z(s)) ≤ (t − s)·sup_{[s,t]} q. **Prop. S1:** for bounded q
  this depends only on the profile on the interval, restricts to subintervals, and **glues** (additivity in the
  interval, and an infimum over a subinterval is ≥ the infimum over the whole). Contrast: a bounded-oscillation
  condition restricts but does not glue. So storage can enter interval laws "with no integral"; with |q| ≤ Q it
  gives the rate bound Q/a. **Grade 2:** a·ż = q (needs derivative/integral); the bracket law on finer subdivisions
  is its Darboux form. Bridge: q is not supplied; it is the assembled loop's operating point at the current levels,
  which is why assemblies precede time in the outline. Relaxation (discrete): with drive d > 0, a conserving step
  (a_A x = a_B y) gives d′ = d − γ(x + y); if the branch law is sign-passive and the step does not exceed the stored
  difference, 0 ≤ d′ < d whenever there is flow, no overshoot. Four premises of different kinds: sign of flow
  (element law); level change = volume ÷ area with conservation (content law + closure); no retained flow
  (quasi-steady regime); step bounded by stored difference (rate law). Adverse: with inertia the state is
  (drive, flow) and sign of drive does not determine sign of flow (from rest with drive 2 a supplied recurrence
  reaches (−2, 2)); a hidden middle store makes outer levels not continuation-sufficient. Conjectures: P-STAB
  (under the bracket law and a sign-passive tight branch law |drive| is non-increasing along every history and the
  balanced present is the only rest; against a source with a rising stretch the middle operating point is not
  approached from either side); P-HIDE-STORE (for tight branch laws the outer port pairs (potential, flow) of a
  chain of stores are continuation-sufficient). Decisive test for chapter order: can the bridge be stated from the
  branch's two-terminal law alone with stores in series composing pointwise? If yes, time-first is as good.
- evidence/status: paper sketch + discrete check (I1, I2). "Chapters 7–8 are the thinnest part of the outline."
- why it may matter: the first proposed way to obtain a law on an interval from a law at a present, i.e. the
  Book III ↔ Book IV seam; also the first hard boundary with Book V (content law, inertia).
- importance: high

### D-32. Roles, occupants and four meanings of "mode" (P-ROLE, P-NEST, P-MECH)
- kind: conjecture / generalization-lead
- origin: Steward (Book IV outline)
- sources: B4O:103–127, 189; B4F:68, 131–132
- books: IV (III for identity through change)
- statement: A participant is a *role*: a name in a fixed name set with a type of conditions and a set of terminals;
  an *occupant* is what the reference map sends the name to in a case. Examples by kind: two roles on one bearer
  (control and port roles of a valve, coupled by cross-read readouts); a role whose occupant changes while its
  terminals stay (a region of water); a two-terminal part with a law and no state; a boundary terminal (closure or
  exterior role); an external condition (fixed-drop or fixed-flow exterior role). **P-ROLE:** two occupants are the
  same participant for an account when every continuation seen through the role's terminals can be restarted from
  either (keyed criterion with key = port relation at the terminals; right transport as the sufficient premise).
  Test: a region of water with two fillings of equal level — right transport should hold iff every law reading the
  region reads only its level. No inherited instance has material passing through a region ("That is a gap").
  **P-NEST:** for a part that is itself an assembly, its terminal quantity at a shared bearer is minus the sum of
  its inner parts' terminal quantities there (derive from closure inside the inner assembly). **P-MECH:** the hold
  set of a two-well mechanism is Z of a port law at its drive port. "Mode" splits into: control setting (a state
  coordinate, changes only at events); passage condition (derived predicate — "opened" is not "available"); law in
  force (relation selected by the passage condition); driving difference (derived coordinate); motion/flow mode (a
  coarse reading, a state coordinate only when flow is retained by inertia).
- evidence/status: open placeholders; "leads and block nothing".
- why it may matter: the only worked proposal for item 15's identity-through-changing-constituents.
- importance: medium

### D-33. Families of assemblies: where Book I's interval test transfers and where it fails
- kind: generalization-lead + counterexample
- origin: Steward (Book IV outline), on inherited declarations
- sources: B4O:314–326; B4M:109–123
- books: IV (Book I reuse)
- statement: Book I result: the status of an upward-closed question over an order interval is read from its two
  ends. Transfers to gate settings when the terminal value is antitone in the setting (inherited
  `inter_gatedSum_close_more_first_le`) **and** operating points exist at both ends (missing; D-28). Fails outright
  for "the flow is zero" with two opposed sources: not monotone in any of the four product orders
  (`Cascade.PortLaws.Switching.zeroFlow_not_monotone`, `zeroFlow_endpoint_test_fails`); the signed load drop is
  monotone in one order and passes. "The same family supports the interval operation for one question and refutes it
  for another." Joint incompatibility has three inherited instances (coupled valve deadlock; source over rating; two
  latches on a shared supply) — each says a present is unavailable, "None says what happens next": a transition law
  is a further supplied object.
- evidence/status: reading + finite H1–H3.
- importance: medium

### D-34. Nine-chapter Book IV outline, the alternative ordering, and three hard divisions with later books
- kind: later-book-intention
- origin: Steward (Book IV outline)
- sources: B4O:145–171, 310, 338, 350, 419–427; `sources/book_experiments/BookIV/START_HERE.md` (return note)
- books: IV; boundary with V and VI
- statement: Chapters: 1 terminals, roles, orientation; 2 the condition at one junction (compatibility, balance,
  closure); 3 port relations (passage and holding); 4 response (operating points, pooled balance); 5 assemblies and
  what survives hiding an interior; 6 families of assemblies; 7 interaction along a history; 8 transitions; 9
  records of interaction. Chapters 1–6 use no time; 7–8 use Book III throughout. Alternative (parent) order:
  present-and-time before assemblies; test = D-31's bridge test. Hard divisions: (i) "the load path through a
  redundant assembly is an interaction question whose answer needs a material law" (two zero-flow members in series:
  sum of drops determined, split not; two zero-drop members in a loop: every flow is a solution); (ii) the content
  law and column inertia are material laws and the storage bridge cannot be stated without the first; (iii)
  failure thresholds, deterioration of a capacity and adequacy criteria sit on the transition chapter's objects and
  need independent equipment. Gap admitted: geometry enters only as held references; nothing says how a geometric
  condition becomes a terminal.
- evidence/status: outline experiment; "Nothing here is a draft of the book and no Lean was built".
- why it may matter: the most detailed statement of intended Book IV contents and of exactly where Book V must begin.
- importance: high

### D-35. Items to move between books; Part X block criteria fit readout couplings, not junction balances
- kind: opportunity + failed-formulation
- origin: Steward (Book IV outline)
- sources: B4O:308, 431–435; B4M:109–123
- books: I, III, IV
- statement: (a) `Cascade.ValueInUse` (declared value, value in use = declaration if present else default, value in
  fact, what inspection reads; three separated failures `NoValueInUse`, `WarrantLoss`, `CheckLoss`) "belongs in
  Book I": it has no amounts or signs; it is record analysis of a recorded value and its default; Book IV needs it to
  separate a command from a setting in use from an indication. (b) The keyed-middle criterion (Book III 15.2) gains
  another instance (composition through a port pair with key = potential alone: outer pair (6, 0) for laws
  v_a − v_m = i and v_m − v_c = 2i is jointly realised only at interface potential 4 with flow 2, while
  potential-only matching also "realises" it at potential 2 with flows 4 and 1), supporting the question whether it
  should become the general form of Book I's rejoin criterion. (c) Failed generalization: `CoherentMatch` /
  frozen-interface transfer (`FIT`, `fit_glue`) read statically fit readout couplings; "Whether any conserving
  junction has it is doubtful, since a junction potential is shared and is not frozen by a change of load" — argued,
  not tested.
- evidence/status: readings; (c) flagged by its author as among "items most likely to be wrong".
- importance: medium

### D-36. Prior-art tests: ATMS labels are statuses (Prop. 6.1); Modelica connection sets; bond-graph R versus C
- kind: paper-proof + opportunity
- origin: Steward (Book IV outline)
- sources: B4O:387–415; STRAT:197, 363–369
- books: I, IV
- statement: **Prop. 6.1:** for premises (F_k) cutting a family of cases and a yes/no question φ, let Lab(φ) be the
  minimal sets E with ⋂_{k∈E} F_k non-empty and contained in φ. Then φ is entailed over every consistent superset of
  a member of Lab(φ), and Lab(φ ∧ ψ) = minimal consistent unions E ∪ E′ with E ∈ Lab(φ), E′ ∈ Lab(ψ) (de Kleer's
  label properties for semantic entailment). Point of contact: replacing two exclusive assumptions B₁, B₂ by their
  disjunction B and pushing labels forward makes a conjunction look supported although {B₁, B₂} is a nogood — a
  rejoin with the compressed environment as key, exact iff the fine environments are mixing-closed. Modelica: a
  connection set is the fibre of the `bearer` map over a shared bearer; Modelica's "unconnected flow is zero" *is*
  the completeness premise Cascade keeps explicit; Modelica's separation of flow and causal connectors is "the type
  discipline Book IV needs". Bond graphs: thermal member law is an R relation (effort against flow), bearing contact
  a C relation (effort against accumulated flow); "which coordinate is a rate" is a premise present-level formation
  cannot see.
- evidence/status: paper; the bond-graph source was seen only as a search excerpt.
- importance: medium

### D-37. Direction: from the connection, the operating conditions, or both (item 7 later-books lead)
- kind: open-question
- origin: unclear (Governor-maintained queue, 2026-11-18)
- sources: CUR:174–175; `commissions/1March03/placement/QUEUE_ENTRY.md`:13
- books: IV/VI (Book I prerequisite: one-step relation)
- statement: Three controls: a directional allowance for flow (check valve); a pressure difference loading a closed
  valve at zero flow; an open two-way connection whose flow reverses when the driving difference reverses. "Ask what
  warrants an inference about carrying load, sustaining a difference, or transferring something in a particular
  direction." Book I prerequisite distinguishes an account admitting both directions, a family split between
  opposite one-way accounts, and a family warranting A→B while excluding B→A.
- evidence/status: Book I part developed in 1March; physical part untouched. Inherited `reversal_exhibit`
  (B4O:383) shows flow direction through an opening can reverse though no offset changes sign.
- importance: medium

### D-38. From availability to passage: the five premises
- kind: later-book-intention (boundary definition)
- origin: Steward (Fable Book II second draft)
- sources: `commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md`:488–503
- books: II → IV, III
- statement: To say something passes along an available connection x R y requires: (i) a carried quantity or item
  with a value set; (ii) a rule assigning each connection an amount in a situation; (iii) a junction law relating
  amounts in and out; (iv) a response law for situation-dependent parts; (v) for anything that changes, an order of
  situations. "With (i)–(iii) one is in interaction; with (v) in dynamics." Six-word table (context, step,
  interface, change, state, transfer) with the deciding premise that moves each out of static organization, e.g.
  "state: not used… any configuration that has a successor"; "change: a map of cases U… U as a law of succession".
- evidence/status: draft prose; adopted nowhere formally but consistent with v8.
- importance: medium

### D-39. Will's physical agenda for the interaction/material books
- kind: later-book-intention
- origin: Owner (PASI:72, 632 verbatim); elaboration by assistant
- sources: PASI:7–37, 598–698; FP8:42–55, 72–78; FP:27–29
- books: IV, V
- statement: Subjects: position, contact, passage, exposure; driving conditions and response (pressure, elevation,
  resistance; electrical potential; thermal difference; load and material response), preserving "the reference,
  orientation, quantity type, and regime each law consumes"; transfer, storage, balance; material behaviour and
  transitions (condensation: conditions for phase change distinct from accumulation, drying, damage); controlled and
  passive assemblies. Relations and what each needs: *above* (spatial reference, relative elevation); *upstream* (a
  path and a direction — installation, intended operation, or actual movement); *supported by* (contact or
  attachment, orientation, load, constraints, response). Standing distinctions: possible passage, actual transfer,
  capacity, storage, performance. Test of success: "another installation can be described by supplying its
  organization, properties, laws, requirements, and observations while reusing the definitions and proofs."
  Caution in Will's endorsed text: "we shouldn't assume that everything useful about stress can be captured by the
  same structure used for voltage or pressure difference."
- evidence/status: programme statement; Gen9 did not reach it.
- importance: medium

## Group D — Books V and VI

### D-40. Laws qualify histories of candidate participation (item 22)
- kind: later-book-intention / open-question
- origin: unclear (Governor-maintained queue, 2026-11-18)
- sources: CUR:253
- books: III and VI
- statement: Carry D-10 into Book VI. Specify the candidate participant and history at the grain the question needs
  (participants identified by an interface, pair, region, state, event or interval). "Given the organization, test
  which histories a physical law allows and which of those histories the record leaves possible. Preserve law-based
  exclusion, evidence-based exclusion and remaining alternatives."
- evidence/status: untested.
- why it may matter: specifies a two-stage restriction on a family of histories — lawful ⊇ lawful ∧ record-compatible
  — with the *source* of each exclusion retained. This is the history-level analogue of Book I qualification, with
  two kinds of qualifier that must not be merged.
- importance: high

### D-41. Confinement in time, space and direction (item 23)
- kind: later-book-intention / open-question
- origin: unclear (Governor-maintained queue, 2026-11-18)
- sources: CUR:254; Book I counterparts CUR:174, 179 (items 7, 14)
- books: VI
- statement: For a specified participant and quantity test: (time) persistence, variation, intermittency,
  triggering, natural or operated activation, temporal extent; (space) confinement to a boundary, path or part
  versus diffusion across a region; (structure) cyclic or acyclic, branched or single, naturally formed or built;
  (direction) vertical or horizontal orientation and permitted direction. Comparison set: an intermittent
  triggered pump sequence; a sustained beam load; a pressure difference across a closed valve; a voltage difference
  across an open switch. "Examine what the arrangement and laws permit for each of load, a sustained difference, and
  transfer of water, air or current." Book I antecedent (item 14): to infer a fine route is impossible from a
  forbidden whole direction, one needs the premise that every such fine route realises that same direction at the
  whole's boundary; a single account can realise both directions at a whole through separate one-way routes.
- evidence/status: untested beyond Book I directional results. The Fable Book II draft had a static "Parts and
  confinement" section over `Cascade.Confinement.*`.
- importance: high

### D-42. Law warrants carried as premises by earlier books (X-09)
- kind: obligation
- origin: Steward (cross-book map), 2026-11-18; historical record after the repeal
- sources: XMAP:83–90
- books: I, II → later (VI)
- statement: Carried as premises: `LawA` (Book I, "a later-book law slot"); `ClosureLaw`, current conservation
  (Book II, "a Book VI warrant"); `HostLaw`, installation practice; the `ReadingLaw` of one case. "Reopen each
  application when the later book that supplies the warrant reaches it. Check that the warrant's scope covers the
  antecedent actually supplied, and that no two premises presented as independent share a warrant." Related forward
  interface: a verdict derived using `ClosureLaw` "must not be reused as independent corroboration of `ClosureLaw`"
  (XMAP:102).
- evidence/status: open obligations.
- importance: medium

### D-43. What generalization across physical laws must preserve; the c·dx/dt = u example
- kind: limitation
- origin: Governor draft, Owner-accepted (strategy Note D)
- sources: STRAT:133, 303–311
- books: III–V
- statement: "A zero value is not interchangeable with a fixed nonzero value, an approximation, an unknown quantity,
  or an absent coordinate." In c·dx/dt = u, setting c = 0 leaves u = 0 and removes the evolution equation that
  previously determined a rate; a specialization "must establish which claims about states or histories survive".
  A common construction may unify the operation while retaining different sufficient premises; "smallest" and
  "weakest" are comparative unless minimality is proved.
- evidence/status: standing methodological constraint.
- importance: medium

### D-44. Performance, failure and the two experimental dimensions (Notes C, §5)
- kind: later-book-intention
- origin: Governor draft, Owner-accepted; "the original normal / known failure / unknown failure proposal" is unattributed (probably Will's)
- sources: STRAT:99–110, 292–301; PASI:137
- books: VI (and I)
- statement: "Failure" needs a named subject, function, criterion and scope; "Physical damage, component
  unavailability, inadequate system service, and uncertainty about a cause remain distinguishable." Two dimensions:
  (1) hold the physical situation fixed and vary the observations; (2) hold an observation fixed and vary the
  compatible situations or histories. These "allow a component to be unavailable while the assembly still supplies
  its service, or an intact assembly to miss a stated performance requirement." A finite list of explanations is a
  stipulated model family unless completeness is justified. Evaluation = "Compare behavior with a named function or
  requirement". Pre-Gen9 statement of the same: a physical account explains passage; a functional account supplies
  the requirement — "where 'condition' begins to become 'defect,' 'adequacy,' or 'maintenance need'".
- evidence/status: the only content ever stated for the strategy's Book VI title.
- importance: medium

## Group E — Placement open

### D-45. Visibility and legibility, starting at lifting; actual location (item 24)
- kind: open-question / generalization-lead
- origin: lead: unclear (Governor-maintained queue); "Actual location" paragraph: Owner proposal C, 2026-11-18
- sources: CUR:258–266; INT0:40–46; inherited anchor `routesLift_iff_coherent` (`lean/Cascade.lean`:14830)
- books: placement open (near Book II lifting; possibly a later book)
- statement: "Test what a record or projection lets us recover." Start where a whole-level inference needs a
  warranted fine route: "Two fine accounts may produce the same coarse picture even though only one has a fine route
  joining the actual entry and exit contacts." Ask what a record or projection makes visible, which answer can be
  recovered from it, and what additional distinction or lifting premise makes a finer inference available. Pinned
  Cascade's determination and route-lifting results are the starting points. Then relate this to "a record's
  continuing ability to settle a condition over time" (D-46). Actual location: "Two compatible accounts can agree
  that a bearer occupies the first branch past a shutoff along a specified route and still place that branch behind
  different walls. A later observation might establish which wall contains it while leaving its exact course open."
- evidence/status: untested as a unified notion. Related Book I/II results exist (coarse join needs a shared fine
  witness: `join_of_witness`, XMAP:31–32; coarse reach can survive loss of the fine path, inherited finding G44).
- why it may matter: proposes visibility = determination of an answer by a projection, legibility = recoverability
  with a lifting premise, as one subject spanning records, lifting and time.
- importance: high

### D-46. Deterioration in knowledge of condition; Shannon entropy (item 25)
- kind: conjecture + worked control
- origin: unclear (Governor-maintained queue, "research leads", CUR:287); no Owner quotation in the folder
- sources: CUR:268–283, 309, 321–322
- books: placement open (records + histories + laws)
- statement: Hypothesis: "Use Shannon entropy to describe deterioration in our information about a specified
  condition." An observation grounds an answer at its date; intervening events give the thing opportunities to change
  without a new observation; where laws and evidence allow those events to lead to materially different current
  states, the old record loses its ability to settle the current question. Set-up: choose a condition question and
  grain; define the family of candidate histories; state which transitions the laws allow, which events the records
  establish, which changes are unseen; read possible current conditions from the surviving histories. Where a
  probability model is warranted, measure H(current condition | record). "A set of possible conditions gives an
  account of which answers remain open. The Shannon calculation also needs probabilities for those answers."
  **Finite control:** start known-intact; each unobserved event independently causes an irreversible breach with
  probability 1/2 while intact. After one event P(breach) = 1/2, H = 1 bit; after two P = 3/4, H ≈ 0.811 bits: "The
  modeled chance of a breach rises while uncertainty falls" — separating physical deterioration from deterioration
  in knowledge. Observation value: a candidate observation has information value when its possible results
  distinguish histories the record leaves together; with probabilities, compare expected entropy reduction; for a
  reinspection strategy also ask whether the distinction could change a consequential verdict and what it costs.
  Comparison device: two neighbouring hard-to-see items with dated records, shared exposure and different recorded
  work. Research objective: "Find when physical laws and the record together justify checking again, and what
  observation would be worth making." Cited: Shannon 1948; Yeung, theorem 2.38 on conditional entropy.
- evidence/status: hypothesis with one arithmetic control; nothing formalised. Note that with this absorbing model
  entropy is non-monotone in elapsed events (rises to 1 bit then falls), so "deterioration of knowledge" is not
  monotone in time under the hypothesis as stated.
- why it may matter: the only probabilistic proposal in the programme; everything else in Cascade is exact and
  Boolean (see D-55, risk "Exactness only").
- importance: high

## Group F — FUTURE_PLANNING §2 mathematical leads (the Cascade 3.0.0 follow-on handoff)

Common provenance: assistant-authored handoff that Will asked to be kept ("Please keep these suggestions on that
document", PASI:708) and for which he wanted "a focused project" (PASI:712). Summarised in FP:31–39 and FP8:90–104.
Standing in Gen9: "opportunities, not compulsory preliminary projects or assertions that current Cascade lacks the
result" (FP:39). None was executed in Gen9. Anchors are declarations of pinned `lean/Cascade.lean` (3.0.0); those
marked ✓ were found there by name during this recovery.

### D-47. Quotient maps: descent from record classes to answer classes
- kind: opportunity
- origin: assistant handoff, kept at Owner request
- sources: PASI:732–738; FP:33; FP8:94
- books: I (record/answer machinery); consumed by all
- statement: Family ι : I → E, record ρ, question q; r = ρ ∘ ι, a = q ∘ ι. Construct the canonical map
  [i]_r ↦ [i]_a from `Setoid.ker r` classes to `Setoid.ker a` classes; prove computation on representatives,
  surjectivity, identity and composition laws; the map from answer classes to answer values computes to a(i) and is
  injective. Among setoids on I compatible with the answer, ker a is the largest (coarsest sufficient partition).
  Using `RecordTracks`, obtain maps between record classes of the original and changed family and prove that the maps
  for successive changes U, V compose; recover determination-after-change. Anchors: `AnswerKey.descend_classOf`,
  `AnswerKey.descend_unique`, `Determination.Kernels.determines_iff_kernel`, `…determines_trans`,
  `ChangePreservation.RecordTracks`, `ChangePreservation.determinesAfter_of_recordTracks_of_determinesOnChanged`.
  Distinction to keep (FP:33): "A determined question and a live fiber answering the current observation are
  different jobs."
- evidence/status: proof plan; handoff recommended this and D-49 as first Lean work.
- importance: medium

### D-48. Answers at a record value: empty, singleton, conflicting and uniformly undefined fibres
- kind: opportunity
- origin: as D-47
- sources: PASI:740–746; FP:33; FP8:95
- books: I
- statement: answersAt(b) = {a | ∃ i, r i = b ∧ q(ι i) = a}. Empty = no case at that record value; singleton =
  identified answer; for three-valued questions distinguish a family varying between true and false from one where
  the question is undefined in every compatible case (a singleton whose sole answer is `Eval.V3.u`). Prove
  `Determines` ⇔ all sections are subsingletons; for a coarsening π ∘ rFine, the answers at coarse value b are the
  union of answers at the fine values over b; pair coverage preserves all sections. Anchors:
  `Cascade.AnswerKey.determines_iff_answers_partialFunction`, `Cascade.FamilyTransfer.coversPairs_iff_answers`,
  `Cascade.QuestionStatus.determines_iff_fiber_statuses`, `Cascade.RecordingModel.Eval.V3`.
- evidence/status: proof plan.
- importance: medium

### D-49. Necessary observations: separating key sets; inclusion-minimal versus minimum-cardinality (000 / 110 / 101)
- kind: opportunity + counterexample
- origin: as D-47
- sources: PASI:748–756; FP:34; FP8:96
- books: I (bears on Book I open obligation I13, minimal sufficient records)
- statement: Fixed family, existing record, question, and extra readings at keys. For each pair of cases agreeing on
  the existing record and disagreeing on the answer, form the set of keys where their readings differ. A level
  (set of keys) determines the question iff it meets every such set (a hitting-set condition). With finite listings
  give a Boolean check and a refuting pair; applying `greedyDrop_minimal` to sufficiency yields an inclusion-minimal
  level, and for each retained key a witnessing pair agreeing at every other retained key. A conflicting pair with
  empty separating set refutes sufficiency even at the full level. **Example:** three cases with the same existing
  record, readings at (a, b, c) = 000, 110, 101, answers 0, 1, 1. Separating sets {a, b} and {a, c}. Greedy deletion
  in order a, b, c leaves {b, c}; in order b, c, a leaves {a}. So inclusion-minimal ≠ minimum cardinality.
  "availability or cost changes pose further questions". Anchors: `Cascade.Determination.readAt`, `closesAt_mono`,
  `greedyDrop_minimal` ✓ (`lean/Cascade.lean`:2026), `greedy_closes_minimal`,
  `Cascade.KeyLevels.closes_somewhere_iff_full`.
- evidence/status: proof plan with worked example. Book I's own handoff later found the same gap from the other
  side: without a restricted admissible class the indicator of the query is the coarsest determining record and
  determining records need not form a chain (`commissions/1March06/basis/BOOK_I_HANDOFF_r6.md`:29–33).
- why it may matter: the mathematics of "what observation would be worth making" (D-46) and of item 24.
- importance: high

### D-50. Repeated changes: the coarsest record stable under commands (four-state cycle)
- kind: opportunity + counterexample
- origin: as D-47
- sources: PASI:758–766; FP:35; FP8:97
- books: I → III (this is a state/observability construction)
- statement: Carrier of admissible cases closed under deterministic commands. Map each case to the function
  (finite command list ↦ (record, answer) after running the list), including the empty list; take its kernel. Claim:
  this is the largest equivalence that preserves the present record and answer and is stable under each command
  (empty list ⇒ present agreement; prepending ⇒ stability; induction on lists ⇒ any such equivalence preserves every
  future reading). The original record kernel equals it iff the record determines the present answer and tracks every
  command. Finite algorithm: partition refinement; round n checks all lists of length ≤ n; a removed pair carries a
  distinguishing command list. **Control:** four states on a cycle, command "advance one", observation "at zero".
  States 1 and 2 agree now and after one advance and separate after two. Anchors:
  `Cascade.ChangePreservation.RecordTracks`, `…DeterminesAfter`, `Cascade.RefusedEvent.F_not_determines` ✓
  (`lean/Cascade.lean`:38976).
- evidence/status: proof plan. This is Myhill–Nerode / bisimulation-quotient style; note the tension with D-17:
  Will ruled that future response may not *define* state, though it may *test* a structure specified independently.
- why it may matter: a ready-made candidate for "what a record must retain to preserve answers through change" in
  Book III, usable as a test rather than a definition.
- importance: high

### D-51. Composition through a retained middle; spurious splice versus unrealized coarse point
- kind: opportunity + counterexample
- origin: as D-47
- sources: PASI:768–776; FP:36; FP8:98
- books: II/III (route lifting, coarsening)
- statement: For R : X → Y → Prop, input record r : X → B, output reading q : Y → A, the question at x returns
  {q y | R x y}. Claim: r determines this set iff every step out of r x in `Relation.Map R r q` has a witness out of
  *that very* x (the back/zig-zag condition). For two successive relations, exactness on the second step with the
  retained middle record makes the pushforward of the composite equal the composite of the pushforwards; the reverse
  inclusion lifts the second step "from the middle case actually reached". Failure: first step ends at y, second is
  available only from y′, with y and y′ sharing a record — each coarse edge exists, the fine composite is empty.
  Companion: factor a record map through its realized range; for `ReachExact` and `RoutesLift`, the declared-codomain
  version ⇔ surjectivity ∧ realized-range version; test an unrealized coarse point and a genuine splice separately.
  Anchors: `Cascade.Coarsening.StepsLift`, `surj_of_reachExact`, `SingleContext.routesLift_surj`,
  `Cascade.Relations.transported_iff_ker`, `Cascade.Propagation.Observation.obsTransfer_iff_stepsLift`.
- evidence/status: proof plan.
- why it may matter: the same "middle" structure recurs in Book III's keyed comparison (D-19) and Book IV's
  composition through a port pair (D-35b) — a cross-book unification candidate.
- importance: high

### D-52. Rejoining many views: the parity triple and the eventually-false sequences
- kind: opportunity + counterexample
- origin: as D-47
- sources: PASI:778–784; FP:37; FP8:99
- books: I (rejoin); used by III, IV
- statement: Fix a realized key and the set of full view tuples exhibited at it. For finitely many views, rejoining
  all one-view projections is exact iff the exhibited set is closed under replacing any one coordinate of a tuple by
  the value from another exhibited tuple at the same key (patch coordinates one at a time). Negative case: views x,
  y, x XOR y — every pair projection is full, yet (0, 0, 1) is absent ("full pair projections need not justify a full
  joint tuple"). For arbitrary (infinite) view families: finite patching plus closedness in the product of discrete
  topologies should give exactness; the eventually-false Boolean sequences admit single-coordinate replacements and
  realise both values at every coordinate, yet the all-true tuple is absent — closedness is doing real work.
  Anchors: `Cascade.Reconstruction.keyedNoSpurious_iff_keyedMixingClosed` ✓ (`lean/Cascade.lean`:34755),
  `Cascade.Reconstruction.ParityAttributes.pairwise_closure_does_not_extend_to_three_groups` ✓ (:35309),
  `Cascade.Propagation.Compactness.closedSet_iff`.
- evidence/status: proof plan; the parity counterexample is already a Cascade theorem.
- why it may matter: Gen9 rediscovered the two-view form (marginal versus joint, rectangularity: D-13); the
  many-view and infinite cases were never taken up. The eventually-false example is also the pattern of Will's
  1March06 "only the limit settles yes" finite-support question.
- importance: high

### D-53. Tightest definable bounds on a target (monoValB)
- kind: opportunity
- origin: as D-47
- sources: PASI:786–797; FP:39; FP8:100
- books: language/definability (no Gen9 book; inherited Parts XI, XIII)
- statement: On a listed carrier with at least one sentence, a profile is the set of satisfied requirements
  (reading, case) for the truth and non-falsity readings. Order requirements by the transfer preorder `Pre`. Let L =
  requirements some sentence satisfies, B = requirements every sentence satisfies. Claim: definable profiles are
  exactly the upward-closed sets Q with B ⊆ Q ⊆ L. For target P: if B ⊆ P, the greatest definable profile inside P is
  L ∩ {requirements all of whose `Pre`-successors lie in P}; if P ⊆ L, the least definable profile containing P is
  B ∪ (upward closure of P). Test on `monoValB`: transfer carries truth from `false` to `true`; the lower bound
  gives up truth at `false` (`sNeg monoSent`), the upper bound adds truth at `true` (`eqSent`). Anchors:
  `Cascade.RecordingModel.Transfer.Pre`, `SentenceReads`, `sep_iff_notPre`, `definable_iff`,
  `Examples.monoB_not_definable` ✓ (`lean/Cascade.lean`:62612); `Cascade.RecordingModel.Rank.exists_sentenceReads_iff_atomicallyLive`.
- evidence/status: proof plan. The Fable Book II draft deferred "Language and rank" entirely; no Gen9 book claims it.
- importance: low (for the book sequence); medium for Cascade 4.0.0 completeness

### D-54. Two small items: BackwardSchema ⇔ (EM ∧ UC); checked sentence synthesis
- kind: opportunity
- origin: as D-47
- sources: PASI:799–811; FP8:102
- books: I foundations; language
- statement: (a) Prove `BackwardSchema ↔ (excluded middle ∧ UC)` (UC = unique choice). The reverse is
  `backwardSchema_of_em_uc`. For EM at P use I = E = PLift (P ∨ ¬P), identity family, constant `Unit` record, answer
  `some i`; a `some` key value supplies the disjunction and `none` would contradict ¬¬(P ∨ ¬P). For UC use the graph
  of a total functional relation as cases. Keep the exact weak-excluded-middle theorem for the Unit/Bool restriction
  (`backwardSchemaUnitBool_iff_wem` ✓, `lean/Cascade.lean`:2327). (b) Guard `defW` with `defDec`: `defW` uses a
  fallback for missing component witnesses, so a raw `some` can occur on an undefinable target; prove the checked
  result is present iff the target is definable and that a returned formula is closed and denotes the target.
- evidence/status: proof plans.
- why it may matter: (a) calibrates exactly how non-constructive "a total answer key exists" is — relevant to the
  strategy's still-open "choice of logic or possible-world semantics" (STRAT:171).
- importance: medium

### D-55. Standard-name crosswalk, the formation seam, and the pruning rule
- kind: opportunity / open-question
- origin: Steward (ASI Steward advisory note, 2026-11-12, "at Will's request"; "Nothing here is a commission or a decision")
- sources: PASI:815–923; FP8:104
- books: all (Cascade 4.0.0)
- statement: Proposed correspondences, self-rated: `Determines` ≈ functional dependency (high); `HasAnswerKey` strictly
  stronger (high); `NoSpurious`/`MixingClosed` ≈ lossless-join decomposition (medium); `RecordTracks` ≈ view-update
  translatability (medium); `StepsLift` = back condition of a bounded morphism (high); `RoutesLift` ≈ path lifting
  (medium); `ReachExact` (no standard name, low); `CoherentMatch`, `FIT` ≈ possibly noninterference / compositional
  simulation (low, "needs someone to check"); ASI `ILaw.mono`/`glue` ≈ trajectory sets closed under prefix, suffix,
  concatenation (hybrid I/O automata, medium). Layer ↔ field: records/questions/rejoins — database theory; routes,
  coarsening, dynamics — concurrency theory; timed histories — hybrid systems; physical structure — bond graphs,
  Modelica. **"The seam has no off-the-shelf home": formation is an acausal constraint (every member law at one
  shared assignment, no inputs or outputs) sitting underneath a causal transition system. "Expect the new
  mathematics there, and the hard bugs."** Pruning: prune by what model builders consume, never prune
  counterexamples (name-only removal; `not_bRun_comp` — composing boundary pieces manufactures a history no system
  had; `RouteWitness.not_routesLift`). Risks: computability (timed layer noncomputable over ℝ); "Exactness only.
  Everything is Boolean and exact. There is no degree of support and no measurement error."
- evidence/status: "readings. None was checked against a textbook statement or proved as a Lean equivalence."
- why it may matter: locates the expected novel mathematics exactly at the Book III/IV boundary (formation versus
  transition), independently of the Book IV outline, which found the same seam (D-27, D-31).
- importance: medium

### D-56. Gen8 requirements audit: five findings to reconcile
- kind: dependency-unestablished
- origin: Governor plan on Owner direction of 2026-11-13
- sources: FP8:26–40
- books: III, IV
- statement: (1) `Balance.Admissible` permits an unaccounted term; `AdmissibleC` sets it to zero; completeness changes
  whether a lone unresolved contribution is identifiable — what warrants closing the list? (2) `GatedSum` combines
  supplied switched pair relations at a shared coordinate; ASI uses member laws and balance at one assignment — what
  gives quantities meaning and orientation, and what yields existence, uniqueness or a bound? (3) `Formed` concerns
  compatible completion; `ILaw` supplies interval admissibility with restriction and gluing; `EditLaw` needs a
  separate `GuardFrame` premise — which claims concern a present, interval or event, and which profiles are supplied
  or derived? (4) `RecordingModel.restriction_composes` is "a theorem called a law"; `routesLift_iff_coherent` ✓ and
  `CoherentMatch` expose the difference between one compatible successor and individually matching coordinates.
  (5) `junctionAnswer` can return `none` for a defeated premise, nonpositive total weight, or a reading at the wrong
  point — which reason applies? Worked audit case: ask separately whether a transition was permitted and whether the
  associated flow was established.
- evidence/status: initial audit findings, carried as Gen9 downstream reference only.
- importance: medium

### D-57. Inherited ASI baseline relevant to Books III–IV (sampled)
- kind: lean-result (inherited, not rebuilt in Gen9) / limitation
- origin: Governor/Steward ASI sourcebook
- sources: `sources/migration/ASI_Sourcebook_V3Migration.md`:279–365; `sources/migration/CURRENT_V3Migration.md`:1–37
- books: III, IV
- statement (selected, each "supplied" not derived): B1 — a retained control setting, a mechanism's position and a
  conveyor's own motion are different present-condition candidates; command, permitted response and actual position
  are separable without a transition model. B2 — `Acc.couple A B R` couples two typed accounts under a joint
  constraint with synchronous cross-reads; `couple_comm` (swap isomorphism), `couple_indep` (product only when both
  ignore the partner and admissibility is trivial); pairwise constraints need not represent a ternary condition;
  two separately total accounts need not yield a total couple; different feedback schedules need not agree. B4 —
  `PresentComposition.Joint S = ∀ i, S i`; `Realizable`, `AtMostOne`, `Multiple`, `DetAt` keep existence, uniqueness
  and query-fixedness apart; `detAt_iff_determinedOn` bridges to `Cascade.Determination.DeterminedOn`; fixedness can
  be vacuous when unrealized. B5 — `Poss` (edge in some realization), `Coherent` (one realization for a route),
  `Certain` (all realizations); stepwise possibility need not give a coherent route; `routeLifting_spatial_iff`
  identifies spatial lift with `CommonWitness`; a passage route is not actual transfer, capacity or completed motion.
  Migration standing: isolated 12-target candidate verified; 497 of 1,751 graph paths covered; whole-source migration
  incomplete; "Foundation OPEN".
- evidence/status: inherited at qualified experimental standing; not imported into the Gen9 Lean closure.
- importance: low (navigation)

### D-58. The wet-wall trial and the three-direction capability↔architecture method
- kind: opportunity
- origin: Governor plan (Gen9 FUTURE_PLANNING, from Gen8 G8 10)
- sources: FP:41–49; FP8:142–152; CCR baseline §11 D–F (`sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md`:958–983)
- books: all (consumer of the finished books)
- statement: Use one account across consumer questions and apply two separate changes: (1) a new observation undermines
  an earlier explanation with household constraints fixed; (2) the affordable budget changes with physical evidence
  fixed. Track which findings, alternatives, verification duties, plans and past communications each change affects;
  "Do not let budget alter diagnosis or let unchanged wording hide a changed ground." Mathematical requirements
  implied by the consumer baseline: when a ground is withdrawn, find the rival explanations and questions it had
  closed and let them reopen (D3–D4); keep "true of the house then" distinct from "true of the house now" (F1); a
  relation (above, feeds, protects, same as) carries its own uncertainty, which travels with any inquiry along it
  (E3). Gen7 Phase B result worth keeping: distinguish static `DeterminedOn` from the live answer fibre, and fixed
  finite observation coverage from optimisation under changing availability.
- evidence/status: proposed research device.
- importance: low

## Group G — Method for moving between books

### D-59. Foundational comparison routine with a later-book test, and "reopening" (proposed Note L)
- kind: opportunity (method; proposed, not adopted)
- origin: Steward proposal (MathTest08) answering Owner direction of 2026-11-16
- sources: V8P:155, 367–405; `series/MathTest/MathTest08/governance/STRATEGY_INSERTION.md`:1–61; `commissions/MathTest08/authority/OWNER_DIRECTION.md`:25–35; `series/MathTest/MathTest08/STEWARD_ACCOUNT.md`:40–45; `governing/Gen9_Mathematical_Formulation_Routine.md`:7, 24
- books: all
- statement: For a change to a book's primitives: build translations on a declared class, "Prove round trips as
  equalities where they hold, and obstructions as checked theorems where they fail"; then "Prove at least one
  later-book result on each side under the same evidence… Report whether the translation preserves the argument,
  under which premise, and whether the dependency changes." Reopening: when a later book exposes a missing
  distinction, state it as a Lean hypothesis or constructor, find dependents through actual references, place the
  premise at the earliest book its assumptions support. Will's requirement behind it: "A useful difference might be
  that one account derives a distinction the other must supply, supports a question the other cannot state
  faithfully, or lets a later book use an earlier result under weaker justified assumptions." MathTest08's own
  verdict on Scott information systems versus families of cases would be reversed by "A later book (histories,
  interfaces) where Horn-presentable observation content lets an earlier result be used under strictly weaker
  justified premises." Surviving adopted fragment: the formulation routine's "Locate the earliest natural book"
  step ("If incidence, arrangement, state, history, interaction, or another later concept first becomes essential,
  identify the exact line where it enters").
- evidence/status: Note L was *not* carried into adopted v8 (STRAT has no Note L); the earliest-natural-book rule
  survived in the formulation routine.
- why it may matter: names an explicit, still-open reversal test for the Book I foundation that only Books III–IV
  can run.
- importance: medium

### D-60. Book I conceived as abstract inferential structure before referents
- kind: later-book-intention
- origin: Owner, 2026-11-19
- sources: `commissions/2March07/authority/OWNER_DIRECTION_2026-11-19.md`:5; CUR:186 (item 31)
- books: I, II → later
- statement: Will: accounts, records and distinctions "are still not well defined, but that is currently advantageous
  because it is analogous to developing the idea of location by talking about organization in the abstract… allows
  us to develop an inferential structure before we start saying what things records and distinctions actually refer,
  like presence, rates, length, temperature, location, etc." And (item 31): "we may be able to pose book II questions
  that can answer them because they change how we view or define some concepts. We may even roll back to Book I to
  shore-up some of those primitives (are routes, membership, accounts, and distinctions sufficiently or correctly
  defined?)".
- evidence/status: Owner stance at the end of Gen9.
- why it may matter: states the intended relation of Books I–II to later books — later books assign referents
  (presence, rates, length, temperature, location) to structures whose inference rules are fixed earlier — and
  licenses later books to reopen earlier primitives.
- importance: high

---

# Lean artifacts worth refactoring

No Gen9 Lean exists for Books III–VI. The useful artifacts for the later-book subjects are stubs, inherited
anchors, and a few Book I/II candidates whose statements bear directly on Book III.

| Path | What it is |
|---|---|
| `lean/CascadeGen9/Books/III.lean`, `IV.lean`, `V.lean`, `VI.lean` | Five-line stubs carrying the provisional titles; "Destination only". |
| `lean/Cascade.lean` | Pinned Cascade 3.0.0 (67,189 lines): home of every anchor in D-47…D-54 and of `Balance`, `Arithmetic` pair relations, `SignConvention`, `ValueInUse`, `Propagation` (`CoherentMatch`, `FIT`) used by the Book IV outline; reference for the Cascade 4.0.0 reconciliation (D-06). |
| `work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean` | 2March08-C1 Book I `Layers`: reindexing invariance of the four statuses incl. `status_swap` — the precise "families carry no order" fact preceding Book III (D-16). Header states no axiom/sorry. Portable, unseated. |
| `work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean` | 2March08-C1 Book II adjacency/connection controls: `no_order_in_family`, `forget_links_identifies`, `static_family`, `rep_every_no_common`, `pooled_register_feature`, `label_not_identity` (D-16, D-08). Portable, unseated. |
| `work/1March09/lean_candidate_changed/` (candidate `1March09-C1`: `Readings`, `ReadLinks`) | Joint versus marginal qualification, rectangularity condition — the obstruction to the record–distinction derivation of state (D-13). Not opened in this pass; cited from the Governor assessment. |
| `work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean` | Latest Book I definition candidate (views/omission, admission/exclusion: `view_comm`, `admits_comm`, `visible_sole_not_excluded`, `real_entailed_bearer_open`, `report_without_coverage_mixed`) — the interface a Book III candidate-state layer would sit beside. Not opened in this pass; cited from CUR:210–215. |
| `lean/CascadeGen9/Books/II/Assembly.lean` | The one inherited ASI module placed in Gen9 (assembly, reconstruction, replacement); "types/maps/predicates without temporal premises" — the static half of the formation seam (D-55). |
| `sources/migration/Assembly.lean` | Exact ASI input for the above. |
| `sources/book_experiments/BookIV/checks/book4_checks.py` (+ `book4_checks.txt`) | 36 finite checks behind D-24…D-33 (not proofs); the closest thing to executable Book IV content. |
| `commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean` | Lean companion of the Fable Books I–II second drafts (source of the "later book on dynamics/interaction" boundaries, D-38). Not opened in this pass. |

Declared but never written (targets, not artifacts): P-HOLD, P-RING, P-BRIDGE, P-UNIQ, P-READ, P-ROLE, P-NEST,
P-MECH, P-STORE-RATE, P-STORE-EXACT, P-STAB, P-HIDE-STORE (B4F:66–68, 128–132, 180–183; dependency order B4F:187–189).
