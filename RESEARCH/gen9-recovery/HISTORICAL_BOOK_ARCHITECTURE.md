# The historical proposed book architecture of Cascade (Gen 9 and before)

Source-bound account prepared by the Gen 9 recovery, 2026-12-01, against adopted Version N of Books I–II.
**This is evidence of intention. It is not an adopted table of contents and does not predetermine any later book.**
Paths are relative to the Gen 9 folder (`~/Desktop/Cascade Gen9` on the Owner's Mac). The individual research
questions are routed into the register records (`records/D/` mainly); this document keeps the whole picture.

## Summary

1. **Six provisional titles, fixed on 2026-11-15 and never changed** (strategy v1–v4, Governor draft accepted by Will as
   launch strategy): I *Bearers, Distinctions, and Records*; II *Organization, Connections, and Routes*; III *Time,
   States, and Histories*; IV *Interfaces and interaction, including passage, loading, storage, stress, and release*;
   V *Materials, Laws, and Deterioration*; VI *Performance, Norms, and Failure*. Books III–VI were never more than
   five-line Lean stubs in Gen 9.
2. **The reason for the order changed twice.** v4: run complete physical cases through later provisional books while
   I–II stabilize ("Waiting for Book I to be declared finished before examining later subjects would hide some of its
   strongest tests"). v6 (proposed only): advance "by dependencies revealed in the work". v8 (Will's direction of
   2026-11-17, text Governor-written): strictly forward construction — "Each later subject builds on the actual
   earlier mathematics. A reached obstruction can send the work back to the first missing distinction."
3. **The root of Books IV–VI is Will's own pre-Gen 9 question**: after state, time and composition, "What would be the
   next contentful step toward accounting for a house?", with his emphasis on "pressure and elevation, passage
   conditions, resistance, and possible accumulation" and relations such as "above, upstream, or supported by".
4. **An unreconciled conflict**: the strategy table puts laws in Book V and gives Book VI to performance and norms; the
   research queue has "Book VI — laws and confinement". Book V never received a single queued question.
5. **A seventh, unplaced subject** appeared in the queue: visibility, legibility and deterioration of knowledge of a
   condition (items 24–25), which "may fit together in one existing book, warrant a later book beyond the current
   candidates, or begin with a small result near lifting".
6. **Will's Book III thinking moved through eight formulations on 2026-11-19** (a whole's extra degree of freedom →
   states from a record–distinction higraph → that derivation obstructed and the rejection accepted → state as
   organization at different times → members/entry conditions/order, "closer but still wrong" → ordered observations →
   the non-circularity requirement → Harel statecharts as prior art). His last formulation: "We are still dealing with
   sets of candidate bearers and some other new set that will become something like state." The last sequencing
   instruction filed under his direction (in the Governor-composed directive after 2March07): do not begin Book III
   state construction as a substitute for the Book II adjacency/connection question.
7. **Presence** "may be a book four or five concept once we can establish the difference between a candidate bearer
   and a bearer" (Will, 2026-11-19).
8. **Endpoint**: Cascade 4.0.0 — after all books, reinterpret or rewrite pinned Cascade 3.0.0 with a running
   correspondence to its declarations (Owner direction for the full March series).

**Evaluation against Version N, in one paragraph** (detail in Part 3; this is the recovery's assessment, not Will's).
Book III remains a distinct subject (histories, order, identity across stages); N has only a one-step transition
contract (`Cascade.Family.Fitting`), but N's expansion and conservativity theorems already decide two of Will's own
separating questions about a candidate-state layer, and the first Book III construction may turn out to be a
conservative layer over Book I rather than a new foundation. Book IV is almost wholly outside N (everything with an
amount); only its relational skeleton (interfaces, amalgamation, sealed interiors, supports) is inherited. Book V has
no content in either Gen 9 or N. Book VI's two headings are different subjects, and "laws" is better not a book:
abstract law forms are already Book I, laws on histories belong with Book III, material relations with V, norms
with VI. The visibility/legibility subject is the one N covers most (Book I §6, §9.6, §10); on present evidence it does
not warrant a book; its temporal part belongs with Book III and its probabilistic part is a conservative layer
(first control formalized in `lean/Gen9Recovery/KnowledgeDeterioration.lean`).

**Attribution caution.** Queue items 1–23 were composed in Governor-prepared packets that the Governor's documents call
"Owner-directed"; the packets are not in the folder and no Owner wording exists for them. Items 24–25 (including the
Shannon-entropy lead) have no stated origin beyond "research leads". Item 26 is Steward-originated. Will's own words are
quoted below only where a file holds them. (Part 4.)

---

## Path abbreviations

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

# Part 3 — Book-by-book evaluation against Version N (recovery's assessment, 2026-12-01)

What N hands forward, stated once. Book I §16.4: the family algebra (Chapters 2, 4–9) is stated for arbitrary situation
and answer types and imported alone by `BookI.Families`; later work "defines its own situations and questions", states
settings as values asked through `Cascade.askIn`, proves conservativity of added vocabulary, and "supplies whatever
meanings — structure, definitional laws and constraints, types, time — its questions need". Book I §16.3 and Book II
"Scope and limits" list what is not established: no theory of state and change, no identity over time, no quantities,
units, tolerances or probabilities, no role or type system, no causal law, no physical fact. `technical/09` §9.4 lists
eighteen open questions, of which q.1 (candidate bearers as blobs), q.3 (element-level meaning of an edge), q.5
(directional refinement of organizations), q.9–10 (coupled families) and q.12 (distinct bearers, presence, existence)
bear on the later books.

**What "families paired with successors under a supplied transition contract" actually is.** It is one module,
`Cascade.Family.Fitting`, plus a remark in Book I §4.4. A contract is `next : M → Set M`. The future family is
`Cascade.Family.expand Γ next`, the set of pairs (m, m′) with m ∈ Γ and m′ ∈ next m. Three theorems:
`future_field` (the future field of q is {q m′}), `present_preserved` (present fields are unchanged when every member
has a successor, an instance of `Cascade.Family.expand_field`), and `future_needs_contract` (two contracts give two
future fields on one present family; `Combined.future_needs_transitions` is the same for a gate). It is a single step.
There is no iteration, no history object, no order on steps, no identification of bearers across the step, and no
relation between the contract and any law. Book I says so: "Book I proves no more than that about change, and claims
no theory of state."

### Book III — time, states, histories

*Already substantially addressed in N.*
- The static preconditions Gen 9 proved for Book III. Order-blindness of families (D-16, `status_swap`) holds in N by
  construction, since `Cascade.Answer.Field` is the image of a set. Marginal versus joint (D-13, the 1March09
  obstruction) is `Cascade.Agreement.Separating.marginals_not_joint` and `Cascade.Family.pair_field_strict`, and the
  exact condition under which marginals suffice is `Cascade.Assembly.rect_iff_product` (indexed form `irect_iff`).
- The static half of "a whole has a degree of freedom more than routes and organization" (D-11). N's situations
  already pair an organization with a world of attribute values, and `Cascade.Family.Fitting.product_of_orgFree`
  states when the two vary independently. So two descriptions can agree on organization and routes and differ on a
  condition; no Book III is needed for that. The temporal half (persistence, permitted futures) is not addressed.
- One-step change as vocabulary expansion (above).

*Remains a distinct mathematical subject.* Histories as objects; order of observations; recurrence; a candidate-state
family and its relation to candidate bearers; identity of a bearer at two stages; formation of a lawful present and
gluing of interval laws (D-19); time-indexed presence and a state index on link records (D-16, D-20).

*Might integrate into another book.* The first Book III construction may be a chapter of Book I rather than a book.
Will's last formulation (intake P) is "sets of candidate bearers and some other new set that will become something
like state". In N that is literally an expansion: `expand Γ I` with I(m) the candidate states at situation m. N then
answers two of his separating questions without new mathematics. "Independent candidate sets or a joint relation" is
whether I is constant (a product, `pair_field_product` applies) or depends on m. "Does the new layer leave Books I–II
alone" is `expand_field` with its converse through `Cascade.Family.fst_image_expand` and
`Cascade.Supply.conservative_iff`: exactly when every situation has at least one candidate state. This is my reading,
not Will's; he placed state degrees of freedom in Book III because they are "a new variable fact, which is not
dependent on anything in book one or book two", and that is compatible with an expansion.

*Depends on mathematics not yet developed.* Iterating a contract into path families; a correspondence between the
carriers of two stages (function, partial function or relation); interval laws that restrict and glue; a directional
refinement of organizations (N open question 5), which "state as organization at different times" (D-14) needs if
time is to be one-way.

*N machinery it could inherit.* `BookI.Families` with situations := histories; `Cascade.Family.expand` iterated;
`Cascade.Sufficiency` (three sufficiencies of a view under update) and, over it, the lead's `RepeatedChanges.lean`
(`SuffAlong`, `suffAlong_iff_refines`) for "what a record must retain through change"; `Cascade.Supply` acts with
traces, whose trichotomy `Cascade.Supply.act_trichotomy` (conservative / properly restricting / reopening) is a
candidate formal reading of Will's three-way question in intake O (changed description / improved knowledge / changed
relational fact); `Organization.Correspondence` and `Organization.Redescription` for comparing the organization at
two times (book prose only; not opened).

*New investigations suggested.* (1) Iterated expansion: is the n-step family conservative over present questions iff
the contract is serial on reachable situations, and what replaces `expand_field` when the contract depends on
elapsed steps? (2) The D-17 / D-50 tension as a theorem: the kernel of "all future readings" is the coarsest view
stable under commands (lead's `suffAlong_iff_refines`), so any independently specified candidate-state family can be
tested by whether its view refines that kernel, without being defined by it. (3) Rectangularity of the
bearer–state candidate relation as the exact condition for treating candidate bearers and candidate states
separately.

### Book IV — interfaces and interaction

*Already substantially addressed in N.* Only the relational skeleton.
- Composition through an interface when only a value is shared: `Cascade.Relational.MiddleExchange`,
  `Cascade.Assembly.fieldEq_iff_amalg`, `amalg_iff_exchange`. The Book IV port-pair example (D-35b: outer pair (6, 0)
  realised at interface potential 4 with flow 2, spuriously "realised" at potential 2 with flows 4 and 1 when only
  potential is matched) is a failure of middle exchange for the potential-only readout.
- Which interfaces can be single-valued: `Cascade.Assembly.eqRep_iff_difunctional`. A two-sided port matched on the
  pair (potential, flow with opposite sign) is a single-valued interface; matched on potential alone it is not the
  compatibility the physics has.
- Hiding an interior for route questions: `Cascade.Excursion.steps_iff_summary`, `route_congr_summary`,
  `Cascade.Excursion.sealed_enlarge`, and for families of outsides `Cascade.Excursion.Correlated.union_not_exact`.
  This is reachability only.
- Premise supports: `Cascade.Support` is the semantic core of ATMS labels (D-36; proved here).

*Remains a distinct mathematical subject.* Everything with an amount: junction balance and closure, port relations
with hold and slip sets, operating points (existence, uniqueness, bounds), the junction-versus-port-relation bridge,
node versus difference presentations, storage, relaxation, transitions. N declares "No graded evidence, quantities,
units, tolerances or probabilities". None of D-24…D-33 is an instance of an N theorem. Three precise contacts exist
and are recorded: closure of a tally is N's completeness supply (`Cascade.Supply.completeness_closes`,
`known_members_open`); the endpoint test over gate settings is `Cascade.Bracket.decides` and fails over ℤ because the
bracket's top need not be a situation; a "constructed participant" (a drop as its own coordinate) is a conservative
act in the sense of `Cascade.Supply.conservative_iff` exactly when the loop laws are kept, and a reopening act when
one is dropped.

*Might integrate into another book.* The readout coupling (D-24) is an N interface and could live in Book I §10 as
its physical reading. `ValueInUse` (D-35a) belongs in Book I beside §9.2. The time-free chapters 1–6 of the Book IV
outline do not need Book III, which supports the outline's own ordering over the "parent" ordering.

*Depends on mathematics not yet developed.* Ordered-ring arithmetic of port relations (begun here: hold/slip theorem
checked); coboundary/cocycle condition on a graph; existence of operating points (needs an ordered field or
completeness, not ℤ); interval laws from present laws (needs Book III); a typed distinction between readout and flow
connectors.

*N machinery it could inherit.* `Cascade.Assembly` for interfaces and amalgamation, including `CyclicMarginals.cyclic`
(pairwise-consistent parts need not assemble) for indeterminate assemblies; `Cascade.Excursion` and `Excursion.Seal`
as the pattern for "what the outside contributes is a relation among interface points", to be redone with
(potential, flow) pairs in place of walk lengths; `Cascade.Bracket` and `Cascade.Approximation` for families over
settings; `Cascade.Support` for which premises (closure, law, source placement) a determined operating point rests
on; settings as values with `Cascade.askIn` for a "junction" or "port" setting with its own correctness relation.

*New investigations suggested.* (1) An excursion theorem for port relations: for a sealed split, is the outside's
whole contribution to every inside question the relation it induces on interface (potential, flow) tuples, and is
that relation exactly what P-HIDE-STORE calls continuation-sufficient? (2) Is every readout coupling an
`Cascade.Assembly.PreSurgery` whose amalgamation holds, and every conserving junction one where it fails for the
potential-only readout? The thermal pair (75/19 and 15/19 against 5 and 1) is the test case.

### Book V — materials, laws, deterioration

*Already addressed.* Nothing material. N's "law" is two things only: a definitional law (a named formula; appending
one changes no family) and a constraint (restricts the family; "its warrant is the supplier's"), Book I §3.4; and in
Book II a classification law, a constraint on admissible classifications with deletion-stable semantics (§3.6).

*Remains distinct.* Particular material relations, their applicability, and deterioration of a capacity. Gen 9 itself
left this book without a single queued question; its content is known only through the three "hard divisions" of the
Book IV outline (D-34).

*Might integrate.* "Deterioration" splits. Deterioration of a capacity is material (V). Deterioration of knowledge
(D-46) is a records-and-histories subject and does not belong here.

*Depends on.* Book IV's objects (a load split needs a stiffness law; storage needs a content law) and Book III's
intervals.

*Inherits.* The constraint/definitional-law split; `Cascade.Supply.missing_not_union` and `absence_not_negative` as
the non-quantitative form of Note D's "a zero value is not interchangeable with… an unknown quantity, or an absent
coordinate" (D-43).

### Book VI — "performance, norms, failure" versus "laws and confinement"

The two Gen 9 headings are different subjects and N helps to separate them.
- "Laws qualify histories" (D-40) is not a Book VI subject in N's terms. Its form, law-based exclusion and
  evidence-based exclusion kept apart with the remaining alternatives, is a premise catalogue split into two classes,
  and `Cascade.Support.recorded_iff_support` already says when an exclusion rests on one class alone. What it lacks is
  the family of histories, which is Book III. I would place it at Book III as an application of Book I §9.
- "Confinement" (D-41) in space and along paths has an N antecedent in sealed splits; in time and direction it needs
  Books III and IV.
- "Performance, norms, failure" (D-44) has no antecedent in N: no function, requirement or criterion appears. It
  remains a distinct subject. The two "experimental dimensions" of the strategy correspond to two N operations
  (vary the observation with the family fixed: `Cascade.Observation`; vary the family with the observation fixed:
  the field itself), so the evaluation layer can be stated over N without new foundations once a requirement is a
  question with a designated set of acceptable answers. That last step is my suggestion, not a Gen 9 statement.

The Book V / Book VI inconsistency in Gen 9 (D-05) is therefore best resolved by not having a "laws" book: abstract
law forms are Book I (already there), laws on histories are Book III, material relations are V, norms are VI.

### Placement open — visibility, legibility, knowledge of condition

*Already substantially addressed in N.* This is the later subject N covers most.
- Visibility as determination by a projection: `Cascade.Observation.Resolves`, `resolves_iff_factor`,
  `resolves_iff_outcomes`, `restates_iff_coarsest`; over a language `Cascade.Agreement.factors_iff`.
- The queue's starting case, "two fine accounts may produce the same coarse picture even though only one has a fine
  route": `Cascade.Abstraction.zoom_spurious_path`, with the exact lifting condition `Cascade.Relational.zoom_exact_iff`
  and, at interfaces, `Cascade.Excursion.Detour.route_differs`.
- What a retained view can still settle after evidence: `Cascade.Sufficiency.updated_field_recoverable_iff`.
- When a fact about a view can stand in for lost information: `Cascade.Substitution.replaceable_univ_iff`,
  `indispensable_univ_iff` (the profile criterion).
- Which observations are needed: lead's `NecessaryObservations.lean` over N.

*Remains distinct.* A record's continuing ability to settle a condition over time (needs histories); probability
(D-46; N excludes it); actual location (Book II: "'where' is not settled by design").

*Integration.* On this evidence the subject does not warrant a book. Its static part is Book I §6 and §9.6 as they
stand; its temporal part is a chapter of Book III; its probabilistic part is a conservative layer over families
(a measure on a family, entropy of the pushed-forward measure on the field), which changes no N answer.


# Part 4 — Origin of queue items 1–26

Evidence found in the Gen 9 folder; no Owner quotation for any of items 1–26 was found.

1. `CURRENT.md`:332 (consolidation record): items 1–25 were placed 2026-11-18 by a Steward executing
   `Gen9_CURRENT_Consolidation1.zip`; "The Governor verified the complete contents of
   `Gen9_Research_and_Governance_Notes.md` version 2… against the returned `CURRENT.md`"; the note was then retired.
   So the immediate source of the consolidated text is a Governor-held note.
2. `commissions/1March04/BOOK_I_INVENTORY.md`:42–48 names the upstream packets item by item:
   `1March_Research_Queue_Placement.zip` "and 1March02 Governor direction selection" — "Original six leads and the
   directional addition" (items 1–6, and 7); `Gen9_BookI_Candidate_Sets.zip` — items 8–11;
   `Gen9_Record_Qualifications.zip` — items 12–15; `Gen9_BookII_Organization_Lead.zip` — "its added lead" (by
   elimination item 16; the file does not give the number); `Gen9_Joint_Possibilities_and_Confinement.zip` —
   "Cumulative numbering through 23".
3. The same file calls these "the later Owner-directed packets" (line 42) and "Owner-directed material" (line 3);
   `commissions/1March04/placement/PLACE.md`:6 says "The standing Owner-directed queue extends through item 23 in the
   Joint Possibilities packet"; `commissions/1March04/COMMISSION.md`:3 is headed "Owner-directed".
4. Item 7 is attributed to "1March02 Governor direction selection" (inventory line 44).
5. Items 24–25: `CURRENT.md`:287 says only "Visibility, legibility, and deterioration in knowledge are research
   leads", in a paragraph about the 1March04 governance assessment. The Owner later *amended* item 24
   (intake 2026-11-18-C, "actual location") and `commissions/HypothesisIntakeSetup/authority/OWNER_DIRECTION.md`:7
   speaks of "the open visibility-and-legibility question about actual location" as existing.
6. Item 26 was moved from the legacy queued-work list at the consolidation closeout (`CURRENT.md`:334); its content
   originates in the Steward's Book IV outline and strategy v4.

What this supports. Items 1–23 were composed in Governor-prepared packets that the Governor's own documents describe
as Owner-directed. None of the packets is in the folder (they are provider library links), so the wording cannot be
attributed to Will and the extent of his direction per item cannot be established. Item 7 was a Governor selection.
Items 24–25 have no stated origin beyond "research leads" in a Governor-maintained note. Item 26 is Steward-originated.
The phase-1 label "unclear (Governor-maintained queue)" should be refined for items 1–23 to
"Governor-composed, described by the Governor as Owner-directed; packets not in folder". It should stay "unclear" for
24–25. Whether the pre-Gen 9 discussion (PASI:598–698, where Will's own emphasis is "pressure and elevation, passage
conditions, resistance, and possible accumulation") is the root of items 4–6 is plausible from content and is not
documented.

