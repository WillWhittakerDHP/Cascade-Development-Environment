import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Records
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Reference
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Admission
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Attribution
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Determination
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Contrast
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.OneStep
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Steps
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Summaries
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Agreement
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Revision
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Evidence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Register
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Coarse
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Joins
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Population
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Patterns
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Lifting
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Reach
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Correspondence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Orders
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Readings
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Applicability
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Layers

/-!
# Book I — Bearers, Distinctions, and Records

1March05 working candidate r6: the 1March04 freeze `1M04-BookI-F1` (which includes the pre-freeze
revision r4), its additive post-freeze revision r5b, and the additive 1March05 revision r6 (the `Agreement` chapter,
`Summaries.adequate_iff_factors`, occurrence-scoped member law and controls in `Attribution`, and
documentation corrections). Proposed, not seated.
Chapters in dependency order:

* `Records` — record qualifications, inquiries, the four inherited verdicts, negation,
  non-compositionality of verdict labels, condition-indexed records and interval persistence, typed
  range readings, revision versus restriction (I01, I08 fixed-meaning part, I09).
* `Reference` — names, descriptions, register positions, resolved and warranted physical referents
  (I02).
* `Admission` — raw data, proposals, admitted candidates, composites as units, parthood separate
  from steps (I03).
* `Attribution` — possible and warranted attribution, candidate sets, joint attribution, two
  occurrences and sameness, bearing on a target (I04–I07).
* `Determination` — determination, answer keys, transfer from a sample, record composition and
  rejoin, incomparable minimal records (I10–I13 partial).
* `Contrast` — bearer-indexed contrasts within one account under a homogeneity premise (repair r2;
  case finding F2).
* `OneStep` — 1March03 r2, unchanged: one step, route, direction, lifting premises (I14, I15).
* `Steps` — routes under intervention, independent routes, permitted versus realized passage,
  general traversal premises (repair r2, additive to OneStep; case findings F7, F8).
* `Grain` — across an edge, between grains, direction and routes across grains (I16–I18).
* `Summaries` — routes within accounts and adequacy of family summaries (I19).
* `Agreement` — question-relative sufficiency of candidate-set agreement (1March05 r6): what
  equal candidate sets settle, at which declared scope, and which questions need the joint
  candidate pairs.

1March06 development candidate (additive to r6; no r6 declaration changed):

* `Revision` — presentations versus meaning, the information order, consistent joins, the four
  revision operations and their survival rules, finite support and the adverse limit (Inquiry A).
* `Evidence` — admissible readout classes, settling options, minimality, uniqueness conditions,
  discriminators, obstruction and performability (Inquiry B).
* `Register` — listed, unlisted and absent bearers; the r6 view; register growth with
  correspondence (Inquiry C).
* `Coarse` — the coarse attribution setting, two-stage composition, overlap by relation, route
  projection and join warrant (Inquiry D).
* `Joins` — the reachability summary, rectangular rejoin, lossless natural join (Inquiry E).
* `Population` — one populated family of higraph accounts carrying all five inquiries and the
  complete record-to-premise chain.

2March02 proposed placement, integrated on the accepted 1March06 candidate by 2March03 (additive; no
r6 or 1March06 declaration changed; proposed, not seated):

* `Patterns` (2March02 `Laws`, renamed by the 2March04 pattern/matching interface migration; statements
  unchanged under the map) — an abstract pattern over accounts, matching by an account or a family, an
  externally warranted premise, forward and conditional use, restriction to matching accounts,
  no-compatible-account versus exclusion, readings and reinterpretation of one observed value
  (connected to `Revision`).

2March03 proposed additive chapter (proposed, not seated):

* `Lifting` — routes over a family read from the set of compatible account–route pairs; union of
  edges under a joint-realizability premise; restriction by a record and the summary a restricted
  route query needs; lifting a coarse route of any length across a grain under the pinned
  `Cascade.Coarsening.FiberConnected` premise held in the same account (which joins only some member
  pair and fails for directed relations), and the route-local decomposition `JoinChain` into separately
  warrantable crossing steps and per-whole internal links (equivalent to a fine route, not a weaker
  premise); separating controls (legs or fiber links realized only in different accounts; the second of
  two joins obstructing).

2March04 proposed additive chapter (proposed, not seated):

* `Reach` — local routes compose through a permitted intermediate (`routeVia_trans`, the step 2March01
  recorded as missing); length zero, components and direction; cuts characterize disconnection in one
  complete account; known links (soundness gives routes, completeness is needed for "no route"); loop
  erasure keeps a vertex restriction; two-sorted chains project onto the left and right sharing relations.

2March05 proposed additive chapter (proposed, not seated):

* `Correspondence` — accounts under two choices of distinctions on separate account types, related by a
  warranted relation (partial, one-to-many or many-to-one); coverage kept apart from per-pair agreement;
  two-way transfer of all four statuses through the span of related pairs (calling the inherited
  `Cascade.Grain.status_of_represented` once per side); query-specific one-way transfers; coarse
  readability of a fine question as constancy across co-related accounts (the relational form of
  `Grain.Descends`); record commutation conditions; partial questions; subject correspondence kept separate;
  separating controls for account variation versus distinction variation. 2March05 also corrects the
  `Reach` consumer prose (statement-identical).

* `Applicability` (2March07 candidate, proposed, not seated) — partial questions (applicability and an
  answer read only where it applies) across a correspondence of accounts: the two-part report; exactly
  which verdicts a dummy "absent" value changes; partial readability under several partners; two-way
  transport of the full report (calling `Correspondence.status_of_related` twice); applicability as a
  qualification under the two `Orders`; common versus per-account bearer witnesses.

* `Layers` (2March08 candidate, proposed, not seated) — generic relation lemmas: a relation inside a route
  grammar's steps implies reach (so "holds yet not reached" needs a relation outside the grammar); gated
  relations (`Gated J f L`); reach invariant under step-preserving relabelling; a family's four statuses
  invariant under reindexing its accounts (no order among accounts); a gate pooled across accounts.

**Scope boundary (1March07 release review).** Attribution, coarse attribution, register and integrated-chain
results are stated and evaluated for a **single subject** (one bearer per occurrence or query). Set-valued
or multi-contributor subjects (several sources for one occurrence, co-bearer registers, coarse joint
attribution) are outside the evaluated scope; r6 `JointAttributedOn` exists but is not connected to the
chain. This is distinct from the excluded apportioned responsibility. The family-level reading of `Joins`
(an incomplete-information reading) is prose without a theorem.

2March04 documentation corrections (statement-identical; the before/after identities are in the 2March04
return): `Revision` (the closed-world premise is sufficient, not necessary; one entailed-to-excluded
change is what `reinterpret_changes_settled` proves), `Register` (coverage direction; sameness),
`Joins.spurious_pair`, `Grain` (an external review artefact, not a declaration), `Evidence` (the two narrow
controls and their nondegenerate counterparts in `Population`), `Lifting` ("internal").

The inherited `Cascade` reference is imported read-only through these chapters.

Book I supplies abstract premise forms (homogeneity, persistence, blocking, scoped laws,
traversal, modularity, correspondence) and proves what follows from them. It does not supply the
physical laws or observations that would warrant those premises in a case; their interpretation and
warrant belong to later books.
-/
