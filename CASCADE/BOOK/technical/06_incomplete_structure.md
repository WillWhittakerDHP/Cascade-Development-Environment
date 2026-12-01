# Reference 6 — Incomplete structure: declared alternatives, stand-ins and open presentations

Organizations that are not fixed (Book II, §9): listed alternative organizations; route stand-ins
over a declared slot universe, with presence, gates, candidates, refinement by evidence, summaries and the
handoff to the public route; open partial presentations with licensing, the homomorphism sandwich,
operations, gluing, typed views and exact Boolean questions; route questions through an open interface, decided by
extremal excursion summaries and answered through a split, with counted licence evaluations and the reuse of stored
summaries; paths, converses and assembly.

## 6.1 Listed alternatives and stand-ins

<!-- BEGIN GENERATED: moduledoc Cascade.Alternatives -->
### Cascade.Alternatives — unknown organization at the level of the general inference core

`Cascade.Input` fixes **one** interpreted Harel organization; its worlds vary only reference,
existence and attributes.  An organizational stand-in therefore cannot be an `Input`.  Here a
stand-in at the general-core level is a base input together with a **listed family of
alternative organizations** (`Os : List Org`).  The alternatives may differ in blob count,
nesting (`sub`), orthogonal components, edges and bearer assignment.  Identity across
alternatives is declared, not inferred: description indices and bearer tokens mean the same
thing in every alternative, and the first `k` blobs are **ports** (boundary blobs with stable
index); every other blob index is an anonymous artifact of one alternative and may not be named
by a question (`runF` returns `unsupported`).

Proved here:

* `fsem_orgIndep`, `semanticAnswer_orgIndep` — **undecomposed bearer**: a question whose
  formulas (and whose input's constraints and laws) never consult the organization has the same
  semantic answer under every organization; `orgFree_family` — such a question is answered by the
  stand-in without shaping it at all.  `OrgFree` is a sufficient syntactic condition, not a
  characterization; and the family varies only the organization (candidate bearers, existence
  options and reports are shared), so a stand-in whose alternatives change which bearers exist
  needs a family of whole inputs (not built here);
* `runF_eq` — **compatible-structure family**: running the verified reference evaluator `Cascade.Reference.run`
  on every alternative and joining the possibility sets computes exactly the family's semantic
  answer `semanticAnswerF` (built on `Reference.run_eq_semanticAnswer`).  Refusals have a fixed precedence
  independent of list order (`combine`); the port guard covers the question, every law body and
  every constraint (`blobsIn`), and every alternative must contain the declared ports;
* `semanticAnswerF_determined_iff` / `_noAdmissible_iff` and `field_bridge` — that answer is the
  generic `Cascade.Answer.Field` of the family of (alternative, admissible world) pairs;
* `toPoss_ofPoss` — the core's verdicts lose no possibility information.

The family is **listed** (finite, explicitly enumerated).  This is the declared scope: it does
not represent an open-world unbounded topology (see `Cascade.Standin` for the compact interval form
of edge/member uncertainty and its exactness theorems).
<!-- END GENERATED: moduledoc Cascade.Alternatives -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin -->
### Cascade.Standin — stand-ins with unknown members and unknown connections, for bounded routes

A **route stand-in** `p : Standin n` describes a candidate whose internal organization is not
known.  `n` is a *declared ambient slot universe* (a scope restriction, stated as such):

* `ports` — boundary slots whose identity is stable across completions (questions may name them);
* `named` — hidden slots individuated by evidence (also nameable);
* every other slot is **anonymous**: its label is a representational artifact with no identity
  across completions, so questions may not mention it (`ask` returns `unsupported`);
* `presentLo` — slots known to exist; `maybe` — slots whose **existence** is unknown; all other
  slots are absent.  An absent slot does not appear in any completion (it is not an atomic blob);
* `known` / `possible` / `excluded` — supplied edges known present, of unknown presence, known
  absent.  Unknown **edge number** and **endpoints** are represented by the `possible` list.

A **completion** `(P, es)` chooses the present slots and the present edges, every edge lying on
present slots.  `Γ p` is the family of completions.  The question is the bounded route
question (positive length `1 … ℓ`, `Ops.LinkQ`, or its gate-free form `ULinkQ`).

Proved here:

* `edges_family` — the edge projection of `Γ p` is exactly the interval `[known, hiN p]` when the
  declared facts are consistent, and empty otherwise (empty ⇒ `noAdmissible`, never vacuous yes);
* `interval_possYes` / `interval_possNo` — **with gates and worlds**: over an edge interval the
  possible answers of the gated route question are those of the fixed-graph semantics
  on the top and the bottom graph (structure and world independent);
* `routeB_iff` — the executable route test via the combined cone `tcone` decides `ULinkQ`;
* `possYes_iff` / `possNo_iff` — the two-search characterization of one stand-in;
* `askUngated_*` — the stand-in procedure is sound for its supported class (determined answers hold in
  every completion; `underdetermined` carries two **realized** completions; `noAdmissible` implies an
  empty family) and never returns `inconclusive`; completeness of the classification follows from
  `possYes_iff`/`possNo_iff`, since `askUngated` consults exactly each alternative's top and bottom;
* `askUngated_*` — finite **unions** of stand-ins (correlated alternatives) are answered exactly;
  `askHull_*` — the interval hull of a union is sound but may be `inconclusive`
  (`Cascade.Examples.Standin.hull_inconclusive_example`);
* `irrelevant_supplyAbsent_field`, `decisive_*`, `relevant_nil_determined` — question-directed
  refinement for **one** stand-in (not for unions: see `Cascade.Examples.Standin`): unknown edges outside
  `tcone (hiN p)` can never change the answer; once no relevant unknown edge remains the answer
  is determined (exact per-direction usefulness criteria are in `Cascade.Standin.Refine`);
* `witness_small` — **unknown edge number**: a possible `yes` is always realized by a completion
  with at most `ℓ` unknown edges (a member-count cap needs a different threshold — see the
  theorem's doc);
* `glue_interval` — composing edge intervals is again an interval, hence again exact.

**What one stand-in represents** (scope): each potential edge is independently present or absent
among the declared potential edges; unknown member *existence* is represented, and it can change an
answer: establishing that a hidden member is absent removes its possible connections and can turn
underdetermined into determined no (`Cascade.Examples.Standin.Presence.presence_changes_answer`); the presence-forgetting
view suffices only for edge questions of an already given family
(`Cascade.Standin.Abstraction.presence_view_sufficient`).  "At least one of these edges", cardinality
limits, exclusive endpoint alternatives and co-reference between hidden members are not
expressible in one stand-in and need a union of stand-ins (`askUngated`) or a
listed family (`Cascade.Alternatives`).  Distinct slots are distinct possible members by construction.
<!-- END GENERATED: moduledoc Cascade.Standin -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Presence -->
### Cascade.Standin.Presence — route questions whose endpoints may be absent and whose edges may be gated

`Cascade.Standin` answers the bounded route question over a union of stand-ins when every named
endpoint is known present and every edge is ungated.  This module removes both restrictions without
changing what the question asks.

**The question.**  The route question from `S` to `T` presupposes that **its endpoints exist** (the
presupposition named by `Standin.endpointsPresent`): in a completion where some named endpoint is
absent its answer is `inapplicable`; where they are all present it is `yes` or `no` according to
the gated walk (`Ops.LinkQ`) in the world at hand (`answerAt`).  "No route" and "no such endpoint"
are therefore never conflated.

**The family.**  A question ranges over the alternatives of a union; each alternative is a stand-in
together with a condition on the worlds that go with it (`Alt`).  With a world input `I`, the family
of an alternative is the product of its completions with the admissible worlds of `I` satisfying its
condition; a finite union of such products expresses **correlation between structure and gates**
(an unknown edge present only in some worlds) exactly.  Without a world input, the worlds are
unconstrained, and a question is answered only when every edge is ungated (the gates' meaning is
otherwise not supplied).

**The theorems.**

* `presenceYes_iff`, `presenceNo_iff`, `presenceInap_iff` — for one alternative, each answer is possible iff
  it is realized by a **named completion**: the top `(upSlots, hiN)` for `yes`, the middle
  `(upSlots, known)` for `no`, the bottom `(minSlots, known)` for `inapplicable` — each with some
  world of the alternative.  The correlation between member presence and edge presence inside one
  stand-in (an edge exists only on present members) is respected: these completions are members of
  the family (`top_mem`, `mid_mem`, `bot_mem`).
* `worldYes_iff`, `worldNo_iff` — the world part of each search is the possible `yes` of a polar
  question over the world input (`Cascade.semanticAnswer`), built from the gated walk formula
  `Prep.gReach1`; the procedure decides it with the certified relevance closure
  (`Inquiry.closureRun_sound`).
* `interval_needs_independence` — the two-graph reduction is **not** valid for a family in which
  edge presence and gate value are correlated: a family exists whose top graph has a gated route in
  an admissible world although no member of the family realizes one.  The product form of each
  alternative is the condition under which the reduction holds.
* `askUnion_*` — the procedure over a union is exact: `noAdmissible` iff the family is empty,
  `determined a` iff every member answers `a`, `underdetermined` with a realized witness completion
  for every possible answer and `none` for every impossible one.
* `answerAt_restrict` — on a question whose endpoints are known present in every alternative, no
  member answers `inapplicable`, and the answer is the gated route itself: the extension is
  conservative.
<!-- END GENERATED: moduledoc Cascade.Standin.Presence -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Candidates -->
### Cascade.Standin.Candidates — the route question over **candidate** endpoints

`Cascade.Standin.answerAt` reads the endpoint lists `S` and `T` of a route question as **named
referents**: it presupposes that every named endpoint exists (`AllPresent c.1 (S ++ T)`).  A
second question reads them as **sets of alternative candidates**: "does some present member of `S`
reach some present member of `T`?"  Its presupposition is that some source candidate and some target
candidate are present (`CandidatesPresent`); where that fails the answer is `inapplicable`, never
`no` (`candidates_absent_inap`).  Dropping the presupposition altogether would answer `no` for a
target that does not exist, conflating "no route" with "no such endpoint".  The two questions have
different contracts and both are provided; which one is meant depends on what the speaker names.

* `answerAtCandidates` — the question in one completion and one world.
* `candidatesYes_iff`, `candidatesNo_iff`, `candidatesInap_iff` — per alternative, each answer is
  possible iff it is realized by the same named completions as for named endpoints (the top, the
  middle, the bottom), with the candidate presupposition in place of `AllPresent`.
* `WitnessSpecBy` — the witness contract for a per-member answer; `WitnessSpec` is its instance at
  `answerAt` (`witnessSpec_eq_by`).
* `askUnionCandidates`, `askUnionCandidates_answered` — the exact procedure over a union of
  alternatives, with the world searches of `worldPart` unchanged; only the presence tests differ.
* Comparisons: `candidates_singletons` (the two questions agree on single endpoints),
  `candidates_of_allPresent` (they agree where every named endpoint is present and both lists are
  nonempty), `empty_sources_differ` (an empty source list with every named target present: `no`
  for named endpoints, `inapplicable` for candidates), `candidates_congr` (order and duplicates do not matter).
<!-- END GENERATED: moduledoc Cascade.Standin.Candidates -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Refine -->
### Cascade.Standin.Refine — transformation contracts and composition of stand-in operations

Three kinds of change are kept apart, with their exact family-level effect:

| change | effect on the completion family | effect on answers |
| --- | --- | --- |
| **split** on an unknown edge (`split_family`) | same possibilities, a different representation (a union of two stand-ins) | field unchanged (`split_field`) |
| **supply** (evidence: `supplyPresent`, `supplyAbsent`) | restriction (`supply*_family`) | field can only shrink; determined answers survive unless the family empties |
| **revise** (withdraw an exclusion, admit a slot as possibly present, admit a further possible edge) | widening (`widen_family`) | every completion survives; further answers may appear (`Cascade.Examples.Standin.revise_changes_answer`) |

Composition and reuse:

* supplies commute and are idempotent as families (`supplyAbsent_comm`);
* the relevance filter may be **reused** after any supply as a sound superset
  (`relevant_supplyAbsent_sub`, `relevant_supplyPresent_sub`) — a sufficient reuse condition, not
  a claim that recomputation is pointless;
* **decisiveness is not reusable**: an edge that is not decisive can become decisive after
  another supply (`Cascade.Examples.Standin.decisive_not_stable`), so the choice of the next supply must be
  recomputed;
* `present_supply_settles_iff`, `absent_supply_settles_iff` — the exact per-direction effect of
  one observation (the converse of `decisive_present` / `decisive_absent`);
* `investigate` — a question-directed refinement loop against a source of observations that asks
  only about identifiable edges; `investigate_sound` (a determined result is the true
  completion's answer); `relevant_nil_not_under` (its stopping condition).
<!-- END GENERATED: moduledoc Cascade.Standin.Refine -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Summary -->
### Cascade.Standin.Summary — a question-sufficient summary of an *unknown* interior

The weighted port summary `Combined.summary` needs a **known** finite interior.  For a stand-in whose
interior is unknown (unknown members, edges and topology within the declared universe) the
following object substitutes for the structure under an explicit question contract:

* contract: positive-length route questions between one port `s` and one port `t`, gate-free,
  with bound `ℓ ≤ ℓmax`;
* data: for each port pair, `thrHi` (least bound at which `yes` becomes **possible**) and
  `thrLo` (least bound at which `yes` becomes **certain**), each `none` if not reached by
  `ℓmax`.

`summary_exact` proves that the stand-in's possible answers for every question in the contract
are read off the two thresholds.  A threshold is a walk length, **not** adjacency (a threshold
of 2 says a two-segment passage is possible, not that the ports touch).  Questions outside the
contract (larger bounds, sets of ports with correlations across pairs, gated meanings, member
counts) are not answered by the summary.

**Applicability.**  `summarize` does not check that a port is known to exist; `summary_exact` is
a statement about the edge-only predicate.  The
guarded `summarizeG` gives thresholds only for ports known present (`declined` otherwise),
separates `gated` / `inconsistent` constructions from a valid (possibly empty) summary, and its
reader `readG` is proved to give exactly `ask`'s outcome class (`summarizeG_ask`).
<!-- END GENERATED: moduledoc Cascade.Standin.Summary -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Abstraction -->
### Cascade.Standin.Abstraction — views of completion families, and what a view forgets

* `Cascade.Family.field_view` — a view that is sufficient for a question preserves its exact answer field (the
  set-level form of `Cascade.Abstraction.eval_view`).
* `presence_view_sufficient` — for a route stand-in, forgetting which slots are present is a
  sufficient view for every route question (the answer depends on the edges only) …
* `presence_view_loses_count` — … but not for member-count questions: two completions with the
  same retained edge list and different numbers of members.  The projection has no inverse and
  the count cannot be restored from the view.
* The product of marginals loses a correlation at the level of fields (`Cascade.Family.pair_field_strict`)
  and of listed families (`Cascade.Abstraction.marginals_not_sufficient`).  The quotient of one
  graph can invent passage (`Cascade.Abstraction.zoom_spurious_path`), and the hull of a family can
  invent passage (`Cascade.Family.hull_not_complete`); the stand-in procedures report the hull's result as
  `inconclusive`, never as an answer.
<!-- END GENERATED: moduledoc Cascade.Standin.Abstraction -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.Handoff -->
### Cascade.Standin.Handoff — from a route stand-in to the public request-level link relation

The request-level meaning of a supplied link is `Prep.LinkSem` (reference, descent at the two
ends, gated walks of `1 … ℓ` admitted supplied edges).  When the *supplied edges themselves* are
uncertain (a stand-in over the blobs of the input's organization), the possible answers of the
public relation over the whole completion family reduce to **two fixed supplies**: the upper
edge list for `yes`, the known edge list for `no` (`standin_linkSem_possYes`, `standin_linkSem_possNo`).

**This module is the semantic reduction.**  The public procedures do not accept the two fixed
lists *on the user's physical organization*: admission refuses a supplied edge that is not an
edge of the organization (`edgeNotInOrg`) and an empty link supply (`vacuousLink`), both reported
by `Supply.problems`.  The executable relationship is `Cascade.Standin.HandoffExec`: each fixed list is run
on the **hypothetical organization of its own completion** (organization edges exactly that list;
admitted, `compl_admitted`), an empty list or `ℓ = 0` is decided as a semantic *no* without
submission, and the combined public answers are proved equal to `ask`'s outcome class
(`handoffAsk_exact`) for the gate-free class.  For gated stand-ins only the semantic reduction is
proved.  `LinkSem` also reads the fixed organization of `I`: slots that are absent in a completion
still exist as blobs there, so the handoff is meaningful only for questions whose endpoints are
present (absent slots carry no edges in any completion, so they cannot carry a walk of positive
length).  Structure and world are independent here: a correlation between an unknown edge and a
gate is outside this handoff (it needs a union of stand-ins, `Cascade.Standin.askUngated`, or a joint
family).
<!-- END GENERATED: moduledoc Cascade.Standin.Handoff -->

<!-- BEGIN GENERATED: moduledoc Cascade.Standin.HandoffExec -->
### Cascade.Standin.HandoffExec — an executable stand-in → admitted public procedure → answer path

`Cascade.Standin.Handoff` proves that the possible answers of the request-level link relation over a
stand-in's completion family reduce to two fixed supplies (upper `hiN`, lower `known`), but the
public procedures' admission refuses those supplies when the organization lacks their edges
(`edgeNotInOrg`) or the list is empty (`vacuousLink`).  This module supplies an executable
relationship between the two for the supported class.

#### What the public procedure consumes, and why that is not an enlargement of a physical
organization

For a completion `(P, es)` of a stand-in `p : Standin n` the adapter builds
`complInput n es s t`: the declared slot universe as **atomic** blobs (slot `x` holds bearer `x`),
two descriptions naming the endpoint slots' bearers, and as organization edges **exactly** `es`
(`complOrg_hasEdge`).  This is the **hypothetical organization of that completion**: it exists only
conditionally on the completion, and it is not an edit of any physical organization.  The
adapter uses only two completions, both members of the family (`top_mem`: `(upSlots, hiN) ∈ Γ`,
`bottom_mem`: `(upSlots, known) ∈ Γ`).  Slots absent in a completion remain blobs of the
hypothetical organization but carry none of its edges, so no walk of positive length touches them.

* **Conditional** (per completion): on `complInput n es s t` the request-level semantics is
  exactly the stand-in's edge-only route question on `es` (`linkSem_compl`, `rSem_compl`).
* **Admitted**: such an input with a nonempty in-range gate-free edge list and `ℓ ≥ 1` is admitted
  by the preparation `Prep.prepare` (`compl_admitted`), hence by the public route (same decision,
  `prepare_eq_admT`).  An empty list or `ℓ = 0` is **not** submitted: for that completion the route
  question is a semantic *no* (no edge can be walked), decided without the public procedure
  (`sideAsk` and `routeB_vacuous`), never reported as a defective supply.
* **Possible in the family**: `yes` is possible iff it holds in the top completion, `no` is possible
  iff it fails in the bottom completion (`Cascade.Standin.possYes_iff`/`possNo_iff`).

`handoffAsk` combines the two public answers; `handoffAsk_exact` proves that every answer it
returns is exactly the class of `Cascade.Standin.ask`'s outcome (determined yes / determined no /
underdetermined), and its refusals (unsupported / noAdmissible) coincide with `ask`'s
(`handoffAsk_unsupported`, `handoffAsk_noAdmissible`).  A public call that does not answer
(resource or class refusal) is reported as `refused`, never as a verdict.

Scope: gate-free stand-ins, one source and one target port, both known present (the class of
`ask`).  Gated stand-ins: the semantic reduction `Cascade.Standin.Handoff.standin_linkSem_possYes` and `Cascade.Standin.Handoff.standin_linkSem_possNo`
holds, but this module does not build the gated fixed inputs (the gate descriptions belong to the
user's input), so no gated capability is claimed here.
<!-- END GENERATED: moduledoc Cascade.Standin.HandoffExec -->

<!-- BEGIN GENERATED: moduledoc Cascade.Reversal -->
### Cascade.Reversal — reversing every edge and exchanging the endpoints

`backSet` *is* `fwdSet` on the reversed edge list (`backSet_eq_fwdSet_rev`); the counted bitmap
closures agree including their counted work (`backBM_eq_fwdBM_rev`); the route cone commutes with
reversal, as lists (`cone_rev`, the companion of `Combined.tcone_rev`) and as a counted procedure at
identical work (`coneBMC_rev`); the gated route relation has the relational converse `linkQ_rev`.
The converse is a different question, not physical bidirectionality (`linkQ_not_symmetric`), and
duality is not inversion (`fwdSet_not_injective`).  At request level a link supply has the converse
`linkSem_rev`, but the transposed supply is refused by admission (`transpose_refused`): converse
questions are served by swapping the request's arguments.
<!-- END GENERATED: moduledoc Cascade.Reversal -->


## 6.2 Open partial presentations

<!-- BEGIN GENERATED: moduledoc Form.Graph -->
### Form.Graph — leaf-level connection graphs, homomorphisms and an executable bounded route test

Graphs here are lists of directed connections between natural-number **leaves** (connection
carriers).  Nothing is assumed about which numbers are "present": a leaf occurs in a graph by
occurring in its edge list or its leaf list.  Unknown numbers of members are therefore
representable as unknown sets of leaves, without a fixed ambient universe.

* `Walk E k a b` — a walk of exactly `k` connections;
* `Walk.map` — a **homomorphism** (any function on leaves sending every connection to a
  connection) carries walks to walks of the *same* length.  This is the single transfer
  principle used by the stand-in sandwich in `Form.Pres`;
* `layer` / `routeB` — an executable layered search, proved to decide the bounded
  positive-length route relation (`routeB_iff`).
<!-- END GENERATED: moduledoc Form.Graph -->

<!-- BEGIN GENERATED: moduledoc Form.Pres -->
### Form.Pres — partial presentations of candidates, their completions, and the sandwich

#### What is represented

A **presentation** `P : Pres` is what is *declared* about a candidate and its surroundings.
It does not fix a universe of members or connections.

* `refs` — the **declared referents** (identifiable: questions may name them).  Every other
  number is an *undeclared* leaf: an unrepresented member, anonymous by construction.
* `parent` — declared whole/part pairs `(part, whole)`.
* `openI` — referents whose **interior is open**: they may own undeclared leaves directly.  A
  declared referent that is not open and has no declared part is a **point** (known atomic: it
  is its own single leaf).  A referent that is not open and has declared parts is a **closed
  whole** (its leaves are exactly its parts' leaves).  *Unknown* (open) and *atomic* (point) are
  different declarations.  Interior openness concerns membership only; which connections may
  occur is governed by boundaries.
* `closedB` — referents whose **boundary is claimed closed**: a connection with exactly one leaf
  inside the referent **crosses** its boundary, and may do so only under an authorizing
  declaration in `possible` (see `lic`).  **Omission means open** (empty adjacency never closes a
  boundary).  Every closure is a cut of its own referent: a closure claim on a whole constrains
  connections between the whole and its outside (including from its parts to the outside), and
  says nothing about connections between its parts; a closure claim on a part constrains
  connections into and out of that part, including from the rest of its whole.  An open common
  ancestor does not override a part's closure.
  *Terminology:* a **closed whole** (interior not open, declared parts) and a **closed boundary**
  (`closedB`) are independent declarations; "closed" in `msgUnresolved` and `attach_split` refers to
  the interior, in `lic` and `closeB` to the boundary.
* `unsettled` — referents whose existence is unsettled.

Connections are stated **at referent level** in three lists with two different roles:

* `possible` — the **declared scope**: `(x, y)` permits a connection from some leaf of `x` to some
  leaf of `y`, and authorizes crossing every closed boundary that separates `x` from `y` (never a
  closed boundary below `x` or `y`).  Changing `possible` (or `closedB`) is a **scope revision**.
* `known` — **evidence**: some leaf of `x` connects to some leaf of `y`.  When `x` or `y` is not a
  point, the attachment inside it is *unresolved*: a known whole-level connection is never
  silently attached to every part.  Evidence **grants no permission**: adding a known connection
  restricts the completion family to those realizing it (`Form.Pres.observePresent_iff`); an
  observation outside the declared scope yields an empty family (reported `noAdmissible`), never
  a silent enlargement.
* `excluded` — **evidence**: no leaf of `x` connects to a leaf of `y`.

A **completion** `G : Comp` is a complete leaf graph: leaves, an ownership map (each leaf is owned
by at most one declared referent; unowned leaves are undeclared exterior members), and
connections.  `Completes P G` is the declarative admissibility condition.  The leaves of `x`
in `G` (`den`) are the leaves owned by `x` or by a declared descendant of `x`.

#### The sandwich (`possYes_iff`, `possNo_iff`)

For the route question "some leaf of `S` reaches some leaf of `T` in `1 … ℓ` connections",
every completion maps homomorphically **into** `top P` (one leaf per holder plus one exterior hub,
all licensed connections) and, when every known connection is resolved to holders, `bot P`
(every non-point holder exploded into separate attachment leaves, known connections only) maps
homomorphically **into** every completion.  Both are themselves completions.  Hence the exact
possible answers are given by two executable searches, without enumerating completions, for
families with unbounded numbers of undeclared members and leaves.  This is the homomorphism analogue of
the two-search criterion for inclusion (`Cascade.Family.twoSearch_exact_iff`); neither is derived from
the other.
<!-- END GENERATED: moduledoc Form.Pres -->

<!-- BEGIN GENERATED: moduledoc Form.Check -->
### Form.Check — an executable admissibility checker, proved equal to `Completes`

`completesB` decides whether a *given* complete structure is admitted by a presentation
(`completesB_iff`), and `ansB` decides the route question in one given complete structure
(`ansB_iff`).  They are used to check hand-built reference structures and countermodels
against partial presentations; they are never the answering procedure (which receives only the
presentation).
<!-- END GENERATED: moduledoc Form.Check -->

<!-- BEGIN GENERATED: moduledoc Form.Assemble -->
### Form.Assemble — interface summaries, exact gluing of local pieces, and reuse after change

Local pieces are glued along an explicit **interface** `I` (a list of leaves).  Shared leaves
outside `I` are not permitted (`Separated`): sharing a name is not, by itself, an identification,
and an identification must be declared by putting the leaf on the interface.

* `HWalk E I k a b` — a walk whose intermediate leaves avoid the interface;
* `summ E I ℓ` — the interface summary: `(p, q, k)` for interface leaves `p, q` joined by such a
  walk of length `k ≤ ℓ`.  A summary entry is a summarized passage, **not** adjacency;
* `route_iff_summary` — for interface endpoints, a bounded route exists iff a summary walk of
  total length `≤ ℓ` exists (projection cuts the walk at interface leaves; lifting re-expands);
* `hwalk_glue` / `summ_glue` — for separated pieces the summary of the union is the union of the
  summaries (no hidden passage switches pieces without crossing the interface);
* `glue_exact` — **interface questions over the glued graph are answered from the local
  summaries alone**;
* `reuse_of_summary` — **incremental contract**: replacing a piece by one with the same summary
  (as a set) leaves every interface answer of the glued graph unchanged; otherwise the changed
  piece's summary must be recomputed and the summary query re-run (`Form.Demo` measures this);
* `sRouteB` — executable bounded route over a summary (`sRouteB_iff`).

The adverse cases are exhibited in `Form.Demo`: an added connection at an open boundary that
completes a distant route changes a summary; a shared premise changes several summaries; and
two pieces whose separate summaries allow passages that need incompatible shared conditions are
outside this (ungated, condition-free) contract.
<!-- END GENERATED: moduledoc Form.Assemble -->

<!-- BEGIN GENERATED: moduledoc Form.Ops -->
### Form.Ops — operations on presentations, with correspondences

Throughout, "old" refers to the presentation an operation is applied to (its referents,
completions and questions) and "new" to the presentation it returns.

Each operation is an actual constructor on presentations.  Its contract is proved about the
completion families, not placed in a record field.  The kinds of change are kept apart, and the
operation names say what they do to what:

| operation | kind | contract |
|---|---|---|
| `expose P w parts opn present` | **decompose a whole into declared parts** (identity of `w` kept; parts are new, distinct referents) | reduct `redC` maps new completions to old ones (`expose_red`); old questions are answered through it unchanged (`expose_ans`); with parts of unsettled existence every old completion is itself a new completion (`expose_cover`), so old answer fields are preserved exactly (`fieldA_expose_eq`).  This is coverage of the old family, not literal surjectivity of `redC` on raw `Comp` values (ownership of inactive numbers is unconstrained) |
| `observePresent`, `observeAbsent`, `establish` | **evidence** | the new family is exactly the old family intersected with the observed proposition (`observePresent_iff`, `observeAbsent_iff`, `establish_iff`); evidence grants no permission |
| `attach P x w c`, `attachS` | **resolve where a whole-level connection lands** (evidence) | exactly an intersection (`attach_iff`); over the parts of a closed whole the alternatives are exact (`attach_split`) |
| `normalize` | **record entailed existence** | no completion changes (`normalize_iff`) |
| `declarePossible`, `openBnd` | **scope revision (widen)** | every old completion remains (`declarePossible_sup`, `openBnd_sup`); determined answers can change (`Form.Demo`) |
| `closeB`, `withdrawPossible` | **scope revision (narrow)** | restrictions (`closeB_sub`, `withdrawPossible_sub`) |

There is no interior-closure operation (`closeI`) in this layer: an exposed whole stays open, and
the closed-whole examples are authored as such.

Equality of answer fields for old questions is derived from these family relations
(`fieldA_*`), never assumed.
<!-- END GENERATED: moduledoc Form.Ops -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Basic -->
### Form.Ops.Basic — declared mentions and answer fields

Lemmas that everything a well-declared presentation mentions is declared, and the answer field of a route question over the completion family; the base for every operation on presentations.

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Basic -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Frame -->
### Form.Ops.Frame — presentations with the same declared tree

`SameTree` and `SameFrame` (same referents, containment and interiors; and the same scope), their invariants, the monotonicity of licensing, and `Realizes`: the shared infrastructure of every operation that keeps the declared tree.

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Frame -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Revise -->
### Form.Ops.Revise — evidence, scope and normalization on a fixed declared tree

Evidence restricts the family exactly (`observePresent_iff`, `observeAbsent_iff`, `establish_iff`); scope revision widens or narrows it (`declarePossible_sup`, `openBnd_sup`, `closeB_sub`, `withdrawPossible_sub`); normalization leaves it unchanged (`normalize_iff`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Revise -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Attach -->
### Form.Ops.Attach — resolving where a whole-level connection lands

`attach` records that a known connection to a closed whole lands at one of its parts: an exact intersection of the family (`attach_iff`); over the parts of the whole the alternatives cover the family exactly (`attach_split`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Attach -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.AttachSource -->
### Form.Ops.AttachSource — source-side attachment

`attachS`, the mirror of `attach` for a connection whose source is a closed whole: an exact
intersection (`attachS_iff`), a restriction (`attachS_sub`), and exact alternatives over the parts
(`attachS_split`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.AttachSource -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Individuate -->
### Form.Ops.Individuate — introducing a fresh top-level referent

`introduce` declares a fresh top-level referent with an open interior, an open boundary and
unsettled existence (pure unfolding); answer fields of questions about the old referents are
unchanged (`fieldA_introduce_eq`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Individuate -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Decompose -->
### Form.Ops.Decompose — exposing the declared parts of a whole

`expose` decomposes an open whole into declared parts, keeping its identity.  The reduct `redC` maps new completions to old ones (`expose_red`), old questions are answered through it unchanged (`expose_ans`), and with parts of unsettled existence old answer fields are preserved exactly (`fieldA_expose_eq`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Decompose -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Checks -->
### Form.Ops.Checks — executable premise checks for `expose`

The Boolean check `exposeB` of the premise of `expose`, proved sound (`exposeB_sound`), and the
checked operation `exposeC`: an operation whose premise fails is refused, not misapplied.  The
checked forms of the other operations sit with them (`attachC` in `Form.Ops.Attach`, `introB` in
`Form.Ops.Individuate`).

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Checks -->

<!-- BEGIN GENERATED: moduledoc Form.Ops.Alternatives -->
### Form.Ops.Alternatives — exact splitting into alternatives, under a node budget

`alts` resolves whole-level attachments by exact splitting (`alts_exact`); tallies over the alternatives say what they decide; `askAltsCore` is the budgeted procedure, exact where it completes (`askAltsCore_exact`), refusing above its node budget and reporting `unsupported` where splitting cannot help.

Part of the operations on presentations; `Form.Ops` imports all of them.
<!-- END GENERATED: moduledoc Form.Ops.Alternatives -->

<!-- BEGIN GENERATED: moduledoc Form.Witness -->
### Form.Witness — exact answers to Boolean questions over open completion families

#### What this module decides

`Form.Pres.ask` decides one positive route question by two extremal searches, and only on
*resolved* presentations; `viabNoGiven` decides a positive/negative combination only where the
extremal completions happen to witness it.  This module decides **every Boolean combination** of
route and existence atoms — together with free propositional atoms (attribute values, modeled type
membership, slot instances) — over the completion family of **any well-declared presentation**,
exactly, with an explicit finite search bound.  Three constructions do the work.

1. **Exact one-shot preparation** (`resolveAlts`).  Every known connection is realized in a
   completion by a licensed connection between two holders below its endpoints, and every settled
   referent has a leaf owned by a holder below it.  Choosing those holders for every known
   connection and every settled referent that lacks a settled holder gives finitely many
   alternatives whose completion families **cover the presentation's family exactly**
   (`resolveAlts_exact`).  Each alternative is `resolved` (`resolveAlts_resolved`).  No existence
   evidence is invented: an alternative only names which holder realizes what every completion
   already realizes.  The number of alternatives is the product of the choice counts
   (`resolveAlts_length`).
2. **Canonical witnesses** (`canon`).  For a resolved alternative, the bottom completion plus one
   fresh walk per positive atom, following the owners of an actual walk, is itself a completion
   (`canon_completes`) and maps homomorphically into the completion it was read from
   (`canon_hom`).  Positive atoms therefore hold in it by construction, and every atom false in
   the completion it was read from is false in it.  This is the small-model property that extremal
   searches lack (`satLitsR_iff`).
3. **Fixed and free atoms** (`possibleR`).  On a resolved alternative an atom true in the bottom is
   true everywhere and an atom false in the top is false everywhere; only the remaining atoms are
   enumerated.

`sat P φ` decides "some completion and some valuation satisfy `φ`" (`sat_iff`), and `askQ`
returns the three-valued verdict of a polar question with a presupposition, using the core's own
`Cascade.Poss` / `Cascade.Verdict` (`askQ_eq`).  On every well-declared presentation and every
question naming only declared referents the result is a verdict: there is no `unsupported`
branch (`askQ_isSome`).  A question naming an undeclared number is malformed (`none`): an
undeclared number is an anonymous leaf, not something a question can name.  Unlike `ask`,
`askQ` does not presuppose that route endpoints exist: a route atom is false in a completion in
which an endpoint has no leaf, and a question that presupposes existence says so in `pre`.

#### Scope

Atoms are bounded positive-length route questions between declared referents, existence of a
referent, and free Boolean atoms.  The search is exponential in the number of positive structural
atoms and in their bounds; the sizes of the enumerations are stated in `Form.Progress`
(`assignments_length`, `shapeCombos_length`, `shapesOf_route_length_le`, `shapesOf_ex_length_le`,
`ext_length_le`).  No polynomial bound is claimed.
<!-- END GENERATED: moduledoc Form.Witness -->

<!-- BEGIN GENERATED: moduledoc Form.Glue -->
### Form.Glue — assembling partial candidates along a declared interface, and answering the
glued candidate from local summaries of local extremal completions

`Form.Assemble` glues **complete** edge lists.  This module glues **presentations** — partial
candidates with unknown interiors, open or closed boundaries, unsettled existence and
referent-level evidence — and proves the bridge to the complete-graph construction:

* `glue P Q` concatenates the declarations of two pieces.  Nothing is renamed and no identity is
  inferred.  **Identity is the declared interface over one shared numbering**: the pieces' common
  names must be exactly the declared interface `I` (`GlueOK.shared`; a coincident name outside `I`
  is refused by the checker `glueB`).  Independently numbered pieces must therefore be renumbered
  before assembly; a correspondence map with a renaming proved answer-preserving is **not**
  provided.
* **The sealed-interior assembly scope** (`GlueOK`): both pieces well declared; interface
  referents are top-level points, settled and claimed closed in both pieces (justified closure);
  every other holder of each piece lies inside a referent claimed closed in that piece (**sealed,
  independent interiors**); and neither piece declares or observes a connection between two
  interface points.
  Under these premises no admissible connection joins one piece's sealed interior to the other's
  or to the exterior (`lic_glue_blocked`), and within one piece the glued candidate licenses
  exactly what the piece licenses (`lic_glue`).
* `ask_glue` — **the bridge**: for questions between declared settled points of a cut set `C ⊇ I`,
  the glued candidate's exact `ask` answer equals `askSumm` evaluated on four **local** summaries:
  the interface summaries (`Form.summ`) of each piece's top completion (`localTop`) and of each
  piece's part of the bottom completion (`botPart`).  These are exactly the complete-graph pieces
  consumed by `glue_exact`; the summaries are `Form.Assemble`'s.  `askSumm` also runs the
  presentation checks (`presOK`, `knownOK`, `resolved`) on the glued candidate, so the route
  searches are local but the admissibility checks are not.
* **Alternatives are not assembled.**  `ask` (and so `askSumm`) declines with `msgUnresolved` when the
  glued candidate is not resolved — e.g. a whole-level attachment whose sub-parts are unknown.  The
  glued candidate's alternatives are answered exactly by running `askAlts` on the glued presentation
  (`Form.GlueDemo` §6); a local construction of them (alternatives of the glue as pairs of the
  pieces' alternatives, tallied from per-pair summaries) is not proved here and is not provided.
* **Reuse.**  Unchanged local route summaries permit reusing **route work**: stored summaries
  answer the current glued candidate exactly when its current checks are run (`ask_glue_stored`;
  `askSumm` runs them).  A whole stored answer is reused only under a stronger, sufficient
  contract that adds **stable check outcomes** (`presOK && knownOK`, `resolved`) to the assembly,
  cut, endpoint, bound and summary conditions (`ask_glue_reuse`).  Unchanged summaries alone do not
  preserve a stored answer (an observation inside a sealed interior can empty the family,
  `Form.GlueDemo` §7).  The complete-graph theorem `Form.reuse_of_summary` is a separate result
  about edge lists.  The raw bottom part `botPart R base off` depends on the glued `base` (the
  maximum name over both pieces) and on the offset (the first piece's number of known
  connections).  The **sufficient** invalidation rule used here is: recompute a piece's stored
  bottom summary when the glued `base` or its offset changes.  The demo exhibits summaries that are unchanged under such a
  shift; invariance of `summ` under these renumberings is not proved, so the rule is conservative,
  not necessary.

Outside this scope (refused, not approximated): connections from a piece interior to the exterior
or to the other piece's interior, interface referents with interiors or open boundaries, gated or
correlated pieces, identity not declared on the interface, and local assembly of alternatives.
<!-- END GENERATED: moduledoc Form.Glue -->

<!-- BEGIN GENERATED: moduledoc Form.OpenGlue.Extremal -->
### Form.OpenGlue.Extremal — inside route questions decided by extremal excursion summaries

Across a sealed cut (`Form.Pres.Open.Cut`), an inside route question is read off the inside part
and the outside excursion summary of each completion (`Cut.ans_inside_iff`).  Over the family the
outside acts through the pair (interface value, excursion summary) of each admitted outside part
(`Cut.field_inside_route`); an open interface holder makes that set of pairs unbounded.  With **no
evidence beyond the presentation**, two pairs suffice, and each comes from **one** completion:

* `possYes_iff_top` — **yes is possible iff the family is nonempty and the inside part of the top
  completion, with the excursion summary of the top's outside part, has the route**;
* `possNo_iff_bot` — for a structurally sound, resolved presentation, **no is possible iff the inside
  part of the bottom completion, with the excursion summary of the bottom's outside part, lacks the
  route**;
* `top_pair_max` — every compatible pair (inside part of one completion, outside part of another,
  equal interface values) that has the route is dominated by the top pair; no naming discipline is
  needed;
* `bot_pair_min` — every compatible disciplined pair has the route when the bottom pair has it;
* `qVerdict_route`, `qVerdict_extremal` — **end to end**: the declarative verdict over all
  completions (`Form.Pres.qVerdict`) of the inside route question is the extremal reading, with
  *no admissible situation* exactly when the global guard (`presOK`, `knownOK`) fails;
  `inapplicable` never occurs (the route question has no presupposition).

Correlation is kept because each extremal pair is the pair of parts of one completion: the
excursions used come from one outside member (the top's, or the bottom's), never from a union or an
intersection over members (`Cascade.Excursion.Correlated.union_not_exact`,
`Cascade.Excursion.Disjunctive.inter_not_exact`).  The hypotheses are where the extremal members
come from: the presentation itself is the only evidence.

#### Where the hypotheses are needed (countermodels on actual presentations)

* `Alternatives` — **disjunctive evidence destroys the top**: an outside known to be one of two
  scopes, each allowing one of two excursions.  Every completion of either scope answers *no*;
  both scopes are contained in the scope allowing both excursions, whose top answers *yes*
  (`top_destroyed`); the union of the alternatives' top excursions answers *yes* as well
  (`union_answers_yes`) — the presentation instance of `Correlated.union_not_exact`.
* `Unresolved` — **a known connection attached to a closed whole destroys the bottom**: the outside
  knows that the interface point `4` connects to the closed whole `7`, whose parts lead to
  different interface points.  No completion's outside excursion summary is contained in every
  completion's (`no_minimal_member`): there is no bottom.  Both "the route to `2`" and "the route
  to `3`" can fail, yet "the route to `2` or to `3`" is determined *yes* (`determined_yes_or`);
  `Form.Pres.ask` declines (`ask_declines`).
<!-- END GENERATED: moduledoc Form.OpenGlue.Extremal -->

<!-- BEGIN GENERATED: moduledoc Form.OpenGlue.Local -->
### Form.OpenGlue.Local — answering inside route questions from local extremal pieces

The extremal theorem (`Form.OpenGlue.Extremal`) reads the verdict of an inside route question off
two completions, the top and the bottom.  Here that reading is made **executable and local**: each
extremal completion is split at the interface into an inside piece, kept as it is, and an outside
piece, kept only through its bounded **interface summary** (`Form.summ`), and the two are combined
by one summary search (`Form.sRouteB`).

#### Splits and their sealing

A `Split` lists inside holders and interface holders; every other holder is outside.  Nothing is
assumed of it.  Its **sealed side** (`Split.sside`) moves to the interface every inside holder that
is licensed outward — to or from the exterior or an outside holder (`Split.outward`).  The sealed
side is always sealed (`Split.sealed_ext`, `Split.sealed_out`): this is the presentation form of
the enlargement of `Cascade.Excursion.Seal`, decided on the declarations (licensing), not on a
completion.  A sealed cut's side needs no enlargement (`Split.sside_of_cut`).

#### The decomposition for every completion

For **every** completion, the connections touching a sealed-inside leaf and the others are
separated pieces along the interface leaves (`Split.separated`), and a route between endpoints with
no outside leaf is a summary route through the inside connections and the interface summary of the
outside connections (`Split.route_local`, from the general `Form.route_iff_half_summary`).  No
condition on containment is used: the referent-level conditions of a cut
(`Form.Pres.Open.Cut`) are needed for recombination, not for this decomposition (`Straddle`).

#### The procedure

`Split.askLocal` checks the declarations (well declared, endpoints declared and of settled
existence, no endpoint above an outside holder), runs the **global guard** (`presOK`, `knownOK`), and
then answers from

* the top's inside piece `topIn` (built from the inner holders only) and the interface summary of
  the top's outside piece `topOut` (built from the interface and outside holders and the exterior
  hub only), and
* for resolved presentations, the bottom's inside piece and the interface summary of its outside
  piece.

* `askLocal_eq_ask` — **equal to the global procedure** `Form.Pres.ask` when the endpoints are
  declared, of settled existence and have no outside holder below them (`innerB`);
* `askLocal_eq_ask_of_verdict` — it answers only where `ask` answers, with the same outcome: it
  answers no question that `ask` declines;
* `askLocal_sound` — every verdict it returns is the declarative verdict `Form.Pres.qVerdict` of
  the route question;
* `askLocal_answers` — on its class, for resolved presentations, it never declines.

It declines (never answers) a malformed presentation, an undeclared endpoint, an endpoint of
unsettled existence (`askLocal_unsettled`: the route question presupposes its endpoints, and in a
completion without the endpoint the answer is *inapplicable*, not *no*), an endpoint with an outside
holder below it, and — at run time — a presentation that is not resolved when yes is possible (*no*
then needs alternatives: `Form.Pres.Open.Unresolved`).  *No admissible situation* is an answer,
decided by the global guard, never by the local pieces.

#### Reuse of stored outside summaries

`askWith` runs the same procedure with stored outside summaries.  Stored summaries equal as sets
to the current ones give the current answer, with the guard re-run (`askWith_stored`).  The top's
outside summary depends only on the outside scope: two presentations with the same sealed outside
holders and the same licensing among them and the exterior have the same top summary
(`topSumm_agree`, checked by `outsideAgreeB`), whatever their inside declarations and whatever the
exterior hub's name.  The bottom's summary depends on the outside *evidence*, and the guard on
everything: unsafe reuse is exhibited in `Form.OpenGlue.LocalCases`.

#### Cost, counted in licence evaluations

The pieces are read off a **sealing table** (`Split.sealT`): every holder once, with its sealed
side.  Building it evaluates, for each holder declared inside, at most `2 + 2·o` licences (to and from
the exterior and each of the `o` holders declared outside, stopping at the first found), and no
licence for the other holders (`Split.sealTC_snd_le`).  With `d` holders declared inside, `i + f`
inner holders (sealed inside or on the interface after sealing) and bound `ℓ`, the counted twins
carry the licences they evaluate:

* the top's inside piece (`Split.topInC`, equal to `topIn`): at most `d·(2 + 2o) + (i + f)²`
  (`Split.topInC_snd_le`), and never more than the global top's `(n + 1)²` for `n` holders, less
  `(o + 1)²` (`Split.topInC_snd_le_top`);
* the top's outside piece (`Split.topOutC`, equal to `topOut`): at most `d·(2 + 2o) + (f + o + 1)²`
  (`Split.topOutC_snd_le`).

The sealing term is linear in `o` for each inside holder: deciding which inside holders are sealed
reads the licences between the inside and the outside, so the inside piece is not independent of
the outside's size.  The outside summary has at most `f² · ℓ` entries (`Form.summ_length_le`) and is
all the inside search reads of the outside.  Not counted: the bottom's pieces (filtered from the
bottom's connections, evaluating the sealed side of each end), the summary searches, and the guard
(`presOK`, `knownOK`) and `resolved`, which are evaluated on the whole presentation as checks per
referent and per known connection, not route searches.  The route's top summary generates the top's
excursion summary of `Form.OpenGlue.Extremal` (`Split.topSumm_exc`).
<!-- END GENERATED: moduledoc Form.OpenGlue.Local -->

<!-- BEGIN GENERATED: moduledoc Form.Public -->
### Form.Public — the two searches of `Form.Pres.ask`, executed through the public procedure

`Form.Pres.ask` decides possible answers by one search on the top completion and one on the
bottom completion.  Here each search is executed **through the allowance-bounded public entry
`Combined.Public.publicT`**, using the completion-organization adapter of `Cascade.Standin.HandoffExec`: the
top and bottom completions are themselves admissible complete situations of the presentation
(`top_completes`, `bot_completes`), and each is submitted as the hypothetical organization *of
that completion*, never as an edit of a physical organization.

* **Dense universe**: the completion organization is built over the names the searched graph
  actually uses (`Form.usedL`), relabelled by position (`relE`, `relL`; route-exact,
  `route_relabel`).  Its size is at most `2|E| + |S| + |T|` whatever the numerical labels
  (`usedL_length_le`), not the largest label plus one.
* **Pairs without a product list**: sources and targets are visited by nested loops
  (`anyPairs`), stopping at the first `yes` or public refusal.
* **Resource contract (scoped allowances + aggregate account)**: each public call receives the
  per-call allowance `B`; nothing here is a whole-call allowance.  The result carries an account
  (`PubAcct`): the dense universe size, the number of **actual** public calls (a pair whose side
  graph is empty or whose bound is `0` is answered `no` without a call and is not counted), and
  the **sum of their counted public work**.  `B` is **not a hard cap**: a call's
  own contract (`publicT_work_le`) is `max B (prefixBound …)`, because the public procedure always
  completes its prefix.  The aggregate statement is `pubRoute_work_le`: total work `≤ calls · W`
  for any common bound `W` on the per-call contracts, with `calls ≤ |S| · |T|`
  (`pubRoute_calls_le`), hence total work `≤ |S| · |T| · max B (prefixBound …)`.  Presentation
  checks, extremal construction and relabelling run outside the counted public calls (they are
  polynomial in the presentation and are not instrumented in model P, `Combined.CostP`).
* **Scope of the routing**: only `ask` is routed through the public procedure.  The exact
  alternatives search `askAlts` and the assembled summary route `askSumm` are **not** routed
  through it.
* `askPublic_verdict` — every verdict of the public execution is the verdict of `ask`.  Public
  refusals (resource, outside the direct class) are passed through as refusals, never as verdicts.
<!-- END GENERATED: moduledoc Form.Public -->


## 6.3 Paths, converses, assembly and handoffs

**How an operation entry reads.**  *Carrier* — the types the operation acts on.  *Relationship* — what it
does, stated against its counterpart (inverse, converse, dual, adjoint) when there is one.  *Standing* —
*proved* (a kernel-checked theorem); *refuted* (a countermodel shows the statement fails); *conditional*
(proved under the stated premises, refuted without them); *not provided* (the counterpart would be
meaningful but no operation is defined); *by inspection of the definition*.  *Premises* — what the proof
needs and whether a procedure checks it.  *Preserved / Lost* — what can and cannot be recovered.
*Consequence* — what a user of the operation must do because of the above.  *Lean* — the declarations;
*(countermodel)* marks a refutation.

### fwdSet / backSet (list closures)

* **Carrier:** fwdSet, backSet : (n : Nat) → List GEdge → List (Fin n) → Nat → List (Fin n)
* **Relationship:** backSet n es T k = fwdSet n (es.map GEdge.rev) T k for every k (list equality), and symmetrically; reversal is an involution (map_rev_rev).
* **Standing:** proved
* **Preserved:** the whole edge list (reversal is a bijection on edge lists)
* **Lost:** nothing by the duality; but neither closure is invertible: fwdSet 2 [] [0] 1 = fwdSet 2 [0→… 1→0] [0] 1 with different edge lists
* **Consequence:** One closure procedure serves both cone tests, as a theorem. A dual is not an inverse (fwdSet_not_injective).
* **Lean:** `Cascade.Reversal.backSet_eq_fwdSet_rev`, `Cascade.Reversal.fwdSet_eq_backSet_rev`, `Cascade.Reversal.fwdSet_not_injective` (countermodel), `Reduce.mem_fwdSet`, `Reduce.mem_backSet`

### fwdBM / backBM (counted bitmap closures)

* **Carrier:** fwdBM, backBM : (n : Nat) → List GEdge → Nat → BM → Costed BM
* **Relationship:** backBM n es k T = fwdBM n (es.map GEdge.rev) k T as Costed values: same bitmap and same counted work; closureC commutes with mapping the edge list (closureC_map).
* **Standing:** proved
* **Preserved:** bitmap and counter
* **Lost:** nothing
* **Consequence:** Cost statements proved for one direction transfer literally to the other; no separate backward cost analysis is needed.
* **Lean:** `Cascade.Reversal.foldlC_map`, `Cascade.Reversal.stepC_map`, `Cascade.Reversal.accStep_map`, `Cascade.Reversal.closureC_map`, `Cascade.Reversal.backBM_eq_fwdBM_rev`, `Cascade.Reversal.fwdBM_eq_backBM_rev`

### cone C(S,T) / C(T,S) on reversed edges

* **Carrier:** cone : (n : Nat) → List GEdge → List (Fin n) → List (Fin n) → Nat → List GEdge; coneBMC : … → Costed (List GEdge)
* **Relationship:** (cone n es S T ℓ).map rev = cone n (es.map rev) T S ℓ; coneBMC n (es.map rev) T S ℓ = ⟨(coneBMC n es S T ℓ).val.map rev, same work⟩. Companion of Combined.tcone_rev for T.
* **Standing:** proved
* **Preserved:** retained-edge list up to reversal; counted work identical
* **Lost:** the duality relates two questions; it recovers no discarded edge (C is not idempotent)
* **Consequence:** Both cone rules (C and T) commute with reversal; a converse route question can reuse the reduction of the forward question by reversing the retained edges, at no new cost analysis.
* **Lean:** `Cascade.Reversal.cone_rev`, `Cascade.Reversal.filterC_map`, `Cascade.Reversal.coneBMC_rev`, `Combined.tcone_rev`, `Combined.cone_not_idem_chain4` (countermodel)

### LinkQ(S,T,es) / LinkQ(T,S,rev es); symmetry; physical bidirectionality

* **Carrier:** LinkQ : World → (n ℓ : Nat) → List (Fin n) → List (Fin n) → List GEdge → Prop
* **Relationship:** LinkQ W n ℓ T S (es.map rev) ↔ LinkQ W n ℓ S T es in every interpretation (gwalk_rev). Symmetry (swapping S,T without reversing edges) is false: one edge 0→1, bound 1.
* **Standing:** proved (converse); refuted (symmetry)
* **Consequence:** Reversing a relation is mathematically available; it is not a warrant that the physical relation runs both ways (physical bidirectionality remains a domain-supplied applicability datum).
* **Lean:** `Cascade.Reversal.gwalk_snoc`, `Cascade.Reversal.gwalk_rev`, `Cascade.Reversal.gwalk_rev_iff`, `Cascade.Reversal.linkQ_rev`, `Cascade.Reversal.linkQ_not_symmetric` (countermodel)

### link supply / transposed link supply (request level)

* **Carrier:** LinkSem : List GEdge → Nat → Descent → Input → World → Nat → Nat → Prop; Supply.problems : Input → Nat → Supply → List PNeed
* **Relationship:** LinkSem (edges.map rev) ℓ dm I W y x ↔ LinkSem edges ℓ dm I W x y (both descent rules are symmetric: edgesOf_rev). But the transposed supply is refused by admission when the organization edge is one-way (edgeNotInOrg 7 2 0).
* **Standing:** proved (semantic converse); refuted (as an admissible supply)
* **Premises:** none for the meaning; admission requires every supplied edge to be an organization edge (directed)
* **Consequence:** The converse of a supplied link is NOT a new supply; it is the same slot with its two arguments swapped. A "supply-transpose" operation would be semantically right and administratively refused. No converse supply needs building.
* **Lean:** `Cascade.Reversal.edgesOf_rev`, `Cascade.Reversal.linkSem_rev`, `Cascade.Reversal.transpose_refused` (countermodel)

### EdgeOp.seq / (no inverse field)

* **Carrier:** EdgeOp
* **Relationship:** seq composes per-world preservation; the interface has no inverse, restoration or cost field; the candidate region is not an EdgeOp.
* **Standing:** by inspection of the definition, not a theorem
* **Consequence:** Restoration data (for replacement, acceptance, retraction and settling) live outside EdgeOp, in the change record.
* **Lean:** `Ops.EdgeOp` (by inspection of the definition), `Ops.EdgeOp.seq` (by inspection of the definition)


## 6.4 Compositions over stand-ins, alternatives and summaries

### Stand-in normalize → interval → two searches (`askUngated`)

* **Stages:** Cascade.Standin.hiN → Cascade.Standin.loOK → Cascade.Standin.edges_family → Cascade.Standin.yesW → Cascade.Standin.noW → Cascade.Standin.askUngated
* **Preconditions:** facts consistent (loOK) — rechecked by yesW/noW at every call; failure gives noAdmissible; question names ports or named slots only — checked by askUngated (nameable); endpoints known present — checked by askUngated (endpointsPresent); gate-free edges — checked by askUngated (ungated); number of alternatives ≤ budget — checked by askUngated (refused); ports ⊆ presentLo; edges inside the universe — not checked
* **Fixed:** Question (S, T, ℓ; gate-free `ULinkQ`) and the declared stand-ins; no intentional change.
* **Preserved:** answer set: exact possible yes/no over the union's family, with realized witness completions; never inconclusive
* **Reuse:** hiN and the two route bits serve any later question with the same (S, T, ℓ) and the same declarations.
* **Invalidated by:** any change to known/possible/excluded/presentLo/maybe or to (S, T, ℓ); adding an alternative
* **Cost:** Not counted. Per alternative: one filter of known ++ possible against upSlots/excluded, plus two `tcone` evaluations (on hiN and on known). `tconeC` is counted separately (`Combined.tconeC_work_le_n`); `routeB` uses the uncounted `tcone`. Refusal only on the number of alternatives.
* **Lean:** `Cascade.Standin.askUngated_determined`, `Cascade.Standin.askUngated_under`, `Cascade.Standin.askUngated_noAdmissible`, `Cascade.Standin.askUngated_cases`, `Cascade.Standin.askUngated_field_under`

### Split → askUngated

* **Stages:** Cascade.Standin.supplyPresent → Cascade.Standin.supplyAbsent → Cascade.Standin.Refine.split_union → Cascade.Standin.askUngated
* **Preconditions:** e ∈ known ∨ e ∈ possible — premise of split_family; supplied by the caller (there is no split operation, only the theorem)
* **Fixed:** Question and family; only the representation changes.
* **Preserved:** representation of the same family: ΓU [p⁺, p⁻] = Γ p; answer field unchanged; askUngated on the split answers the original exactly
* **Reuse:** merging restores the family exactly (`split_merge`)
* **Invalidated by:** a supply on a branch turns the split into evidence
* **Cost:** Alternatives double per split; askU's budget counts alternatives.
* **Lean:** `Cascade.Standin.Refine.split_family`, `Cascade.Standin.Refine.split_field`, `Cascade.Standin.Refine.split_union`, `Cascade.Family.split_merge`, `Cascade.Family.split_field`

### Supply sequences on a stand-in (evidence)

* **Stages:** Cascade.Standin.supplyAbsent → Cascade.Standin.supplyPresent → Cascade.Standin.relevant → Cascade.Standin.Refine.decisive
* **Preconditions:** supplyPresent e: e ∈ known ∪ possible — not checked (otherwise the supply is a revision)
* **Fixed:** Question fixed; the family is restricted (an intentional evidence change).
* **Preserved:** Family level: restriction. Commutative and idempotent (absent–absent proved; mixed orders via restrict_comm, not stated). The answer field can only shrink; a determined answer survives unless the family empties.
* **Reuse:** The relevance filter may be reused after any supply as a sound superset. Decisiveness is not reusable. Relevance does not transfer to unions.
* **Invalidated by:** a revision (widening): the relevant set can grow
* **Cost:** Recomputing relevance is one `tcone` on hiN; the decisive test is two `routeB` per candidate edge (uncounted).
* **Lean:** `Cascade.Standin.Refine.supplyAbsent_comm`, `Cascade.Standin.Refine.supplyAbsent_idem`, `Cascade.Family.restrict_comm`, `Cascade.Family.restrict_field_sub`, `Cascade.Family.restrict_determined`, `Cascade.Standin.Refine.relevant_supplyAbsent_sub`, `Cascade.Standin.Refine.relevant_supplyPresent_sub`, `Cascade.Examples.Standin.decisive_not_stable`

### Investigation loop (ask → nextSupply → observe)*

* **Stages:** Cascade.Standin.ask → Cascade.Standin.Refine.askable → Cascade.Standin.Refine.nextSupply → Cascade.Standin.Refine.observe → Cascade.Standin.Refine.investigate
* **Preconditions:** obs agrees with an actual completion — premise of investigate_sound; requested supplies are evidence (in known ∪ possible) — proved (nextSupply_mem); fuel — caller; no progress or fuel theorem
* **Fixed:** Question fixed; the stand-in is restricted by observations from a source asked only about identifiable edges.
* **Preserved:** verdict: a determined result is the observed completion's answer (`investigate_sound`). Otherwise the loop stops underdetermined, with the anonymous slots to individuate (`individuationNeeds`). 
* **Reuse:** relevance superset reusable; decisiveness recomputed each round
* **Invalidated by:** an observation inconsistent with the declarations (noAdmissible)
* **Cost:** ≤ fuel rounds. Each round: ask (two routeB), relevant (one tcone), decisive tests (two routeB per relevant edge).
* **Lean:** `Cascade.Standin.Refine.investigate_sound`, `Cascade.Standin.Refine.nextSupply_mem`, `Cascade.Standin.Refine.relevant_nil_not_under`

### Stand-in → request-level LinkSem handoff (`Cascade.Standin.Handoff`)

* **Stages:** Cascade.Standin.hiN → Cascade.Standin.Handoff.standin_linkSem_possYes → Cascade.Standin.Handoff.standin_linkSem_possNo → Prep.Supply.problems
* **Preconditions:** loOK — checked; otherwise empty family (standin_inconsistent); structure/world independence — assumed; correlations need askUngated or a joint family; public admission of the two fixed supplies — NOT satisfied in general: edgeNotInOrg for new topology, vacuousLink for known = []; the handoff is semantic only
* **Fixed:** Input I (organization fixed), ℓ, descent, x, y. The supplied edges are uncertain.
* **Preserved:** semantic only: possible yes/no of LinkSem over (completion, admissible world) pairs equals that of two fixed supplies. Not preserved: presentLo/maybe (slots stay organization blobs).
* **Reuse:** none beyond the two fixed supplies
* **Invalidated by:** any change to known/possible/excluded or to I
* **Cost:** two public runs under their own resource contracts, when admitted
* **Lean:** `Cascade.Standin.Handoff.standin_linkSem_possYes`, `Cascade.Standin.Handoff.standin_linkSem_possNo`, `Cascade.Standin.Handoff.standin_inconsistent`

### Listed organizations → `Cascade.Reference.run` (`Cascade.Alternatives.runF`)

* **Stages:** Cascade.Alternatives.blobsIn → Cascade.Alternatives.withOrg → Cascade.Reference.run → Cascade.Alternatives.combine → Cascade.Alternatives.runF
* **Preconditions:** checkWF/checkQ per alternative — premise of runF_eq; checked inside each core run (a failure is that alternative's refusal); question, laws and constraints name only ports — checked by runF (blobsIn); every alternative contains the k declared ports — checked by runF (malformed otherwise); k is declared with the call; unbudgeted — runF_eq holds at budget none
* **Fixed:** Base input (descriptions, candidates, reports, constraints, laws) and question; the organization ranges over the listed family.
* **Preserved:** verdict = semanticAnswerF (exact join of per-alternative possibility sets; core verdicts lossless)
* **Reuse:** Per-alternative verdicts are reusable while that alternative and the base input are unchanged. Organization-free questions need no alternatives (`orgFree_family`).
* **Invalidated by:** adding or removing an alternative; any base-input change. Refusals combine with a fixed precedence (unsupported, then exhausted), independent of list order.
* **Cost:** Sum of per-alternative core runs. The budget is per alternative, so total work is bounded only by the sum.
* **Lean:** `Cascade.Alternatives.runF_eq`, `Cascade.Alternatives.combine_verdicts`, `Cascade.Alternatives.foldr_semantic`, `Cascade.Alternatives.field_bridge`, `Cascade.Alternatives.toPoss_ofPoss`, `Cascade.Alternatives.orgFree_family`, `Cascade.Examples.Alternatives.motor_undecomposed`

### Evidence acceptance → retraction (general core)

* **Stages:** Inquiry.cond → Inquiry.addReport → Inquiry.retractSource
* **Preconditions:** fresh source for exact undo — caller (no check)
* **Fixed:** Question; the admissible family changes intentionally.
* **Preserved:** Acceptance restricts and determined answers persist. Retraction undoes a report acceptance exactly for a fresh source.
* **Reuse:** record-level inverses (uncond_cond, unretract_retract); acceptance commutes with candidate addition
* **Invalidated by:** non-fresh source: retraction reopens verdicts determined before; the accepted family does not determine the family before acceptance
* **Cost:** not counted
* **Lean:** `Inquiry.determined_persists`, `Inquiry.retract_addReport_fresh_answer`, `Inquiry.retract_addReport_not_inverse` (countermodel), `Inquiry.accept_forgets` (countermodel), `Inquiry.uncond_cond`, `Inquiry.cond_addCandidate_comm`

### Unknown-interior summary → threshold answers

* **Stages:** Cascade.Standin.Summary.summarize → Cascade.Standin.Summary.entry → Cascade.Standin.Summary.summary_exact
* **Preconditions:** loOK and gate-free — checked by summarize (empty summary otherwise); entry itself unguarded; ℓ ≤ ℓmax — premise
* **Fixed:** Stand-in, port pair, gate-free questions with ℓ ≤ ℓmax.
* **Preserved:** possible yes/no for single-pair questions
* **Reuse:** thresholds serve every ℓ ≤ ℓmax
* **Invalidated by:** any supply or revision (for example, an upper threshold moves from 2 to 3); ℓ > ℓmax
* **Cost:** uncounted; up to ℓmax+1 routeB per pair and threshold
* **Lean:** `Cascade.Standin.Summary.summary_exact`

### Gluing stand-ins over shared ports

* **Stages:** Cascade.Standin.glue_interval → Cascade.Standin.askUngated
* **Preconditions:** each side's exclusions already in its hiN; no cross-side correlation — stated in the doc, not as a theorem premise; not checked (there is no glue operation, only the theorem)
* **Fixed:** Question over the composite.
* **Preserved:** representation: the union of an interval-1 and an interval-2 completion ranges exactly over the interval of the unions (list identity)
* **Reuse:** per-part intervals
* **Invalidated by:** overlapping declarations (one part's exclusion is lost)
* **Cost:** not counted
* **Lean:** `Cascade.Standin.glue_interval`


## 6.5 Exposition: declared families, stand-ins, open presentations, converses and composition

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### Declared families, stand-ins and counterparts

#### Answer fields over a declared family

For a declared family Γ of completions and a question *q* with any answer type, the *answer field* is the image `Cascade.Answer.Field Γ q`, empty iff Γ is (`Cascade.Answer.Field.eq_empty_iff`). *Determined a* requires a nonempty family on which every member answers *a* (`Cascade.Answer.Field.Determined`); *underdetermined* requires two realized members with different answers (`Cascade.Answer.Field.Underdetermined`); exactly one case holds (`Cascade.Answer.Field.trichotomy`, `Cascade.Answer.Field.determined_not_underdetermined`).

**Operations.** Restricting by evidence shrinks the field (`Cascade.Family.restrict_field_sub`) and is not injective, so retraction needs the pre-evidence family (`Cascade.Family.restrict_not_injective`). Split then merge returns the family (`Cascade.Family.split_merge`). Materializing one completion gives a member of the field, not the field (`Cascade.Family.materialize_not_exact`). Conservative expansion `Cascade.Family.expand` preserves every field if every completion has an expansion (`Cascade.Family.expand_field`); that coverage is equivalent to preserving all questions at once (`Cascade.Family.expand_all_questions_iff`) but not necessary for one fixed question (`Cascade.Family.expand_fixed_not_necessary`), and without it a completion silently disappears (`Cascade.Family.expand_needs_premise`).

**Joint answers are not products.** The field of a pair of questions lies inside the product of the fields (`Cascade.Family.pair_field_sub`), strictly in general (`Cascade.Family.pair_field_strict`), with equality for product families (`Cascade.Family.pair_field_product`).

**Two searches.** For families of edge sets, hull and concretization form a Galois connection (`Cascade.Family.hull_gc`). Searching only the family's intersection and union decides every monotone question exactly *for all such questions at once* iff the family contains both (`Cascade.Family.twoSearch_exact_iff`); intervals do (`Cascade.Family.interval_exact`). The hull of a correlated family is sound but not complete: a monotone question can hold on the union while failing on every member (`Cascade.Family.hull_not_complete`).

#### Route stand-ins and refinement

A route stand-in `Cascade.Standin n` declares, over a finite slot universe (a scope restriction), slots known present and slots possibly present; *ports* and *named* slots that questions may mention (all others are anonymous, with no identity across completions); and known, possible and excluded edges. The edge projection of its family is the interval from the known to the normalized possible edges when the declarations are consistent, and empty otherwise (`Cascade.Standin.edges_family`, `Cascade.Standin.family_empty_iff`): inconsistency yields `noAdmissible`, never a vacuous *yes*.

For gate-free route questions of positive length at most ℓ, *yes* is possible iff the route holds on the upper graph, *no* iff it fails on the lower graph (`Cascade.Standin.possYes_iff`, `Cascade.Standin.possNo_iff`). `Cascade.Standin.askUngated` answers finite unions of stand-ins exactly and is never `inconclusive`: `determined`, `underdetermined` with two realized completions, `noAdmissible` (`Cascade.Standin.askUngated_cases`, `Cascade.Standin.askUngated_determined`, `Cascade.Standin.askUngated_under`, `Cascade.Standin.askUngated_noAdmissible`). Its refusals are distinct: `unsupported` (an anonymous slot named, an endpoint not known present, a gated stand-in) and `refused` (budget). The interval hull of a union is sound (`Cascade.Standin.askHull_sound`) and may be `inconclusive`. A possible *yes* is realized with at most ℓ unknown edges (`Cascade.Standin.witness_small`).

**Endpoints of unsettled existence, and gated edges.** The route question presupposes that its named endpoints exist. In a completion where some named endpoint is absent its answer is `inapplicable`; where they are all present it is *yes* or *no* by the walk whose gates hold in the world at hand (`Cascade.Standin.answerAt`). A member of the family is a completion together with a world: without a world input the worlds are unconstrained and only ungated edges carry a meaning; with one, the worlds of each alternative are the admissible worlds of the input that satisfy the alternative's condition (`Cascade.Standin.Worlds`, `Cascade.Standin.unionFamily`), so a union of alternatives expresses a correlation between an unknown edge and a gate exactly. For one alternative each answer is possible iff it is realized by a named completion — the top `(upSlots, hiN)` for *yes*, the middle `(upSlots, known)` for *no*, the bottom `(minSlots, known)` for `inapplicable`, where `minSlots` are the slots known present or touched by a known edge — with some world of the alternative (`Cascade.Standin.presenceYes_iff`, `Cascade.Standin.presenceNo_iff`, `Cascade.Standin.presenceInap_iff`); the three completions are members of the family (`Cascade.Standin.top_mem`, `Cascade.Standin.mid_mem`, `Cascade.Standin.bot_mem`), so the correlation between member presence and edge presence inside a stand-in is kept, not multiplied out. The world part of each search is the possible *yes* or *no* of a polar question over the world input built from the gated walk formula (`Cascade.Standin.worldYes_iff`, `Cascade.Standin.worldNo_iff`). This reduction needs structure and gates to be independent **within** an alternative: a family in which an edge is present exactly in the worlds whose gate closes it has a gated route on its top graph in one of its worlds and none in any member (`Cascade.Standin.interval_needs_independence`). `Cascade.Standin.askUnion` decides each alternative by these searches — the world part by the relevance closure, under a state allowance — and joins the alternatives; an answered result records exactly the possible answers of the union, each with a realized witness completion (`Cascade.Standin.askUnion_answered`, `Cascade.Standin.witnessesOf_spec`, `Cascade.Standin.unionWitnesses_spec`). A question with gated edges and no world input is refused as unsupplied before any search (`Cascade.Standin.askUnion_answered_supplied`, `Cascade.Standin.askUnion_supplied`). When the endpoints are known present and the edges ungated, no member answers `inapplicable` and the answer is the gate-free route of `Cascade.Standin.askUngated` (`Cascade.Standin.answerAt_restrict`).

**Refinement.** In this part, *supplying* an edge as present or absent (`Cascade.Standin.supplyPresent`, `Cascade.Standin.supplyAbsent`) is **evidence** about which completions remain, not a supplied *meaning* in the sense of `technical/05_requests_reduction_public.md`. An unknown edge outside the combined cone T of the upper graph never changes the answer (`Cascade.Standin.irrelevant_supplyAbsent_field`); one observation settles the field exactly per direction (`Cascade.Standin.Refine.present_supply_settles_iff`, `Cascade.Standin.Refine.absent_supply_settles_iff`); decisiveness is not stable under further evidence (`Cascade.Examples.Standin.decisive_not_stable`). Establishing that a hidden slot is absent can turn underdetermined into determined *no* (`Cascade.Examples.Standin.Presence.presence_changes_answer`). The loop `Cascade.Standin.Refine.investigate` asks only about identifiable edges in the known and possible lists, so it never revises (`Cascade.Standin.Refine.nextSupply_mem`), and it is sound: with observations of an actual completion, a determined result is that completion's answer (`Cascade.Standin.Refine.investigate_sound`). There is no progress theorem; when only edges to anonymous slots remain relevant the loop stops and reports that individuation is needed.

**Worked example (`Cascade.Examples.Standin`).** A breaker *B* feeds a box *J1*; a receptacle *R* is fed somehow; slots 3 and 4 are possible anonymous junctions, slot 5 is declared absent. "Is *R* fed from *B* within three segments?" is underdetermined. A tracer showing no direct *J1* → *R* run leaves three segments underdetermined and makes two segments determined *no*: hidden length matters. Showing *J1* → 3 → *R* gives *yes*; showing slots 3 and 4 do not exist gives *no*. Naming slot 3 is `unsupported`; contradictory declarations give `noAdmissible`; two alternatives under a budget of one are `refused`. For two correlated alternatives in neither of which *R* is fed, the union answers determined *no* while the hull, joining edges of different alternatives, is `inconclusive` (`Cascade.Examples.Standin.hull_inconclusive_example`).

#### Summaries, listed organizations and views

`Cascade.Standin.Summary.summarize` records per pair of ports, up to a horizon ℓmax, the least bound at which *yes* becomes possible and the least at which it becomes certain; every gate-free port-to-port question with ℓ ≤ ℓmax is read off them (`Cascade.Standin.Summary.summary_exact`). A threshold is a walk length, not adjacency. The unguarded summary can give thresholds for a port that may not exist (`Cascade.Standin.Summary.summarize_unguarded_example`); the guarded one agrees with `ask` on every pair and bound (`Cascade.Standin.Summary.summarizeG_ask`). The horizon is the caller's to store; reading beyond it is outside the theorem.

When the uncertainty is *which* of finitely many organizations holds, `Cascade.Alternatives` keeps one base input and a listed family, with identity across alternatives declared. If the question, laws and constraints mention only the first *k* blobs, every alternative has them, and each passes the core's checks, running `Cascade.Reference.run` on each alternative and joining the results gives the family's semantic answer (`Cascade.Alternatives.runF_eq`). A question that never consults the organization, over organization-free constraints and laws, has the same answer under every organization (`Cascade.Alternatives.semanticAnswer_orgIndep`); an undecomposed motor needs no decomposition for it (`Cascade.Examples.Alternatives.motor_undecomposed`).

Forgetting slot presence is a sufficient view for route questions of a given family (`Cascade.Standin.Abstraction.presence_view_sufficient`) but loses member counts irrecoverably (`Cascade.Standin.Abstraction.presence_view_loses_count`).

#### Handoff to the admitted public route

Over a stand-in's family, the link relation's possible answers reduce to two fixed edge lists, upper for *yes* and known for *no* (`Cascade.Standin.Handoff.standin_linkSem_possYes`, `Cascade.Standin.Handoff.standin_linkSem_possNo`). Admission would refuse these lists as edits of a physical organization, so each extremal completion is submitted as the **hypothetical organization of that completion** (slots as atomic blobs, edges exactly that list), which preparation admits when the list is nonempty, in range and ungated (`Cascade.Standin.HandoffExec.compl_admitted`); both completions are members of the family (`Cascade.Standin.HandoffExec.top_mem`, `Cascade.Standin.HandoffExec.bottom_mem`). An empty list or ℓ = 0 is a semantic *no*, decided without submission. Every answer of `Cascade.Standin.HandoffExec.handoffAsk` is the class of `ask`'s outcome (`Cascade.Standin.HandoffExec.handoffAsk_exact`), and the refusals coincide (`Cascade.Standin.HandoffExec.handoffAsk_unsupported`, `Cascade.Standin.HandoffExec.handoffAsk_noAdmissible`). Gated stand-ins stay at the semantic reduction.

#### Converses, inverses and restoration

A logical converse, a relational converse, a function inverse, a restoration from kept data and a checker's completeness are different claims, and each is stated next to the operation it qualifies: reversal (`Cascade.Reversal`), supply revision (`Prep.CatalogueRevision`), the descent order (`Prep.DescentOrder`), evidence acceptance and retraction (`Inquiry.Evidence`), regions (`Ops.Region`) and settlement (`Reduce.Settlement`).

- **Duality.** Backward reachability is forward reachability on reversed edges, also as counted bitmap closures at identical work (`Cascade.Reversal.backSet_eq_fwdSet_rev`, `Cascade.Reversal.backBM_eq_fwdBM_rev`); the route relation has the relational converse `Cascade.Reversal.linkQ_rev`. It is not symmetric (`Cascade.Reversal.linkQ_not_symmetric`), forward closure has no inverse (`Cascade.Reversal.fwdSet_not_injective`), and a transposed link supply is refused (`Cascade.Reversal.transpose_refused`): converse questions swap arguments (`Cascade.Reversal.linkSem_rev`).
- **Supplies.** Withdrawing a name preserves every request prepared without it (`Prep.Catalogue.prepare_survives_withdraw`) and undoes a fresh introduction (`Prep.Catalogue.withdraw_introduce_fresh`). Replacement forgets the displaced entry at the lookup projection (`Prep.Catalogue.replace_forgets`), the recorded entry restores it (`Prep.Catalogue.restore_replace`), and the full result keeps the given catalogue as its tail (`Prep.Catalogue.replace_tail`).
- **Evidence.** Dropping the last accepted constraint restores the input record (`Inquiry.uncond_cond`), but accepting forgets which interpretations it removed (`Inquiry.accept_forgets`). Retracting a source undoes an added report exactly when the source had no other report (`Inquiry.retract_addReport_fresh`), not in general (`Inquiry.retract_addReport_not_inverse`).
- **Future behavior.** Different supplied transition contracts give different futures for one present family (`Cascade.Family.Fitting.future_needs_contract`); present answers survive if every completion has a successor (`Cascade.Family.Fitting.present_preserved`).

### Open partial presentations

#### Presentations, completions and licensing

A presentation `Form.Pres` records only what is declared: **referents** (every other number is an undeclared, anonymous leaf); **containment**; **open interiors** (an open referent may own undeclared leaves; a non-open referent is a *point* if it has no parts and a *closed whole* otherwise; open referents and points are the **holders**, which own leaves directly, `Form.Pres.isHolder`); **closed boundaries** (omission means open); **unsettled existence**; and referent-level connections in three lists with two roles. `possible` is the declared **scope**: which closed boundaries may be crossed. `known` and `excluded` are **evidence** with different quantifiers: known (*x*, *y*) says that *some* leaf of *x* connects to *some* leaf of *y*; excluded (*x*, *y*) says that *no* leaf of *x* connects to *any* leaf of *y*. A known whole-level connection is never attached to every part, and evidence grants no permission. A completion `Form.Comp` is a complete leaf graph with an ownership map; `Form.Pres.Completes` is admissibility, with any finite number of undeclared leaves and no fixed universe.

A connection between owners is **licensed** iff no exclusion covers it and every closed boundary it crosses is crossed under a `possible` declaration that separates that boundary (`Form.Pres.lic_iff`); licensing is monotone in scope (`Form.Pres.lic_mono`). Hence `possible` restricts only crossings of closed boundaries; closing a point's boundary does not settle a self-connection (only an exclusion does); and nothing authorizes crossing a closed boundary to an undeclared exterior leaf (all checked in `Form.ContractChecks`). `Form.LicensingCases` separates this rule from a coarser one under which an observation grants permission and an open whole licenses crossing its parts' closed boundaries.

#### The homomorphism sandwich

Homomorphisms carry walks to walks of equal length (`Form.Walk.map`), and `Form.routeB` decides bounded routes (`Form.routeB_iff`). Every completion maps into the **top** (one leaf per holder, one exterior hub, all licensed connections), itself a completion when the presentation is consistent (`Form.Pres.top_completes`). When every known connection is resolved to holders, the **bottom** (non-point holders exploded into attachment leaves, known connections only) is a completion mapping into every completion (`Form.Pres.bot_completes`, `Form.Pres.bot_ans`). So *yes* is possible iff the route holds in the top (`Form.Pres.possYes_iff`) and, for sound resolved presentations, *no* is possible iff it fails in the bottom (`Form.Pres.possNo_iff`); unrealizable known connections are named (`Form.Pres.knownOK_iff_unrealized`). Nothing is enumerated. It is the homomorphism analogue of this chapter's interval criterion for inclusion; neither is derived from the other. `Form.Pres.ask` returns `determined`, `underdetermined` or `noAdmissible` exactly (`Form.Pres.ask_determined`, `Form.Pres.ask_underdetermined`, `Form.Pres.ask_noAdmissible`) and is never `unsupported` on a well-declared, sound, resolved presentation with declared settled endpoints (`Form.Pres.ask_supported`); malformed declarations are declined, never read as contradictory evidence.

**The unresolved-existence limit.** Resolution of a presentation has two parts: known connections are attached to holders known to exist, and every settled referent has a settled holder below it. In `Form.ContractChecks.Pd`, a settled closed whole has two parts of unsettled existence, beside a settled point 2. "Does 2 reach itself in one connection?" is `unsupported` for `ask` and for the alternatives procedure at every fuel and positive budget (`Form.ContractChecks.Pd_unsupported_all`, from `Form.Pres.askAlts_noSplit_unsupported`); budget zero is the separate resource refusal. The family is nonempty, so this is not `noAdmissible`, and the limit belongs to these routines: `technical/07_typed_and_joint.md` returns the exact verdict.

#### Operations, requirements and viability

| operation | kind | contract |
|---|---|---|
| `observePresent`, `observeAbsent`, `establish`, `attach` | evidence | exact intersection (`Form.Pres.observePresent_iff`, `Form.Pres.observeAbsent_iff`, `Form.Pres.establish_iff`, `Form.Pres.attach_iff`) |
| `normalize` | record entailed existence | family unchanged (`Form.Pres.normalize_iff`) |
| `declarePossible`, `openBnd` / `withdrawPossible`, `closeB` | scope | widen (`Form.Pres.declarePossible_sup`, `Form.Pres.openBnd_sup`) / narrow (`Form.Pres.withdrawPossible_sub`, `Form.Pres.closeB_sub`) |
| `expose` | decompose a whole into declared parts | reduct sound, answers transported, field unchanged for parts of unsettled existence (`Form.Pres.expose_red`, `Form.Pres.expose_ans`, `Form.Pres.fieldA_expose_eq`) |

Evidence needing an unauthorized crossing empties the family (`noAdmissible`), never enlarges it. A known connection to a closed whole splits into one exact alternative per part (`Form.Pres.attach_split`, `Form.Pres.alts_exact`); `Form.Pres.askAlts` walks them under fuel and a node budget, reports `determined`, `underdetermined` and `noAdmissible` exactly, and its refusals are not verdicts (`Form.Pres.askAlts_cases`); budget zero refuses before building anything (`Form.Pres.askAlts_zero`). No theorem says that some fuel suffices.

A requirement `Form.Req` is a positive bounded route condition; absence and attribute conditions cannot be expressed. `Form.Pres.assessReq` keeps apart `satisfied`, `mismatch` (a nonconforming instance stays represented, `Form.Pres.assess_mismatch_represented`), `unresolved`, `inconsistent` (the observations admit no completion: the empty family, *no admissible situation* of Book I, §2), `inapplicable` (the requirement names an undeclared referent: an out-of-scope refusal, not the presupposition value of Book I, §2), `malformed`, `unassessed` (inability, such as an endpoint of unsettled existence) and `refused`. A viability status `Form.Viab` is `viable` with a witness completion, `excluded` with a proof that none exists, `emptyFamily` (again the empty family), `unassessed` or `inapplicable` (out of scope, as above); inability is never reported as false. For joint positive requirements (the top is the joint witness) and for the possible failure of one requirement, viable and excluded are exact (`Form.Pres.viabJoint_viable`, `Form.Pres.viabJoint_excluded`, `Form.Pres.viabNo_viable`, `Form.Pres.viabNo_excluded`), and `emptyFamily` is the empty family (`Form.Pres.viabJoint_empty`, `Form.Pres.viabNo_empty`).

#### Given structures and the public execution

Deciders for a *given* complete structure (`Form.Pres.completesB_iff`, `Form.Pres.ansB_iff`) check hand-built references and are never the answering procedure. The two searches of `ask` can run through `Combined.Public.publicT`, with top and bottom submitted as hypothetical organizations over a dense relabelling that preserves routes (`Form.route_relabel`). Every verdict of this execution is `ask`'s (`Form.Pres.askPublic_verdict`); total public work is at most the number of calls, at most |*S*|·|*T*|, times any common per-call bound (`Form.pubRoute_work_le`, `Form.pubRoute_calls_le`). Presentation checks and extremal construction are not counted.

#### Gluing and reuse

**Complete graphs.** Pieces glue along a declared interface of leaves, and no other leaf may be shared (`Form.Separated`): sharing a name is not identification. The interface summary `Form.summ` records walk lengths up to ℓ between interface leaves through a piece's interior, passages and not adjacency. A route between interface leaves exists iff a summary walk does (`Form.route_iff_summary`); interface questions over the glue are answered from local summaries (`Form.glue_exact`); a piece with the same summary changes no interface answer (`Form.reuse_of_summary`).

**Presentations.** `Form.Pres.glue` concatenates declarations; identity is the declared interface over one numbering. Under `Form.Pres.GlueOK` (interface referents are settled closed points, every other holder sealed inside a closed referent), no admissible connection joins one piece's sealed interior to the other or the exterior (`Form.Pres.lic_glue_blocked`), and the glued `ask` equals a query on four local summaries, the pieces' tops and bottom parts, that also runs the glued presentation checks (`Form.Pres.ask_glue`); the premises are checked by Booleans proved sound (`Form.Pres.glueB_sound`, `Form.Pres.cutB_sound`). Stored summaries matching the pieces give the current answer under the *current* checks (`Form.Pres.ask_glue_stored`); a stored *answer* is reused only if, in addition, the outcomes of `presOK && knownOK` and `resolved` are unchanged (`Form.Pres.ask_glue_reuse`), a sufficient, not necessary, contract. Both premises are needed: in `Form.GlueDemo`, with all four summaries unchanged, observing a known self-connection absent turns determined *true* into `noAdmissible` through `knownOK` (`Form.GlueDemo.Gr'_checks`), an inconsistency, while observing a whole-level self-connection changes only `resolved` and gives `unsupported`, which says only that this routine cannot answer. Alternatives and gated or correlated pieces are not assembled, the glued checks are not decomposed into the pieces' checks, and no theorem says that reuse saves time.

### Converses, counterparts and composition

#### Kinds of counterpart

"Reversing" an operation can mean several different things, and they come apart.

* A **relational converse** reverses direction.  Forward closure equals backward closure on
  reversed edges, for lists, bitmaps with their counted work, and cones
  (`Cascade.Reversal.backSet_eq_fwdSet_rev`, `Cascade.Reversal.backBM_eq_fwdBM_rev`,
  `Cascade.Reversal.cone_rev`, `Combined.tcone_rev`); bounded walks and the route relation reverse
  (`Cascade.Reversal.gwalk_rev_iff`, `Cascade.Reversal.linkQ_rev`, `Cascade.Reversal.linkSem_rev`).  The
  route relation is **not symmetric** (`Cascade.Reversal.linkQ_not_symmetric`): reversing the
  arguments together with the edges is a theorem; swapping the arguments alone is false, and
  physical bidirectionality is a supplied fact.
* A **function inverse** recovers the argument from the result.  Forward closure has none
  (`Cascade.Reversal.fwdSet_not_injective`); a dual is not an inverse.
* A **restoration** recovers a state from a retained record: the record of a conditioning, the
  displaced supply of a replacement, the base edges and context of a settled view
  (`Combined.raw_view_any_context`; without them, `Combined.revision_deletes_needed_edge` and
  `Combined.retraction_needs_erased_gate`).
* An **adjunction**: two Galois connections have consumers — hull and concretization
  (`Cascade.Family.hull_gc`, used by `Cascade.Standin.askHull`), and catalogue withdrawal
  (`Prep.Catalogue.keeps_withdraw_iff`, used by `Prep.prepare_mono`).
* **Checker completeness** is a converse of soundness and fails for settlement, the unate check and
  the reuse-by-refinement condition (`Reduce.Settlement.refine_not_necessary`).
* A **projection/lifting** pair relates a hidden walk and its summary: projection is exact and
  lifting proves that a walk exists (`Combined.project`, `Combined.lift`, `Combined.summary_exact`);
  a summary is not adjacency (`Combined.summary_not_adjacency`), and materializing one alternative is
  sound but not exact (`Cascade.Family.materialize_not_exact`).

#### Order and repetition

Representation equality, answer equality and resource equality are different conclusions.  T and
settlement give different representations with the same answers in either order; the simple cone is
not idempotent on a four-node chain; capped and uncapped reach give the same bitmap at different
cost (`Combined.reachWithinC_cap`).  The supplied link relation under the all-constituents descent
rule is not, for bounds of two or more, the composition of its one-step relation: descent happens at
the endpoints of a walk only.

#### Assembly

**Complete graphs.**  Pieces are glued along an explicit interface of shared leaves, and no other
leaf is shared: sharing a name is not identification.  The interface summary `Form.summ` of a piece
records, for interface leaves, the walk lengths up to the bound that join them through the piece's
interior.  A route between interface leaves exists iff it exists in the summary
(`Form.route_iff_summary`); gluing separated pieces is exact (`Form.glue_exact`); equal summaries
give equal answers (`Form.reuse_of_summary`).

**Partial presentations.**  Sealed local presentations are glued through declared identity over one
shared numbering (`Form.Pres.glue`), with Boolean checks proved sound (`Form.Pres.glueB_sound`,
`Form.Pres.cutB_sound`).  Sealing makes the interiors independent for the route question
(`Form.Pres.lic_glue`), and the glued answer is computed from local summaries (`Form.Pres.ask_glue`).
Route work may be reused when stored summaries match the current pieces
(`Form.Pres.ask_glue_stored`); a previous *answer* may be reused when the summaries are equal and
the presentation checks are stable (`Form.Pres.ask_glue_reuse`).  Both premises are needed, and they
fail differently: in `Form.GlueDemo` a change of the presentation checks turns *determined true* into
*no admissible situation*, while a change of resolution alone turns it into *unsupported*.  These
conditions are sufficient, not necessary.  Gated or correlated pieces are not assembled.

**Route stand-ins.**  The union of interval completions of two stand-ins over shared ports ranges
exactly over the interval of the unions (`Cascade.Standin.glue_interval`), provided each side's
exclusions are already in its upper completion and there is no cross-side correlation; there is no
glue operation that checks this.

#### Handoffs between procedures

A handoff passes a question from one procedure to another and states what is transported.

* Route stand-in → supplied link relation: possible yes and no are those of two fixed supplies,
  the upper and lower completions (`Cascade.Standin.Handoff.standin_linkSem_possYes`,
  `Cascade.Standin.Handoff.standin_linkSem_possNo`).  This is semantic only: admission may refuse the two
  supplies.  The executable handoff answers exactly and admits its completion organizations
  (`Cascade.Standin.HandoffExec.handoffAsk_exact`, `Cascade.Standin.HandoffExec.compl_admitted`).
* Listed organizations → core: the family's semantic answer is the join of per-organization core
  verdicts (`Cascade.Alternatives.runF_eq`).
* Open presentation → public route: the verdict of the presentation procedure is obtained from two
  public runs on its extreme completions (`Form.Pres.askPublic_verdict`, `Form.Pres.top_completes`,
  `Form.Pres.bot_completes`).
* Preparation → core, and preparation → public route: `Prep.prepare_then_run`,
  `Combined.Public.runT_answered_parity`.

Every composition in `OPERATIONS.md` §7 lists its stages, which preconditions each stage checks and
which it assumes, what the composition holds fixed, what may be reused, what invalidates its result,
and what its cost statement covers.
