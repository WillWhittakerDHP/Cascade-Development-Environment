# Cascade, Book II — Organization: how things are grouped, nested, related and assembled

## How to read this book

A furnace has a blower assembly; a room contains the furnace without being the right unit for asking whether power
reaches the motor; a feeder crosses the furnace's nominal boundary and still matters.  A heater is classified at once by
fuel — gas or electric — and by venting — atmospheric or power-vented — and those two classifications are not
independent parts of the heater.  Book II is about **organization itself**: the structures in which we say how things
are grouped, nested, related, identified, redescribed and assembled, and what each structure can and cannot carry.

It does **not** begin with a physical ontology.  Membership is not adjacency; overlap is not contact; a relation between
two wholes says nothing about any particular pair of their parts; sharing a class is not sharing a place.  Where later
work needs such facts it must supply them as meanings, and this book states exactly what each structure supplies.

**What Book II takes from Book I, and what it gives back.**  Book II uses Book I freely — families and answer fields, the
algebra of families, views and sameness relative to a question language, the two-search principle, composition through
middles and amalgamation, the general language of questions, partial presentations, reference and attribution, and
certified routes.  It gives back the mathematics of organization and one important supply: an interpreted organization
supplies the four structural relations — constituent, member, constituent of a component, reaches — that Book I's
reference questions read.  Harel's higraphs are one precise construction of such a supplier, with their own product
semantics and conditions; they are not the definition of all organization, and the book keeps the cases where they do
not fit (overlapping perspectives, relations read between wholes, occurrences).

**The route through the book.**  Chapter 1 starts from the most primitive organizational datum, an incidence of
participants in wholes.  Chapter 2 is hierarchy: Harel's higraphs, interpreted organizations, constituency and
membership.  Chapter 3 is perspectives — several classifications of the same bearers — and cells, possibility and laws,
including what an answer over a generated classification speaks of.  Chapters 4 and 5 are relations between wholes and
occurrences of relations.  Chapter 6 is redescription and reorganization: what survives when an organization is redrawn.
Chapter 7 assembles organizations, Chapter 8 works through integrated cases, and Chapter 9 asks Book I's questions of
interpreted organizations through the public entry.

**The Lean library.**  The entry point is `BookII`, which imports `BookI`.  Every result stated as a theorem names a
declaration (standard axioms only); each chapter ends with a map.  To ask a question, import `Cascade.Public` and use
`Cascade.ask`; to ask with what the answer rests on, `Cascade.askScoped`; to ask a question of a generated
classification with what the answer speaks of, `Cascade.askCellScoped`.

## Contents

1. Incidence, participation and grouping
2. Hierarchy: higraphs and interpreted organizations
3. Perspectives, cells, possibility and laws
4. Relations between wholes, and their lifts
5. Occurrences and reversal
6. Redescription and reorganization
7. Assembly of organizations
8. Integrated cases and the presentation rival
9. Inquiry over interpreted organizations

Scope and limits

---
## 1. Incidence, participation and grouping

Two wholes "share" something.  Do they overlap, are they connected through overlaps, do they have the same contents, or
are they the same whole — and which questions can tell?

### 1.1 Four things the word "share" runs together

The most primitive organizational datum is an **incidence**, a relation between **participants** and **wholes**.
Participation is a relation within each situation, never a restriction of the family.  An incidence already separates
four things:

* two wholes **overlap** — some participant of both;
* they are **connected** through a chain of overlaps;
* they have the **same contents** — the same participants;
* they are the **same whole**.

Overlap is symmetric; it holds of a whole with itself exactly when the whole is inhabited; it is not transitive, and its
transitive closure adds pairs; the closure is an equivalence on inhabited wholes.  Wholes and participants are dual.

### 1.2 When contents suffice

A question about wholes can be answered from contents alone exactly when it never distinguishes two wholes with the same
contents — the sufficiency of a view (Book I §6.1), with the contents map as the view.  Equivalently, the observations "is
this participant incident to the whole?", one per participant, form a question language on wholes whose agreement is
equality of contents (Book I §6.2).  Overlap passes; "is this the same whole?" fails on a non-extensional incidence: two
wholes with no participant have the same contents and are different wholes.

**Groupings.**  Every incidence determines a closure on participants — the set of participants that every whole
containing a given set contains (the largest such set) — through a Galois connection between participants and wholes; it is the intersection of the
containing wholes' contents.  *Prior art:* Birkhoff's polarities; formal concept analysis [Ganter–Wille].

**Nesting without confusing levels.**  With a nesting of wholes, inherited membership equals immediate membership exactly
when membership is already closed upward.  A shared part gives a shared member if (and, through that part, only if) the part is inhabited, and wholes
can overlap without containing one another and without sharing any inhabited part.

### 1.3 Incidences are interpretations

An incidence interprets the incidence signature of Book I's general language — participants, wholes and one symbol for
incidence.  Overlap is the positive existential formula ∃p. inc(p, w) ∧ inc(p, w′), and a map of incidences is a
homomorphism, so overlap is carried forward along it (Book I §11.2).  Adding a whole with no participant is a homomorphic
equivalence whenever some whole exists, so no overlap question can see it; extensionality — "no two distinct wholes with
the same contents" — needs negation and a universal quantifier, and does see it.

*Remark.*  Bearer identity is not whole equality and not membership: a bearer is a participant; a whole is a whole;
placement, introduced with hierarchy, is a supplied relation between them.

**Map.**  Module `Organization.Incidence`; `Organization.Incidence.ShareM`, `Organization.Incidence.shareM_symm`,
`Organization.Incidence.shareM_self_iff`, `Organization.Incidence.OverlapChain.not_transitive`,
`Organization.Incidence.OverlapChain.closure_adds`, `Organization.Incidence.shareM_tc_equivalence`,
`Organization.Incidence.factors_through_fib_iff`, `Organization.Incidence.shareM_fib_invariant`,
`Organization.Incidence.EmptyWholes.not_extensional`, `Organization.Language.contents_iff_view`,
`Organization.Incidence.polarity_gc`, `Organization.Incidence.cl_eq_sInter`,
`Organization.Incidence.istar_eq_iff_nestClosed`, `Organization.Incidence.share_of_inhabited_sharedSub`,
`Organization.Incidence.Nesting.overlap_without_sharedSub`.  As interpretations: `Organization.Language.incInterp`,
`Organization.Language.shareM_iff_sat`, `Organization.Language.overlapFml_posEx`, `Organization.Language.IncHom.shareM`,
`Organization.Language.addWhole_homEquiv`, `Organization.Language.addWhole_shareM_iff`,
`Organization.Language.extensional_iff_not_sat`, `Organization.Language.EmptyWhole.added_whole_seen`.
Further declarations of this chapter, not cited above: `Organization.Incidence.EmptyWholes.eq_not_extensional`,
`Organization.Incidence.Nesting.empty_shared_sub`, `Organization.Incidence.Nesting.iplus_misses_immediate`,
`Organization.Incidence.SharedSubwholes.overlap_no_containment`, `Organization.Incidence.cl_idem`,
`Organization.Incidence.shareM_dual`, `Organization.Language.EmptyWhole.emptyWholes_sat`,
`Organization.Language.addWhole_posEx_iff`.
## 2. Hierarchy: higraphs and interpreted organizations

Things are nested and placed: a furnace in a utility room, a blower in a furnace.  What does a nesting carry —
constituency, membership, placement — and how does it supply the structural relations that Book I's reference questions
read?

### 2.1 Harel's higraphs

A **higraph** [Harel 1988] is a quadruple `(B, σ, π, E)`: a set of **blobs**; for each blob its immediate subblobs `σ(x)`;
for each blob an equivalence relation `π(x)` on `σ(x)`, whose classes are its **orthogonal components**; and a set of
**edges** between blobs.  Harel requires that no blob be its own strict descendant, and that subblobs in different
orthogonal components have disjoint strict descendants.  The atomic blobs are those with no subblobs.  A *model* assigns
to each atomic blob a set of elements, disjoint across atomic blobs, and extends this to compound blobs: a blob with one
component means the union of its subblobs' meanings; a blob with several means the product of its components' unions.
These definitions are formalized as printed; `PRIOR_ART.md` gives the full correspondence.

Cascade works with a finite presentation of a higraph, whose checks are proved to decide what they test — cycle-freeness,
the printed disjointness clause, and the stronger reflexive clause (subblobs in different components have disjoint
reflexive descendants), which differ.  A **region** is a blob together with everything below it.

### 2.2 Interpreted organizations: constituency and membership

An **interpreted organization** `(H, μ)` is a presentation `H` and a **placement** `μ` assigning bearers to blobs, read only at
atomic blobs.  A blob is **partitioned** when it has at least two orthogonal components.  Blob symbols are not bearers and
not descriptions.  Two organizational relations are kept apart.

* **Constituency.**  A bearer is a *constituent* of a blob `x` when `μ` places it at some atomic blob at or below `x`.
  Constituency reads `σ` and `μ` only; it is blind to `π`.  It is a fact about the organization, the same in every
  interpretation; whether the bearer exists, or is denoted, in a given interpretation is a separate question.
* **Meaning membership.**  The *meaning* of a blob is defined declaratively: an element at an atomic blob, a union at a
  blob with one component, and at a partitioned blob the label-ordered tuples with one entry per orthogonal component.  A
  bearer is a *member* when it is an element of that meaning.  Membership coincides with constituency in a region with no
  partitioned blob and fails at every partitioned blob, since no element is a tuple.

The difference is `π`.  Take a heater whose orthogonal components are Fuel = {Gas, Electric} and Vent = {Atmospheric,
Power-vented}, each an atomic blob holding one bearer.  The bearer at Gas is a constituent of the heater but not an element
of its meaning, which consists of (fuel, vent) configurations; collapse `π` to one component and the meaning becomes a
union of which Gas is an element.  And if one orthogonal component has an empty meaning, the whole product is empty,
however unrelated the other components are: with the vent emptied, Gas is still a constituent of the heater, and the
heater has no configuration at all (*annihilation*).

### 2.3 Organizations supply the structural relations

An interpreted organization supplies the four structural relations of Book I's reference questions (Book I §3.3), and
Book I's numbered **wholes** are its blobs:
constituency through reflexive descendants, partition-sensitive membership, constituency of an orthogonal component, and
bounded reachability along edges between blobs.  The semantics of reference and attribution questions over an input that
carries one organization — its formulas, admissible interpretations, answers and verdict — is Book I's semantics at this
supplier.  So the meaning of reference questions depends on
organization only through four relations, and hierarchical organizations are one supplier of them; through Book I §11.3,
a reference question over an organization is a question of the general language.

### 2.4 What an organization does and does not say

**Descriptions and bearers are not blobs.**  It is tempting to give each description an atomic blob holding what it
denotes.  That encoding costs something exact: Harel's models place disjoint sets at distinct atomic blobs, so two such
blobs can never hold one bearer, and two descriptions encoded this way could never co-refer — while the reference layer
permits it.  So bearers are related to blobs only through `μ`: a bearer is *placed* at atomic blobs; it is not a place.

What an organization does not supply is equally exact.

* **Edges are between blobs.**  An edge from "furnace" to "duct system" does not say that every constituent of one is
  connected to every constituent of the other.  Harel's text defines a relation on meanings induced by edges; read as a
  definition, that clause can hold only when blobs with the same meaning have the same edges.  That can fail in a higraph
  meeting every restriction of the source — one atomic meaning empty makes a blob and its subblob mean the same set while
  only one of them carries an edge — and then no relation on meanings satisfies the clause.  Cascade reads edges as
  relations between blobs.  Where a question needs to know what a connection means
  for the things connected, the meaning is supplied — as a link meaning (what a connection between two blobs means for their constituents,
supplied with a **request**, a polar question that applies relation slots, asked of an organization together with link
meanings for them), or as a domain slot of a joint
  question (Book I §14).
* **Meanings are ordered and nested.**  The label-ordered meaning refines the reading of Harel's product in which a tuple
  is the set of its entries, and flattening is not injective; "which component did this come from?" is a meaningful
  question.
* **An organization is supplied.**  Whether it is faithful to a building is the supplier's premise.

**Map.**  Higraphs: `Cascade.PriorArt.Harel.Higraph`, `Cascade.FinHigraph`, `Cascade.FinHigraph.acyclicCheck_iff`,
`Cascade.FinHigraph.disjointSource`, `Cascade.FinHigraph.disjointStar`,
`Cascade.FinHigraph.Separations.sigmaPlus_degenerate`, module `Cascade.Correspondence.Harel`.  Organizations: `Cascade.Org`,
`Cascade.FinHigraph.ConstituentOf`, `Cascade.FinHigraph.constituent_pi_blind`, `Cascade.FinHigraph.OrdMeans`,
`Cascade.FinHigraph.mem_ordMeaning`, `Cascade.FinHigraph.means_atom_iff_constituent_of_unpartitioned`,
`Cascade.FinHigraph.not_means_atom_of_partitioned`, `Cascade.Examples.Organization.element_vs_constituent`,
`Cascade.Examples.Organization.pi_observed`, `Cascade.member_pi_sensitive`, `Cascade.FinHigraph.annihilation`.  The
supplier: `Cascade.Org.atoms`, `Cascade.fsem`, `Cascade.Admissible`, `Cascade.answerOf`, `Cascade.semanticAnswer`,
`Organization.Atoms.fsem_iff_fsemA`, `Organization.Atoms.admissible_iff`,
`Organization.Atoms.semanticAnswer_eq`.  Limits: `Cascade.Examples.Organization.alias_encoding_violates_disjointness`,
`Cascade.PriorArt.Harel.CounterEM.no_induced_relation`, `Cascade.Correspondence.Harel.setMeans_iff_exists_ordMeans`.
## 3. Perspectives, cells, possibility and laws

The same bearers are classified several ways at once — by fuel, by venting, by manufacturer.  How are overlapping
classifications represented without pretending they are independent; what does it mean for a combination of classes to
be realized, allowed, excluded or not yet supplied; and what exactly does an answer over a classification speak of?

### 3.1 Perspectives are not orthogonal components

A **perspective** classifies the same bearers.  Several perspectives on the same bearers cannot be orthogonal components:
under Harel's printed clause no bearer lies strictly below two orthogonal components; under the reflexive clause no bearer
is in both at all, for every higraph and model; the printed clause admits exactly one remaining case, a bearer placed at
an atomic subblob that is itself one component's subblob and lies strictly below the other's.

### 3.2 Cell organizations carry overlap

The **class signature** of a bearer is the set of classes it is in.  A **cell organization** puts perspectives side by
side, classes below them, and below the classes only the class signatures (**cells**) that some bearer actually has.  It works for any number of perspectives; it is well formed in Harel's sense; a
bearer is in a class exactly when the classification puts it there; and **no combination is invented**: two classes share
a cell only if some bearer is in both.  One organization is not a list of alternatives: in a three-perspective
organization one bearer is in two classes at once, while a list of single-class alternatives has it in each in some
alternative and in both in none.

**The executable generator.**  A finite classification — perspectives, classes tagged by perspective, **listed bearers**,
a membership test — is turned into an interpreted organization that passes the well-formedness check for every input.
Its class and perspective constituency are the classification, computed by executable constituent sets; meaning equals
constituency because no blob is partitioned; and no combination is invented.  Restricted to the listed bearers, and with
every class tagged by an existing perspective, the generated organization *is* the cell organization up to an isomorphism
of higraphs that preserves and reflects subblobs, components, edges and placements.  Without the tagging condition the
isomorphism can fail: an orphan class separates generated cells that the cell organization merges (shown for one
instance; no general converse is proved).

### 3.3 What an answer over a generated classification speaks of

Four things are distinct in a generated organization, and a reply must not confuse them:

* the **carrier** — every natural number may be a bearer;
* the **listed bearers** — the only bearers the organization places anywhere;
* **classification membership** — what the classification says of a bearer;
* **existence and denotation** — facts about interpretations, not about the organization.

The generator places a bearer only if it is listed, so every structural relation about an **unlisted** bearer is false
by construction.  A *determined no* to "is *b* in class *k*?" therefore means different things for different bearers:

| the bearer | what *no* means |
|---|---|
| listed, in some class of *k*'s perspective but not in *k* | the supplied classification does not put it in *k* — a determined negative about the classification, not physical absence |
| listed, in no class of *k*'s perspective | the classification puts it in none of that perspective's classes; whether the record leaves it unclassified there, or classifies it as outside every class, the classification does not say |
| listed, in no class at all (the empty class signature) | the same: the classification puts it in no class |
| not listed | nothing about the bearer: it is placed nowhere, so every structural atom about it is false; the classification may put it in *k* |

An unlisted bearer and a listed bearer in no class answer every question at the root, the perspectives and the classes
alike; only the listing tells them apart.  And listing a bearer can turn *no* into *yes*.  The generator places
unlisted bearers nowhere.  The general cell organization over all of ℕ places them in a cell: when no listed bearer is
in no class it has, besides the generated cells, one more cell for the empty class signature — an orphan below no blob
— at which every unlisted number is placed (when some listed bearer is in no class, that cell is itself generated).
Either way, "not listed" and "in no class" look the same unless the listing is carried with the answer.

> **Listing invariance.**  The root, the perspectives and the classes — the **class blobs** — have numbers that do not
> depend on the listing; the cells are numbered after them.  At a class blob, constituency of a listed bearer is exactly
> what the classification says, and membership and reachability reduce to it.  Hence, if every candidate bearer of a
> question's input is listed and the question, the constraints and the definitional laws read only class blobs, the verdict is the same
> over every **listing extension** — every classification with the same perspectives and classes that lists more bearers
> and classifies the listed ones as before.

The **listing marker** of a question about a generated organization (the library's `CellScope`) says which case it is
in.  It is `unlisted bs` when some candidate bearers `bs` of the input are not listed — every structural atom about them is
false by construction, so a negative about them is a statement about the listing; otherwise `cellBlobs ws` when the
question, the constraints or the definitional laws read wholes `ws` other than class blobs — cells, whose numbering is
this listing's, or numbers naming no blob, which the scope check refuses; otherwise `unclassifiedAlong gs` when some
candidate bearers are in no class of a perspective that the question, its constraints or its definitional laws read (the
root reads every perspective) — `gs` names
each such perspective with those bearers, and a *no* about them along it says only that the classification puts them in
none of its classes; otherwise `listed`, exactly when the hypotheses of listing invariance hold and every candidate
bearer is in some class of each perspective read — the answer speaks of the classification.  The public entry returns
the marker beside the unchanged reply.  The marker reads the candidates of every declared
description, since constraints, reports and quantifiers can reach any of them; it is conservative in that sense.  No
existence law is added and no record is closed: an unlisted bearer is reported, not classified.

Two further cases are kept apart.  An input whose organization is not generated from a classification carries no listing,
and receives the plain reply; a marker would claim a scope that was never supplied.  **What a classification asserts.**  A
finite classification decides every membership of every listed bearer: whatever it does not put a listed bearer in, it
asserts the bearer is not in.  The marker can see a perspective in which a bearer has no class at all; it cannot see a
record that decides some classes of a perspective for a bearer and leaves others open, since the classification has
already decided them.  Such a record is supplied faithfully in one of two ways: by moving the classes it leaves open for
a bearer into a perspective of their own, in which the bearer then has no class and the marker reports it; or, where the
membership itself is to be reasoned about, as an **interval of suppliers** (Book I §15.2), in which an unlisted entry is
*possibly holding*, not *not holding*: there the question is answered over the family of suppliers, and an open
membership gives an underdetermined answer rather than a scoped negative.  Within one classification, a class a record
leaves open for a bearer is read as a class the bearer is not in.

### 3.4 Product meaning is a different tool

Harel's product meaning combines aspects with **disjoint** bearers into tuples.  The product presentation of a
classification partitions the root into one orthogonal component per perspective, with classes and realized cells below.
It is well formed exactly when no listed bearer is classified by two different existing perspectives; the boundary is
drawn by perspective tags, not by classes.  With at least two perspectives the root means exactly the label-ordered tuples
with one listed bearer per perspective; every listed bearer classified by an existing perspective is a constituent of the
root and none is a member; the meaning is empty iff some perspective classifies no listed bearer — annihilation, with its
converse.  In Harel's set-of-entries reading the root means the sets of entries, and under one perspective per bearer the
two readings are in bijection.  *Limit:* only the root is partitioned; product presentations with partitioned classes are
not generated.

### 3.5 Possibility is a separate supply

A combination no bearer has is not thereby impossible.  Cells indexed by a supplied set of **allowed** signatures give an
organization of possibilities, in which an allowed but unrealized combination becomes visible.  **Pairwise possibility is
not joint possibility**: with three perspectives and a parity rule every pair of classes is allowed together but the
triple is not — the allowability form of pairwise consistent marginals with no joint (Book I §10.3).  *Realized*,
*allowed*, *excluded* and *not yet supplied* are distinct statuses; *not yet supplied* is the absence of an allowability
supply.

### 3.6 Classification laws are constraints on admissible organizations

A **classification law** is a regularity about which class signatures bearers may have — "every liner portion lies outside the
air-supply whole".  (A **portion** is a bearer of an organization given as one of Book I's partial presentations: a declared referent, or
one of the unboundedly many leaves of an open holder.)  It is a constraint in the sense of Book I §3.4, not a definitional
law: it removes classifications.  A
law about **unnamed** bearers cannot be read off the organization of the named ones: an unnamed bearer can take any
signature, and a law checked only on named bearers can hold while the law fails.  Classification laws are therefore
**constraints on admissible classifications**, with a deletion-stable semantics: the family under several laws is the intersection of the
single-law families, and deleting a law re-admits exactly its violators.  A law does real work — under an implication law
an unnamed bearer's class is determined, and without it the question is open.  Laws and allowed combinations are
different supplies: implication laws are pointwise allowability constraints, and an existential law is not.

**Map.**  Perspectives: `Organization.Perspectives.printed_const_disjoint`, `Organization.Perspectives.orth_const_disjoint`,
`Organization.Perspectives.PrintedClause.printed_admits_shared`.  Cells: `Organization.Perspectives.cell_cycleFree`,
`Organization.Perspectives.cell_const_iff`, `Organization.Perspectives.cell_below_both_iff`,
`Organization.Perspectives.joint_in_one_org`.  The generator: `Organization.CellGen.Spec`, `Organization.CellGen.Spec.org`,
`Organization.CellGen.Spec.org_wellFormed`, `Organization.CellGen.Spec.const_cls_iff`,
`Organization.CellGen.Spec.member_iff_const`, `Organization.CellGen.Spec.below_both_iff`,
`Organization.CellGen.Spec.listedIso`, `Organization.CellGen.UntaggedClass.cellSig_not_injective`,
`Organization.CellGen.Spec.emptySig_orphan`, `Organization.CellGen.Spec.unlisted_model`.  Listing marker: `Organization.CellGen.Spec.cellScope`, `Organization.CellGen.Spec.cellScope_listed_covered`, `Organization.CellGen.Spec.cellScope_unclassifiedAlong`, `Organization.CellGen.Spec.readPersps`,
`Organization.CellGen.Spec.ListingExtension`, `Organization.CellGen.Spec.classBlobBound`,
`Organization.CellGen.Spec.constituent_classBlob_iff`, `Organization.CellGen.Spec.holds_classBlob_iff`,
`Organization.CellGen.Spec.listing_invariant`, `Organization.CellGen.Spec.unlisted_nowhere`,
`Organization.CellGen.Spec.unlisted_holds_nowhere`, `Organization.CellGen.Spec.emptySignature_agree`,
`Organization.CellGen.Spec.listing_changes_atom`, `Organization.CellGen.CellScope`, `Organization.CellGen.Spec.cellScope`,
`Organization.CellGen.Spec.cellScope_listed`, `Organization.CellGen.Spec.cellScope_unlisted`; adverse cases
`tests/CellScope.lean`.  Product meaning: `Organization.CellGen.Spec.prod_wellFormed_iff`,
`Organization.CellGen.Spec.root_meaning`, `Organization.CellGen.Spec.root_const_not_member`,
`Organization.CellGen.Spec.root_meaning_empty_iff`, `Organization.CellGen.Spec.root_setMeans_iff`,
`Organization.CellGen.Spec.root_entries_injective`, `Organization.CellGen.cells_vs_product`.  Possibility:
`Organization.Perspectives.AllowOrg`, `Organization.Perspectives.allow_below_iff`,
`Organization.Perspectives.ParityAllowed.pairwise_not_joint`, namespace `Organization.Perspectives.ThreeStatus`.  Laws:
`Organization.Laws.named_cannot_fix`, `Organization.Laws.named_reading_not_law`, `Organization.Laws.adm_eq_inter`,
`Organization.Laws.adm_diff_cons`, `Organization.Laws.law_determines`, `Organization.Laws.open_without_law`,
`Organization.Laws.imp_pointwise`, `Organization.Laws.exists_not_pointwise`.
Further declarations of this chapter, not cited above: `Organization.CellGen.Spec.below_both_iff_cellOrg`,
`Organization.CellGen.Spec.embedBlob_injective`, `Organization.CellGen.Spec.mem_constSet_cls`,
`Organization.CellGen.Spec.not_mem_range_embedBlob_iff`, `Organization.CellGen.Spec.prod_source_clauses`,
`Organization.CellGen.Spec.realized_eq`, `Organization.CellGen.Spec.root_meaning_union`,
`Organization.CellGen.Spec.source_setMeans_iff_cellOrg`, `Organization.CellGen.org3_is_generated`,
`Organization.CellIso.HigraphIso.cycleFree_iff`, `Organization.CellIso.HigraphIso.reflexiveOD_iff`,
`Organization.Laws.extension_cell_wf`, `Organization.Perspectives.PrintedClause.not_strict`.
## 4. Relations between wholes, and their lifts

A record says "zone A is connected to zone B".  What does it say about the rooms in the zones, and when do two such records
compose?

### 4.1 Four lifts

A relation `R` between participants lifts to wholes in four genuinely different ways: **some pair** (some participant of one
is related to some participant of the other), **every pair**, **each-to-some coverage**, and a **matching** — an injective assignment of related
partners.  None follows from another without stated non-emptiness or counting premises: every-pair gives coverage only
for inhabited wholes; two-sided coverage does not give a matching; and **Hall's theorem is the exact criterion for an
injective matching of a finite carrier**.  Which lift a record such as "attached to" means is a supplied reading; the record
alone says nothing about a particular pair of rooms.

### 4.2 Composition through a middle whole

Composing two some-pair facts through a middle whole is exactly the question whether their middle witnesses meet — the
middle exchange of Book I §10.1 read at wholes; composing whole-level facts without carrying the witness invents routes.
Coverage composes through the same region, and matchings compose through a middle region; a matching followed by a coverage
is a coverage, not necessarily a matching; and a composite can match when neither factor does, because the middle region is
larger.  Converse is not symmetry.

A coarse route is a real route when every region on it is internally connected.  This has the form of Book I's zoom theorem
for overlapping regions rather than for a map of nodes; it is proved separately, not derived from it.

**Map.**  Module `Organization.Lift`; `Organization.Lift.Ex`, `Organization.Lift.All`, `Organization.Lift.Cov`,
`Organization.Lift.Matching`, `Organization.Lift.cov_of_all`, `Organization.Lift.Bicover.all_not_cov_empty`,
`Organization.Lift.Bicover.bicover_no_matching`, `Organization.Lift.matching_iff_hall`, `Organization.Lift.ex_compVia_iff`,
`Organization.Lift.UnmetWitnesses.witnesses_do_not_meet`, `Organization.Lift.UnmetWitnesses.region_route_fabricated`,
`Organization.Lift.cov_compVia`, `Organization.Lift.matching_compVia`,
`Organization.Lift.MatchingComposition.matching_cov_not_matching`,
`Organization.Lift.MatchingComposition.composite_matching_no_factor`, `Organization.Lift.ConverseRoute.converse_not_symmetric`,
`Organization.Lift.tc_of_tc_lift`.
Further declarations of this chapter, not cited above: `Organization.Lift.Bicover.cov_not_func`,
`Organization.Lift.Bicover.matching_not_relBij`, `Organization.Lift.cov_compVia_of_matching`.

## 5. Occurrences and reversal

Two records report the same connection.  Is it one connection or two, and which questions can tell?

An **occurrence structure** has occurrences with endpoints.  Finite occurrence structures are determined up to isomorphism by
how many occurrences each endpoint pair has; without parallel occurrences the endpoint relation alone determines them, and
**every** property of occurrences factors through endpoints exactly when the endpoint map is injective.  Composing **spans** —
relations given by occurrences with two endpoints, composed through a middle endpoint — keeps the middle witness, and its image is the composite of images.  Pairwise projections do not determine a three-way
relation, and forgetting argument positions loses orientation.  Relation occurrences and wholes are the same mathematics of
incidence, read with and without argument positions.

**Occurrences as interpretations.**  An occurrence structure interprets a signature with a ternary symbol `ends(o, a, b)`;
its endpoint relation is the positive existential formula ∃o. ends(o, a, b), and a map of occurrences over the endpoints is a
homomorphism.  Two parallel occurrences and one occurrence on the same endpoints are homomorphically equivalent, so they
answer every positive existential question alike (Book I §11.2) and have the same endpoint relation; the counting sentence
"two distinct occurrences with the same endpoints" separates them.  Multiplicity needs inequality.  For two properties of
occurrences at portions, such as "leaks at" and "lands on", **one occurrence** does both (somewhere), **one witness** — a
portion — has both done to it (by any occurrences), and **one fitting** — one occurrence at one portion — does both; these
are different relations.  Four situations separate them: one occurrence that leaks and lands at the same portion (one
fitting, hence one occurrence and one witness); one occurrence that leaks at one portion and lands at another (one occurrence, no common portion); one portion leaked at by one occurrence and landed on by another (one witness, no shared
occurrence); and neither.

**Reversal.**  Reversing a supplied orientation — which end of a connection is upstream — is the converse lift of "is
upstream of"; on presentation graphs, routes along the swapped connection list are the converse route relation.  Converse is
a different question, not bidirectionality.

**Map.**  Module `Organization.Occurrence`; `Organization.Occurrence.iso_iff_mult`, `Organization.Occurrence.simple_iso_of_img`,
`Organization.Occurrence.all_factor_iff_injective`, `Organization.Occurrence.img_spanComp`,
`Organization.Occurrence.Parity.parity`, `Organization.Occurrence.forget_swap`, `Organization.Language.occInterp`,
`Organization.Language.img_iff_sat`, `Organization.Language.ParallelOccurrences.homEquiv`,
`Organization.Language.ParallelOccurrences.counted`, `Organization.Occurrence.SameSite.occurrence_witness_fitting`,
`Organization.Occurrence.upstream_reverse_conv`, `Organization.Occurrence.routeP_swap_conv`.
Further declarations of this chapter, not cited above: `Organization.Language.ParallelOccurrences.img_equal`,
`Organization.Language.ParallelOccurrences.posEx_iff`, `Organization.Occurrence.forget_loop`.
## 6. Redescription and reorganization

An inspection rarely ends with the organization it began with.  A furnace first seen as one unit is opened and shown to have
a blower, a heat exchanger and controls.  A furnace is replaced, and "the furnace in the utility room" now denotes a
different thing.  A finer survey replaces a coarse one.  Which old answers survive?  Every change below is a **relation
between two inputs**; how a change happens over time is not this book's subject.

### 6.1 What survives any reorganization

Attribute values, existence, reference and co-reference are facts about bearers and descriptions; reports constrain
attribute values and denotation, and never read the organization.  The structural atoms are the only formulas that read the
organization.  Hence:

> an input whose constraints, laws and question do not read the organization has the same admissible family and the same
> answer under **every** organization put in place of its own.

This holds for a refinement, a coarsening and a replacement alike.  It is not a property of the change but of the facts: they
belong to bearers.

### 6.2 Constituency correspondence

The organizational facts that *can* survive need a correspondence.  Organizations `O` and `O'` **correspond for constituency
along a blob map `g`, on a set of bearers `bs`**, when every bearer of `bs` is a constituent of `g(X)` in `O'` exactly when it
was a constituent of `X` in `O`.  New blobs, new atomic parts, new bearers placed at them and new edges are all allowed.

> **Constituency theorem.**  Under such a correspondence, a formula whose only structural atoms are constituency atoms keeps
> its meaning once its blobs are renamed by `g`, in every interpretation in which every denoting description denotes a bearer
> of `bs`; an input whose candidates lie in `bs`, whose laws do not read the organization, and whose constraints and question
> read it only through constituency, keeps every answer.

The relation has no direction: an intuitive refinement and a coarsening that keeps constituency on `bs` both satisfy it, and
it is relative to `bs`.  A directional notion of refinement — new detail added beneath old places and never removed — would need
further premises, and is not defined here.

*Example (the furnace).*  Before: a room, and in it the furnace's place, atomic, holding the furnace.  Refined: the place
gains a blower, a heat exchanger and controls as atomic parts, and the furnace stays at one of them.  The two organizations
correspond for constituency on the furnace, so every question about the furnace that reads the organization through
constituency keeps its answer.  Two facts are outside the theorem.  **Membership can change**: refine the place instead with
an orthogonal decomposition — heat path ∣ controls — and the furnace is still a constituent of its place but no longer an
element of its meaning, which is now pairs; membership atoms and component questions are not preserved by a constituency
correspondence, and neither is reachability along edges, since new edges are allowed.  **Replacement is not refinement**: replace the furnace, and along any blob map
whatsoever this is no constituency correspondence for the old furnace; it can still correspond on the *other* bearers —
replacing a stud keeps the wall, the sheathing and the drywall where they were.

### 6.3 Which attributions follow which description

A report is attached to a description and constrains whichever bearer the description denotes.  So after a replacement
"does this report still apply?" has an exact answer that depends on the description.  A description fixed by its place — "the
furnace in the utility room", whose candidate list contains both furnaces and whose denotation a constituency constraint
restricts to whatever is at the place — denotes the
old furnace before the replacement and the new one after it, and its reports follow it.  A description anchored to the old
bearer keeps its reports there.  Re-anchoring the reports of a place description to a fresh description of the bearer it
denoted keeps exactly the constraints they imposed.  Attribute values are never transported; they belong to bearers.  Whether
two descriptions denote one bearer is decided by evidence, not by the organization: identity evidence merges two
descriptions, and then conflicting reports through them leave no admissible situation; distinctness evidence splits
them, and the same reports are consistent.

### 6.4 Along maps and correspondences

A redescription of a carrier by another is a **map** (several fine elements become one coarse element) or a **correspondence**
(a fine element participates in coarse elements; overlaps and seams allowed).

* **Maps** are Book I's quotients: image and composition commute exactly under middle exchange, the back condition suffices,
  and closure needs only the weaker exchange (Book I §10.1).  A coarse quotient can join two different intermediate
  witnesses.
* **Correspondences.**  A correspondence relates fine and coarse elements.  **Existential transport** takes a set of fine
  elements to the coarse elements related to some member of it; **universal transport** takes a set of coarse elements to
  the fine elements all of whose coarse partners lie in it; the two form an adjunction; exactness of transported composites is the
  exchange condition with **co-participation** — two fine elements related to a common coarse element — as the middle
  identification.  Co-participation is in general the kernel of no
  map, so this is not middle exchange proper; a correspondence back condition suffices when the correspondence covers (every fine element is related to some coarse element), and on the graph of a
  map it is exactly Book I's back condition.
* **Transport of identity is overlap**: a shared seam relates two coarse regions with no fine relation crossing between them.

### 6.5 Redescription of presentations

On Book I's presentations a **coarsening** re-owns leaves along a map of referents under five premises: holders map to
holders, and a holder maps to a coarse point only if it is a fine point mapped to itself; an old referent contains a fine holder iff it contains its image; settled referents stay
settled; fine-licensed connections are coarse-licensed (the **coarsening's licensing premise**); old known connections were
known.  One executable check certifies all five.  Under them coarsening is sound and preserves every old-grain route
question, existence and whether a referent has two leaves, and the coarsening's licensing premise cannot be dropped.

**Splits.**  A **section** chooses a fine holder for each coarse holder and adds fresh isolated leaves; its key premise,
the **section's licensing premise**, is that every coarse-licensed connection is fine-licensed between the chosen holders.
With a section, every coarse completion lifts and old-grain route fields are equal, and splitting a whole into declared
parts and exposing optional parts are certified instances.  **Without the section's licensing premise the statement is
false**: splitting a whole into closed parts with part-level scope is a
sound coarsening, yet the coarse family has a route through one leaf of the whole that no fine completion has.  Part-level
boundary information is new supply, not a redescription.  A section is sufficient, not necessary.

**Joint and question-by-question conservativity.**  Route-conservativity can be asked one old-grain question at a time or
jointly — the coarse family and the coarsened fine family have the same image under the route view, equivalently equal fields
of every question read through it (Book I §6.2).  Joint conservativity is exactly the lifting condition: every coarse
completion has a fine completion with the same old-grain distance profile (Book I §13.3).  Question-by-question
conservativity is decided at the extremes — for structurally sound, resolved fine and coarse presentations, the two tops
have the same profile and so do the two bottoms — and an executable
test checks it.  The second does not give the first: forgetting that a referent is atomic changes the field of no route
question, yet in the owned-middle example — points `1` and `3`, a referent `2` that is a point at the fine grain and an open
holder at the coarse grain — the coarse completion in which one leaf of `2` is entered from `1` and another leaves to `3`
has no fine counterpart: the single leaf of `2` would compose the two one-step routes into a two-step route from `1` to
`3`.  Atomicity is a
correlation between route questions that no single route question sees.

**What redescription does not do.**  A new-grain question is not determined by the coarse description.  Placement is not
existence.  A genuine split adds a fact about how many leaves a part has, which one isolated leaf flips without changing any
route answer.  Exposure of optional names is identity-preserving and is not subdivision; neither is a physical change.

**Map.**  Reorganization: `Cascade.Input.withOrg`, `Cascade.fsem_withOrg`, `Cascade.admissible_withOrg`,
`Cascade.semanticAnswer_withOrg`, `Cascade.ConstituencyCorrespondence`, `Cascade.fsem_constituency`,
`Cascade.Input.reorganizeBy`, `Cascade.semanticAnswer_constituency`, `Cascade.furnace_constituency`,
`Cascade.furnace_answers_kept`, `Cascade.furnace_new_parts`, `Cascade.furnace_member_changes`,
`Cascade.replace_no_correspondence`, `Cascade.wall_stud_replaced`.  Attributions: `Cascade.location_report_follows_place`,
`Cascade.anchored_report_stays`, `Cascade.reanchor_report`, `Cascade.coref_merge_conflict`,
`Cascade.coref_split_consistent`.  Maps and correspondences: `Cascade.Relational.push_comp_exact_iff`,
`Organization.Correspondence.coarsen_allT_gc`, `Organization.Correspondence.transR_comp_exact_iff`,
`Organization.Correspondence.transR_comp_eq_of_cback`, `Organization.Correspondence.cback_graph_iff`,
`Organization.Correspondence.transR_eq_iff_shareM`, `Organization.Correspondence.Seam.seam_relates`.  Presentations:
`Organization.Redescription.Gen.Coarsening`, `Organization.Redescription.Gen.coarseningB`,
`Organization.Redescription.Gen.Coarsening.coarsen_completes`, `Organization.Redescription.Gen.Coarsening.ans_coarsen`,
`Organization.Redescription.Gen.Coarsening.exists_coarsen`, `Organization.Redescription.Gen.Coarsening.twoLeaves_coarsen`,
`Organization.Redescription.Gen.PartScope.lic_premise_needed`, `Organization.Redescription.Gen.Section.lift_completes`,
`Organization.Redescription.Gen.Section.route_fields_equal`,
`Organization.Redescription.Gen.PartScope.no_fine_route`,
`Organization.Redescription.WithoutSection.conservative_without_section`,
`Organization.Redescription.Joint.jointConservative_iff_lift`, `Organization.Redescription.Joint.jointConservative_iff_profile`,
`Organization.Redescription.Joint.single_iff_extremes`, `Organization.Redescription.Joint.extremesAgree?_eq_some`,
`Organization.Redescription.Joint.Atomic.single_not_joint`, `Organization.Redescription.isolated_leaf_flips_twoLeaves`,
`Organization.Redescription.new_grain_not_coarse`, `Organization.Redescription.placement_not_existence`.
Further declarations of this chapter, not cited above: `Organization.Correspondence.QuotientJoin.push_comp_fails`,
`Organization.Correspondence.Seam.seam_not_cback`, `Organization.Correspondence.push_comp_eq_of_back_via_graph`,
`Organization.Correspondence.transR_tc_eq_of_cback`, `Organization.Redescription.Gen.Coarsening.leavesOf_coarsen`,
`Organization.Redescription.Gen.Licensed.exposure_fields2`, `Organization.Redescription.Gen.Licensed.lic_nontrivial`,
`Organization.Redescription.Gen.Licensed.route_fields_equal2`,
`Organization.Redescription.Gen.SplitExposure.exposure_fields`,
`Organization.Redescription.Gen.SplitExposure.split_fields`,
`Organization.Redescription.Gen.conservative_upto_isolated`,
`Organization.Redescription.Joint.Atomic.single_by_check`, `Organization.Redescription.Joint.Atomic.single_by_test`,
`Organization.Redescription.Joint.Section.jointConservative`,
`Organization.Redescription.Joint.WithoutSection.jointConservative`,
`Organization.Redescription.Joint.jointConservative_iff_fields`, `Organization.Redescription.Joint.single_of_joint`,
`Organization.Redescription.route_fields_equal`, `Organization.Redescription.seam_declined`.
## 7. Assembly of organizations

Two organizations are surveyed separately and glued at shared parts.  The parts here are **portions**: bearers of an
organization given as one of Book I's partial presentations (Book I §13.1) — named portions are declared referents, and the
anonymous portions are the leaves of an open holder — classified by perspectives like any bearers.  When are inside answers determined at the interface,
and what must be known about the outside?  Book I §10 gives the general mathematics of assembly and Book I §13.5 its
derivation for presentations; this chapter reads them at organizations.

* **Through an open holder.**  When an organization is presented with an open, possibly unsettled interface holder — a supply
  run, a ceiling grid, any portion with unboundedly many unnamed sub-portions — the gluing theorem of Book I §13.5 applies
  with the holder's portions as interface leaves: amalgamation is derived from the presentation's constructors, and every
  inside question depends on the outside only through the set of interface portions and their owners.  Presence of an
  unsettled interface holder couples the two sides, and a known inside connection forces presence across the cut.  A route
  between two inside portions depends, in addition and exactly, on the outside's excursions among interface portions.
* **Overlapping zones.**  Two outside records naming overlapping zones give a compatibility that is not difunctional; the
  shared-witness route is certified for every outside evidence; the two records together determine a portion that each alone
  leaves open; and no single-valued interface serves both — the shared-witness representation of Book I §10.3–10.4.  *Limit:* for an open interior
  there is no certified route.
* **Order.**  When the coarse compatibility contains the image of the fine one, redescribing first gives a family at least
  as large as assembling first, and the same family exactly when the interface back condition holds (Book I §10.3); a
  nonempty difference can lose a determined answer that assembling first keeps.
* **Cycles and trees.**  Cycles of pairwise checks do not give a global assembly; on a tree, and for relations arranged in a
  join tree, consistency of every tree edge does, and running intersection cannot be dropped (Book I §5.4 and Book I §10.4).

**Map.**  `Organization.Indispensable.OverlappingZones.not_difunctional`, `Organization.Indispensable.OverlappingZones.route_agrees`,
`Organization.Indispensable.OverlappingZones.two_records_determine`,
`Organization.Indispensable.OverlappingZones.no_single_valued_for_overlap`, `Cascade.Assembly.order_exact_iff`,
`Cascade.TreeFamily.Tree.feasibleAt_of_consistent`, `Cascade.JoinTree.RelTree.extends_of_consistent`.
Further declarations of this chapter, not cited above: `Organization.Indispensable.OverlappingZones.first_record_open`,
`Organization.Indispensable.OverlappingZones.second_record_open`, `Organization.Indispensable.drop_lic`,
`Organization.Indispensable.inconsistent_empty`, `Organization.Indispensable.not_p1`.

## 8. Integrated cases and the presentation rival

The structures of the earlier chapters occur together in one inference.  Which premises does an answer need, when are two
perspectives genuinely needed, and how does a presentation-based rival compare?

### 8.1 The landing case

Portions: two named portions `p₁`, `p₂` of a region `R`, a named portion `q` of a second, outside organization, and unboundedly
many anonymous portions of `R`'s open interior.  Two perspectives classify the same portions: an **air-supply** perspective says which
portions lie in the air-supply whole `S`; a **class** perspective gives each portion a class — body, liner or exterior — and a typed
relation links them (a liner portion is not in `S`, an exterior one is).  One occurrence runs from `q` and **lands** on a portion
that is not determined.  The outside records a readout and an air-supply bit; assembly is compatible, not a product.  Six
premises, none mentioning the landing:

| premise | says |
|---|---|
| licensing | the occurrence does not land on `q` |
| compatibility | two conjuncts: the outside's readout is the landing, and its air-supply bit is the air-supply classification at the landing |
| outside evidence | the outside's air-supply bit is set |
| perspective | `p₁` is not in `S` |
| interior | every anonymous portion is a liner |
| typed relation | the classifications obey the typed relation |

From them the landing is `p₂`: by the outside evidence and compatibility the landing is in `S`; by the perspective premise
it is not `p₁`; by licensing it is not `q`; by the interior premise and the typed relation no anonymous portion is in `S`.
Deleting any one premise leaves it open with an explicit witness.  Two variants are proved as well: replacing the
interior premise and the typed relation by a second non-membership (`p₂` not in `S`) makes the occurrence land on an
**unnamed** portion, which stays open; and, in a separate small instance, redescribing before assembling loses a
determined answer ("`R` does not leak") that assembling first keeps, because the interface back condition fails.  Coarse grouping fabricates a
co-witness: under coarse evidence a coarse portion contains both a leaking portion and the landing, while the fine
co-witness — one portion that both leaks and is the landing — stays open.  The case's limits are proved too: one
conjunct of the compatibility is idle, and the class perspective is eliminable by one implication.  The three classification
premises — perspective, interior and typed relation — are classification laws in the sense of §3.6; the landing is determined over the law family, each single deletion reopens it, and
the landing is fixed because the assembly premises read the classification at the landing, not because a law supplies a
connection.

### 8.2 Two perspectives genuinely needed

A second family makes **both perspectives** needed.  Its portions are three named portions `p₁`, `p₂`, `p₃` of a region, `q`
outside, and the anonymous portions of the region's open interior; perspective A is an air-supply perspective, perspective B a
body-class perspective, each with its own outside record.  There are eight premises — licensing; for A, `p₃ ∉ S`, the law
that the open interior is outside `S`, its record and the record's assembly; for B, `p₁` not of body class, its record and
the record's assembly — and together they determine the landing; deleting a whole perspective and adding *any*
fact about the other perspective's classification and record that the family entails and that does not mention the landing
leaves it open.  These are instances of Book I's profile criterion for replacing deleted information (Book I §9.6): for the grammar of all facts about one
perspective's view, the other is indispensable iff some situation shares that view with a member of the family and lands
elsewhere, and such witnesses exist for both.  The grammar's boundary is sharp: one fact about the landing itself replaces
perspective B.

Presented as a single cell organization (§3.2), the joint organization records what neither perspective does: one fact about
the bearers in **both** classes at once — every bearer in `S` and of body class is `p₂` or `q` — is entailed, does not mention
the landing, belongs to neither perspective alone, and with the two records determines the landing.  Compared like for like —
deleting only the supplied facts of both perspectives, or deleting a whole perspective — "two perspectives are needed" is
exact relative to the grammar of facts about one perspective: neither perspective's supplied facts can be replaced by facts about the other
alone, while a strictly weaker fact about their combination replaces both.

### 8.3 The presentation rival

A presentation with alternatives answers the landing question exactly, but only after the perspective facts are translated by
a supplied law into connection exclusions, and with the extra premise that the region is a closed whole.  The translation
supplies the derived exclusions; no premise-by-premise translation reproduces the fields, since each exclusion is the image of a
whole derivation.  With the typed-relation law deleted, the alternatives route refuses while the completion semantics is open —
refusal is not openness.  Two limits are exact: presentations have no attribute vocabulary; and completion families are closed
under adding a licensed connection, so "exactly one connection" is not expressible — adding a connection is a homomorphism
(Book I §11.2), which carries every positive existential sentence and every route answer but not "at most one connection
leaves each leaf".  Read in one signature, certain positive existential answers agree between the two families; possible
answers need not, and the at-most-one sentence separates them.

**Map.**  `Organization.Integrated.landing_determined`, `Organization.Integrated.drop_lic`, `Organization.Integrated.drop_compat`,
`Organization.Integrated.drop_persp`, `Organization.Integrated.compatR_redundant`, `Organization.Integrated.cls_eliminable`,
`Organization.Integrated.unnamed_landing`, `Organization.Integrated.coarse_cowitness_of_lic`, `Organization.Integrated.order_fails`,
`Organization.IntegratedLaws.landing_by_laws`, `Organization.IntegratedLaws.famL_diff_cons`,
`Organization.IntegratedLaws.interiorLaw_not_pointwise`.  Two perspectives: `Organization.Indispensable.two_perspectives_needed`,
`Organization.Indispensable.B_indispensable`, `Organization.Indispensable.A_indispensable`,
`Organization.Indispensable.landing_fact_eliminates`, `Organization.PerspectiveCells.two_perspectives_needed_cells`,
`Organization.PerspectiveCells.combination_replaces`, `Organization.PerspectiveCells.combination_not_A`,
`Organization.PerspectiveCells.joint_replaceable`, `Organization.PerspectiveCells.combination_weaker`.  The rival:
`Organization.Rival.PB_determined`, `Organization.Rival.bridge_landing`, `Organization.Rival.refusal_not_open`,
`Organization.Rival.no_additive_translation`, `Organization.Rival.completes_addEdge`, `Organization.Language.addEdge_hom`,
`Organization.Language.AtMostOne.broken_by_addition`, `Organization.Language.RivalTranslation.certain_posEx_iff`,
`Organization.Language.RivalTranslation.atMostOne_separates`.
Further declarations of this chapter, not cited above: `Organization.Integrated.coarse_of_fine`, `Organization.Integrated.drop_compatS`,
`Organization.Integrated.drop_outEv`, `Organization.Integrated.fine_cowitness_open`,
`Organization.Integrated.one_perspective_determines`, `Organization.Integrated.order_back_fails`,
`Organization.Integrated.unnamed_not_identified`, `Organization.Integrated.zone_field_via_isurgery`,
`Organization.Integrated.zone_no_uniform_locality`, `Organization.IntegratedLaws.crossLaw_pointwise`,
`Organization.IntegratedLaws.drop_interior_law`, `Organization.IntegratedLaws.drop_persp_law`,
`Organization.IntegratedLaws.famL_congr`, `Organization.Language.addEdge_ans`,
`Organization.PerspectiveCells.cells_present`, `Organization.Rival.J_forgets_perspectives`,
`Organization.Rival.J_land`, `Organization.Rival.leafOf_injective`, `Organization.Rival.rival_open_R`.
## 9. Inquiry over interpreted organizations

This chapter asks Book I's questions of interpreted organizations — through one public entry, without confusing a refusal
with an answer — and states what a reply rests on and what it speaks of.

### 9.1 Three settings of incomplete organization

Incompleteness is not forced into one representation.

| setting | what is fixed | what may vary |
|---|---|---|
| one interpreted organization (the **core**) | one organization; closed candidate lists | reference (or none), existence, attribute values, report accuracy under policy |
| declared alternatives | a listed family of organizations, or a declared finite universe of slots with known, possible and excluded edges (a **route stand-in**) | which organization; which slots and edges are present |
| an open partial presentation (Book I §13) | only what is declared | any number of undeclared leaves and connections compatible with the declarations |

The settings are exact on their own terms and are connected only where a proved bridge exists.  In a route stand-in the word
**slot** names a possible part or junction; elsewhere it names a place for a supplied meaning; the context always says which.
A route stand-in with an unknown interior and a consistent declared lower graph can be summarized for reuse (Book I Chapter 10):
two length thresholds per pair of endpoints, recorded up to a horizon, decide exactly whether *yes* and whether *no* is
possible for "a route within ℓ" for every ℓ up to that horizon; reading beyond the horizon is outside the theorem.

### 9.2 Answers over one organization

The results of this section are stated for the core setting — one interpreted organization — and so appear here; their
general forms are Book I §4.1–4.2 (restriction and revision) and §6.3 (observations that restate the question).

A polar question's verdict over the core is Book I's semantic verdict at the organization's supplier (§2.3).  Its relation to
certain answers is exact: *determined a* corresponds to the certain answer {a}, *no admissible situation* to the certain answer
"everything", *underdetermined* to the empty certain answer; the certain answer forgets which answers occur.  For a description that may
denote nothing or one bearer, with one report, under the three report policies a testimony question has the possible answers {yes, no, inapplicable}, {yes, inapplicable} and the determined
answer *yes*.  A qualification inside a question is a parameter, not a filter.

**Questions as issues.**  Not every question is a partition of situations: a question can be represented by the set of
information states that resolve it [Ciardelli, Groenendijk and Roelofsen 2018], over a finite set of situations, a partition
question is the special case whose resolving states are closed under overlapping unions.  A *mention-some* question can fail that, and the `which κ p`
questions — which declared descriptions satisfy `p` among those satisfying `κ` — are of this kind; their exact answer is, for each
declared description, the verdict of "is this description an answer?".

**Missing formal supply.**  What a question lacks in the core is read off the question and the declared vocabulary alone: an
undeclared description, a blob outside the organization, a law slot without a law of the required arity, an unbound variable.
The list of needs is empty exactly when the scope check passes, and a nonempty list is reported as a refusal — out of scope on a
well-formed input — whatever the reports, constraints and candidates.  "There is a leak here" applies an unsupplied law slot to
the stain; its need list is exactly that law, and supplying a law of the right arity, with any body, removes it.  Nothing
discovers from the word *leak* that a wetness law is needed.

**Acceptance and revision in the core.**  Accepting an observed outcome appends its formula as a constraint: the admissible
family is exactly the restriction of Book I §4.1, determined answers persist, an outcome no admissible interpretation predicts
gives *no admissible situation*, and accepting forgets.  Relaxing a strict source to `record` reopens a determined answer, and no
list of accepted formulas turns the first input into the revised one (Book I §4.2).

**Observations.**  An observation schema is a finite list of outcome formulas, which need not be exclusive or exhaustive; the joint
field of (answer, predicted outcome) is exactly conditioning — an answer is possible under an outcome iff it is a possible
answer of the input with the outcome accepted.  A schema **splits** a question when some feasible outcome excludes a possible
answer, **reduces** it when every feasible outcome excludes one, **resolves** it when every outcome leaves at most one answer,
and **covers** it when every possible answer survives under some outcome; the computed flags are proved to mean exactly
these when every outcome was computed.  An underdetermined question need not be discriminable by the observations supplied.  Two inputs can have the same verdict and different observation fields, and a determined
answer admits no splitting schema.  `Cascade.inquire` reports which observations would split, reduce or resolve a question; its
verdict, when it reports one, is the semantic answer.  It is a separate entry because its result is not an answer.

### 9.3 The reference evaluator and the relevance closure

For polar questions about one interpreted organization, the **reference evaluator** compiles the question and the input into a
finite constraint problem and solves it.  It is Book I's evaluator over a certified supplier (Book I §15.2), applied at the
organization's decider: compilation and every later stage are the same functions, the organization-level checks are Book I's plus
well-formedness of the organization, and the end-to-end theorem is a consequence of Book I's.  The verdict over a list of
alternative organizations is Book I's verdict over the family of their suppliers.

The **relevance closure** makes it exact that a question usually reads a small part of a large input.  The ground problem of a
polar question has three kinds of variable — each description's reference, each candidate bearer's existence, each attribute
bit — and two descriptions are coupled when a ground constraint mentions variables of both.  Some couplings are only
**apparent**: the existence bit of a shared candidate occurs in one implication "if *d* denotes *b*, then *b* exists" for
each description, and making every such bearer exist satisfies them all at once, unless something reads that bit with the
opposite force.  A **polarity certificate** is a proposed fixing of some bits, accepted only if every occurrence of a fixed
bit has the polarity of its value; then the constraints with the fixed bits substituted have the same solutions on every
other variable, with the same answer.  The closure then checks that the component of the answer variable separates the reduced constraints: a
separated system has a solution with answer *k* iff its answer block has one **and its remainder is satisfiable**.  What is set aside
must still be shown consistent — a self-contradictory record about a remote description leaves the answer block satisfiable, and
dropping the remainder would turn *no admissible situation* into a confident answer.  On every input with an acyclic organization
every verdict the closure returns is the semantic answer.  No complexity bound is claimed.

### 9.4 The public entry

The settings of this chapter are values of Book I's type of settings, each with its own route identifiers, resource policy and
account.  `Cascade.ask` composes them with the seven settings of Book I: the entry has one question type per setting, replies in
the same setting, and each branch is the generic entry of its setting.  No cross-setting semantics is claimed.

| setting | the answer is correct when it is |
|---|---|
| polar question about one interpreted organization | the semantic verdict |
| `which` question | for every declared description, the exact verdict of "is it an answer?" |
| request with supplied link meanings | the verdict for every interpretation extending the supplied ones |
| route stand-ins, with definite or candidate endpoints | the semantic verdict, with a witness completion per possible answer |
| listed alternative organizations | the verdict over the listed family |

Each is a corollary of the generic soundness theorem.  The default resource policy keeps the reference fallback — the reference evaluator of §9.3, tried after the
question-directed routes — because under
fixed allowances there are inputs on which the reference search answers where the closure's searches stop; the strict policy
removes it, and every answer it gives then comes from a question-directed route.  Removing the fallback changes which questions are
answered under a fixed budget, never which answers are given.  Every validated question of every setting is answered, or refused
with its covering route's reason, except the one named gap of Book I's claims about unnamed leaves.  Coverage is not cost.

### 9.5 What a reply rests on, and what it speaks of

**What it rests on.**  `Cascade.askScoped` returns the reply of `Cascade.ask` together with the scope report of Book I §15.5 for
polar, relational and supplied questions; every other setting returns the reply with no scope analysis (`notOffered`), and
no dependence is claimed.  For a polar question the premises are its constraints, then its reports; the question with only the kept premises is the question over
the family those premises admit — the candidate lists and existence as background, every kept constraint, every kept report under
its source's policy.  So a reply says whether its verdict is established by the recorded and justified premises alone, rests on
conventions or hypotheses, turns on premises whose status was not supplied, or could not be analysed; and for each premise that is not
warranted — added or untagged — what removing it alone does.  Candidate lists, the organization and the definitional laws are the model, not premises: a closure of a candidate
list that should be analysed is written as a constraint.

**What it speaks of.**  Over an organization generated from a classification, `Cascade.askCellScoped` returns the reply with the
listing marker of §3.3: an answer marked `listed` is the same over every listing extension; a candidate marked `unlisted` is placed
nowhere, and a negative about it is a statement about the listing; a bearer marked unclassified along a perspective is in
none of that perspective's classes, and a negative about it along that perspective says no more.

### 9.6 Counting is a different question

How many declared descriptions satisfy a formula varies across the family.  For a free family with an acyclic organization, a
unary formula and the global guard satisfied, the possible counts form an interval; coupling breaks the interval — in the
library's example the interval procedure returns {0, 1, 2} while 1 is not a possible count.  A
threshold question ("at least two?") is a polar question and is answered as one; the count itself is not a setting of the entry.

**Map.**  Settings (modules): `Cascade.Alternatives`, `Cascade.Standin`, `Form.JointBridge`; the stand-in summary:
`Cascade.Standin.Summary.summary_exact`.  The landing case asked of an organization's supplier:
`Cascade.Examples.SuppliedLanding.A_indispensable`, `Cascade.Examples.SuppliedLanding.combination_weaker`, `Cascade.Examples.SuppliedLanding.drop_lic`.  The core:
`Cascade.Correspondence.Incomplete.field_eq_image`,
`Cascade.Correspondence.Incomplete.semanticAnswer_determined_iff_certVal`, `Cascade.Correspondence.Incomplete.certVal_forgets`,
`Cascade.Correspondence.Incomplete.semanticAnswer_inconsistent`, `Cascade.Examples.Inference.testimony_run`,
`Cascade.possible_indep_question`, `Cascade.filter_changes_answer`.  Issues: `Inquiry.Resolution.partition_iff_overlapClosed`,
`Inquiry.Resolution.mentionSome_not_partition`, `Inquiry.which_not_partition`, `Cascade.Answer.WhichCorrect`.  Formal supply:
`Inquiry.needs_nil_iff`, `Inquiry.needs_outOfScope`, `Inquiry.Examples.leak_needs`, `Inquiry.Examples.leak_supplied`.  Acceptance and revision: `Inquiry.cond`,
`Inquiry.accept_subset`, `Inquiry.determined_persists`, `Inquiry.infeasible_outcome_noAdmissible`, `Inquiry.accept_forgets`,
`Inquiry.Examples.revision_reopens`, `Inquiry.Examples.revision_not_conditioning`, `Inquiry.retractSource_superset`.
Observations: `Inquiry.Field`, `Inquiry.field_iff_cond`, `Inquiry.analysis_sound`,
`Inquiry.Examples.same_verdict_different_field`, `Inquiry.Examples.determined_no_split`, `Cascade.inquire`,
`Cascade.inquire_verdict_sound`.  Evaluator: `Cascade.Reference.run_eq_semanticAnswer`, `Cascade.Org.decider_decides`,
`Organization.Supplier.run_eq`, `Organization.Supplier.run_eq_semanticAnswer_generic`,
`Organization.Supplier.alternatives_eq_over`.  Closure: `Inquiry.monoOK_spec`, `Inquiry.sepCheck`, `Inquiry.sol_split`,
`Inquiry.Examples.drop_remote_unsound`, `Inquiry.closureRun_sound`, `Inquiry.closureRun_complete`.  The entry: `Cascade.ask`,
`Cascade.ask_branch`, `Cascade.ask_polar`, `Cascade.ask_sound_polar`, `Cascade.ask_sound_which`, `Cascade.ask_sound_request`,
`Cascade.ask_sound_standins`, `Cascade.ask_sound_standinCandidates`, `Cascade.ask_sound_orgs`, `Cascade.AskPolicy`,
`Cascade.strict_answer_directed`, `Cascade.AskSetting.reply`.  The two-slot and idle-slot examples of Book I §14.3 and Book I §14.5, declared
in a cases module that imports this book's material (which is why Book I does not cite them): `Form.JointPotentialDemo.two_slots`, `Form.JointPotentialDemo.supply_needed_not_written`,
`Form.JointPotentialDemo.idle_routes`.  Scope: `Cascade.askScoped`, `Cascade.askScoped_reply`,
`Cascade.Answer.polarCatalogue`, `Cascade.Answer.admissible_keepPremises_iff`, `Cascade.askCellScoped`,
`Cascade.askCellScoped_reply`, `Cascade.askCellScoped_listed`, `Cascade.askCellScoped_unlisted`, `Cascade.askCellScoped_unclassifiedAlong`, `Cascade.askCellScoped_listed_covered`.  Counting: `Cascade.DescriptionCount.possibleCount_interval`,
`Cascade.DescriptionCount.Examples.interval_wrong_when_coupled`.
Further declarations of this chapter, not cited above: `Cascade.Reference.run_which_reason`, `Cascade.ask_joint_answers_iff`,
`Cascade.ask_joint_repackage`, `Cascade.standins_answers_agree`, `Cascade.strict_request_answer_directed`,
`Cascade.strict_which_answer_directed`.

---

## Scope and limits

* No physical fact is established; "where" is not settled by design — grouping, occurrence incidence, positions, routes and
  overlapping correspondences each answer part of it.
* No set of operations here is claimed to generate the rest.  No temporal identity, state change, causal law, role or type system.
* Interpretation choices are left to supplied meanings: which lift a relation between wholes means; whether a joint is a bearer or a
  blob; whether an unrealized combination is impossible; what "where" needs.
* An answer over a generated classification speaks of the listing as well as the classification; the listing marker says which, and names the bearers the classification places in no class of a perspective that the question, its constraints or its
  definitional laws read.  The
  marker is conservative: it reads every candidate of the input.  The generated organization is the cell organization over its
  listed bearers up to isomorphism when every class is tagged with an existing perspective; without that the isomorphism can fail
  (shown for one instance).  Product meaning is proved for product presentations partitioned at the root only.
* The procedures over organizations certify answers on their classes; coverage is not a bound on cost, and no efficiency theorem is
  claimed for the general evaluator or the relevance closure.
* The profile criterion is exact for the grammar of all facts about a view and for finite grammars closed under conjunction.
* Laws constrain classifications only; in the landing cases the landing is fixed by assembly premises that read the classification,
  not by a law supplying a connection.
* A section is sufficient, not necessary, for route-conservative splits; conservativity itself is characterized jointly and question
  by question.
