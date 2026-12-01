# Reference 7 — Typed accounts, joint inquiry, supplied meanings and adequacy

Classification as its own question, answered by an explicit evidence policy; one joint family for open
structure, reference and attributed claims; membership as an interpreted coordinate; legitimate variation;
and the adequacy of supplied meanings — the listed standard, the question-relative standard on the
potential-admission stratum, representation independence, the supply a question needs, culprits and
latitude, and the global audit (Book I, §14).

## 7.1 Typed accounts

<!-- BEGIN GENERATED: moduledoc Form.Types -->
### Form.Types — requirement assessment and explanation viability, without encoding inability as
falsity

No domain standard is asserted here: requirements are *supplied* data.
The classification layer (type hypotheses, roles, classification evidence, and the four
explanations of a discrepancy) is `Form.Typed`, built on this module.

#### Requirement assessment (`assessReq`)

A requirement is a bounded route question over declared referents (a list of acceptable targets
expresses a disjunction).  Its assessment keeps apart:

| outcome | meaning |
|---|---|
| `satisfied` / `mismatch` | every completion answers yes / no, and there is one (`assess_satisfied`, `assess_mismatch_represented`: a nonconforming instance stays represented) |
| `unresolved` | completions answer both ways (`assess_unresolved`) |
| `inconsistent` | the observations admit no completion (`assess_inconsistent`) |
| `inapplicable` | the requirement names a referent that is not declared in this candidate |
| `malformed` | the declarations are not well formed (nothing is assessed) |
| `unassessed why` | **inability to evaluate**, not inapplicability: an endpoint's existence is unsettled, or an alternative is outside the supported class |
| `refused` | the node budget or splitting fuel was exhausted (a resource refusal) |

#### Viability of an explanation (`Viab`)

`viable` needs a **witness** (a completion), `excluded` needs a proof that no completion
qualifies, and anything not decided here is `unassessed` — never `excluded`.  An inconsistent
observation family is `emptyFamily`, never a viable alternative.  The evidence-policy outcomes
`established` and `ruledOut` are produced only by the classification layer (`Form.Typed`) and are
never read as structural statements.

* `viabJoint P reqs` — can all positive route requirements hold **jointly**?  Exact, with the top
  completion as the joint witness (`viabJoint_viable`, `viabJoint_excluded`): every completion maps
  into the top, so if any completion satisfies all requirements the top does.  An empty
  requirement list is viable only when the family is nonempty.
* `viabNo P r fuel budget` — can requirement `r` fail?  Decided through the budgeted exact
  alternatives (`viabNo_viable`, `viabNo_excluded`); a refusal or an unsupported alternative is
  `unassessed`.
<!-- END GENERATED: moduledoc Form.Types -->

<!-- BEGIN GENERATED: moduledoc Form.Typed -->
### Form.Typed — type hypotheses over partially known bearers: specialization, role evidence,
classification assessment, conformance, the four explanations, and generalization

Type interpretations (`Interp`, holding every `TypeSpec`) and classification facts (`ClassFact`)
are **supplied** data; no equipment taxonomy or norm is asserted.

#### Three things kept apart (`Account`)

* `obs` — the **observation presentation**: observed bearers, containment, scope and evidence;
* `hyps` — **classification hypotheses** (`Hyp`): bearer `c` is proposed to be of the interpreted
  type named `t`, with the type's role slots bound to referent names.  A hypothesis carries **no
  type content of its own**: roles, criteria and requirements are read from the supplied
  interpretation, so a hypothesis cannot weaken the criteria that would refute it;
* `cls` — **classification evidence** (`ClassFact`), e.g. a nameplate.

#### Checked operations

* The **type-specific view** (`Hyp.viewC`) exposes unobserved role referents as open parts of the
  bearer with unsettled existence — only when the bearer's interior is open (`exposeC`).  For a
  point or a closed whole it is refused: adding a member would be an interior revision, not an
  unfolding.  When it exists, the view adds no observation (`viewC_fieldA`).
* **Role adoption** (`Pres.adopt`) brings the role referent into the observations either as an
  **observed part** of the bearer (`inside = true`: the containment is supplied as observation;
  checked exposure) or as a **fresh top-level referent** (`inside = false`: containment is not
  claimed; `introduce`, a pure unfolding `fieldA_introduce_eq`).  The type's mereology is never
  imported silently; it does not survive withdrawal unless it was itself observed.
* **Classification assessment** (`assessType`) checks well-formedness and consistency of the
  observations first (`emptyFamily`), evaluates classification criteria three-valuedly (a
  criterion that cannot be evaluated is `unassessed`, never "not failed"), and never reads the
  account's hypotheses (`assessType_hyps`).
* **Misclassification** is `viable` only with a witness: a supplied competing hypothesis — another
  interpreted type that the interpretation declares **incompatible** (`Interp.excl`), not a
  generalization either way — of which the bearer may be an instance (`clsPossible`: its
  classification criteria jointly possible, its evidence not refuting it; conformance to its
  requirements is not required) (`explMisclassified_viable`; `excluded` is
  `explMisclassified_excluded`).  A possible alternative classification without a declared
  incompatibility is reported as such (`msgAltOnly`), not as misclassification.

#### Joint witnesses, propagated statuses and bearer admission

* **Typed nonconformance needs one type-consistent witness** (`explNonconforming_viable`): a single
  completion of the view in which the type's necessary classification criteria all hold **and**
  the selected conformance requirement fails, under classification evidence that does not refute
  the type (`supported` or `unresolved`).  It is decided by `Pres.viabNoGiven`; a combination the
  extremal completions cannot decide is `unassessed`, never `viable`.  The positive counterpart
  (`explUnobserved`) likewise asks, under the same classification gate, for one completion in which
  the criteria and the requirement hold together (exact, `viabJoint`; a role referent of unsettled
  existence may be realized by that witness, whereas nonconformance requires settled endpoints).  The
  marginal question — whether the requirement alone may fail — is the separate procedure
  `reqMayFail` / `Pres.viabNo`, at its own scope.
* **Classification statuses are propagated** by every explanation that is about the hypothesized
  type (`explNonconforming_inconsistent`, `explNonconforming_unassessed`,
  `explUnobserved_inconsistent`): inconsistent or unassessed classification never becomes a viable
  explanation, and a refuted type makes conformance explanations inapplicable.  Contradictory
  evidence about a variant — both ways, or positive evidence against criteria that cannot hold — is
  `unassessed`, not `ruledOut` or `excluded`.  An interpretation that declares a supplied pair both
  incompatible and a generalization is reported (`msgContradictoryInterp`), not silently dropped.
* **Bearer admission** (independent of exposing roles): a hypothesis about an undeclared bearer may
  be recorded in an account (`specialize` does not check), but it receives **no view, adoption or
  verdict**: `viewC` and `adopt` refuse it, and `assessType`, `assessConf`, `reqMayFail`,
  `clsPossible`, `explConformingAlt`, `explUnobserved`, `explNonconforming` report it `inapplicable`
  (`viewC_bearer`, `assessType_bearer`).  **Existence policy:** a classification verdict presupposes
  the bearer, so a declared bearer whose existence is unsettled is `unassessed` until existence
  evidence is supplied.  A declared **point** may be typed when no undeclared role referent must be
  exposed: an open interior is required only for exposure.
* Generalization checks (`Interp.genB`) are **direct** declarations only; no transitive closure of
  the supplied generalizations is constructed in this layer (the joint family of `Form.Joint`
  uses the closure, `JInput.genStar`).

#### The progression (exercised in `Form.TypedDemo`)

specialize → view (role unsettled; its requirement `unassessed`) → role evidence → role question
admissible → requirement assessed (violating instance stays represented) → classification assessed →
explanations → classification evidence → replace / withdraw / generalize (observations survive).
<!-- END GENERATED: moduledoc Form.Typed -->


## 7.2 Joint inquiry

<!-- BEGIN GENERATED: moduledoc Form.Joint -->
### Form.Joint — one inquiry over open structure, uncertain reference, attributed claims and
modeled type membership

#### The joint family

A **joint situation** `JSit` fixes three things at once:

* `ref` — for every description, its referent (a declared referent of the presentation) or none;
* `G` — a completion of the open presentation (any number of undeclared members and leaves);
* `v` — values of attributes and of modeled type membership (and of slot instances).

`JAdm J s` (declarative, never defined from a procedure) requires:

* **reference** from the supplied candidate lists (`candOf`, as `Cascade.Reference.InputA.candOf`);
* **denotation implies existence in the completion** (`exist`): a description that refers to `x`
  forces `x` to have a leaf.  Reference and structure are therefore correlated in one situation;
* the completion conditions of the presentation (`comp`);
* every **report** under its **treatment** (`rep`): the source's `Cascade.Policy` decides whether
  the claim *constrains* (`strict`), is *qualified* by denotation (`ifDenotes`), or is merely
  *recorded* (`record`); a source listed in `rejected` has its reports *rejected* (recorded,
  imposing nothing).  Claims may concern an attribute, a referent-level connection, identity of
  two descriptions' referents, or a classification;
* supplied joint **constraints** (`cons`);
* **type content** for the supplied typing entries (`typ`, see `Form.Member`): membership
  implies the type's necessary conditions, sufficient conditions imply membership, types declared
  incompatible (or specializing incompatible types) exclude each other, and membership is
  inherited along the closure of the declared generalizations (`genStar`, `genStar_iff`;
  every declared supertype needs its own typing entry, `needs_nil_inherit`).

A question `⟨pre, body⟩` over descriptions has one answer per situation (`jAns`) and the joint
verdict `jVerdict` is the core's `Verdict.ofPoss` of the possible answers.

#### The procedure and its correctness

`jointAsk` enumerates the reference assignments drawn from the candidate lists (finite; the
correlations are kept because each assignment is evaluated together with its own completions),
translates the constraints and the question into the engine's formulas for that assignment
(`trF`, `consLf`; `JAdm_iff`, `trF_correct`), and decides each by `Form.Pres.sat`.  It returns
`malformed` for malformed declarations or a malformed question (`wf`, `qOK`), naming every failing
check (`malformedReasons`; `malformedReasons_nil_iff`: there is nothing to name exactly when both
are well formed).  Well-formedness includes that **every supply is attached and unambiguous**
(`namesChecks`, `bindingsOK`, `policyChecks`, `interpChecks`, `rolesChecks`): candidate lists are
nonempty; meanings, contracts, type content, interpreted types, policy sources, typing entries per
bearer and type, declared generalizations per pair of types, and role slots per entry are unique,
so no supply is chosen by list order; every report's source has a policy or is rejected, and every
rejected source has a report, so no report is treated by a default; incompatibilities and
generalizations relate two different interpreted types, with slot maps between their slots; type
content, classification claims, questions and the memberships supplied content reads name
interpreted types, and content reads only roles that are slots of its type; role bindings fit the
type's slots, and bindings of one bearer agree on every pair of slots identified by a chain of the
declared slot maps that apply to that bearer — maps out of its types and their declared supertypes,
in either direction (`sameSlot`, proved to compute exactly that identification, `sameSlot_iff`).  A legitimacy question built by
`legitJF`/`unexcusedJF` carries the marker `JF.disputes t r V`, so on every route `qOK` checks
that `r` is a requirement of `t` and that the variation records `V` are well formed (`reqOK`,
`varOK`): a record is never silently dropped.  Otherwise the procedure returns `blocked` with the
missing or unusable items (`needs`) — a slot without a meaning, a meaning that cannot be
instantiated at an instance the engine reads, a role reading or type content that cannot be
instantiated, every membership atom of the formula the engine evaluates (question, constraints and
the meanings they use, role content, reports including classification claims, type content)
without a typing entry, every declared supertype of such a type or of a typed type without an entry
for the same bearer (`supNeed`: the whole chain at once), and every slot left unbound although the
interpretation identifies it with a bound slot of the same bearer (`slotBinding`).  A membership
read for a type whose slot maps would identify roles the bearer's bindings give different referents
is named as such (`noCoherentEntry`): no entry for that type could be supplied, and the reading is
not answered.  Otherwise the procedure returns the verdict, which is **exactly** `jVerdict` (`jointAsk_eq`).  Obligations concern the whole input,
not only the question: every typing entry's content enters the evaluated formula and can empty
the family, so a missing supertype entry blocks every question.  **Supply
completeness is proved, not asserted**: when `needs` is empty, no slot instance or role reading
the engine reads falls back to a default (`needs_nil_slot`, `needs_nil_role`), every membership
of the formula the engine evaluates has type content (`needs_nil_mem`; that formula is exactly
what `possRho` decides, `possRho_eq`, `possRho_atoms`), every slot identified with a bound slot is
bound, the content of every typing entry instantiates
(`needs_nil_typing`), and membership is inherited along the whole declared generalization closure
(`needs_nil_inherit`).
The open interior is never capped: each assignment is answered over the presentation's full
completion family by the exact engine of `Form.Witness`.
<!-- END GENERATED: moduledoc Form.Joint -->

<!-- BEGIN GENERATED: moduledoc Form.JointBridge -->
### Form.JointBridge — recovering the core and open presentations on their overlaps with the joint
family

The joint family of `Form.Joint` has two overlaps with simpler settings: open presentations
(`Form.Pres`) and the core (`Cascade`).  On each, that setting's answers are recovered by theorem,
with the identity and attribution information carried — not only a route question.

* **Open presentations.**  Descriptions that each name one settled referent, with no
  reports: the joint verdict of a route question is the presentation's own exact verdict
  (`form_overlap`), and where `Form.Pres.ask` decides, it agrees (`ask_agrees_determined`,
  `ask_agrees_underdetermined`, `ask_agrees_noAdmissible`).
* **The core.**  A core input with no constraints (laws only define predicates outside the
  fragment), questions in the reference/attribute fragment (`denotes`, `refIs`, `coref`, `attrIs`,
  connectives), and a presentation that can realize every candidate's existence at once
  (`Realizable`): the joint verdict is `Cascade.semanticAnswer` (`core_bridge`), hence what
  `Cascade.Reference.run` computes on admitted inputs (`core_bridge_run`).  The candidate lists, co-reference and the three report
  policies carry over unchanged.  (`core_bridge` is stated on the joint verdict.  The joint
  *procedure* additionally requires an explicit policy for every report source, where the core
  defaults an unlisted source to `record`: such a core input is answered by `Cascade.Reference.run` and
  refused as malformed by `jointAsk` until the policy is supplied.)  The core example "reference +
  testimony under the three policies" (`Cascade.Examples.Inference.testimony_run`) is recovered
  verdict for verdict in `Form.JointDemo` (`Form.Joint.testimony_recovered`).

The bridge does not claim that the core's Harel organization, constraints or laws embed into the
joint family; they are outside the fragment.  A core input whose candidates the presentation
cannot all realize (`Realizable` fails) has the core's free existence and the joint family's
structural existence apart — that difference is a semantic one, not a translation error.

**Not recovered.**  Each overlap carries one side of the joint family: the presentation side has
single settled candidates and no reports, and on the core side the presentation is irrelevant to
the fragment's formulas.  No case in which uncertain reference and structure *interact* is
recovered by theorem from another procedure: the core's `reaches` under uncertain reference (over
a Harel organization) and the route stand-ins of `Cascade.Standin` / `Cascade.Standin.Handoff` are outside both
overlaps.  For such inquiries the joint family's correctness rests on its own declarative
semantics and the exactness theorem `JInput.jointAsk_eq`, not on agreement with another
procedure.
<!-- END GENERATED: moduledoc Form.JointBridge -->

<!-- BEGIN GENERATED: moduledoc Form.Member -->
### Form.Member — modeled type membership in joint situations, connected to assessment

#### Membership as a component of the situation

`Form.assessType` is an **explicit evidence policy**: a decision table over supplied
classification facts and the status of necessary criteria, with no completion-level membership
predicate.  This module supplies an **independently interpreted** membership.

In a joint situation (`Form.Joint.JSit`) the valuation component `v.mem b t` is the **modeled
membership** of referent `b` in type `t`.  It is not computed by any assessor.  What constrains it
is supplied content, stated declaratively in `JInput.typingOK`:

* **necessary conditions**: membership implies the interpretation's classification criteria of
  `t` and the supplied further conditions `TypeDef.nec`, read through the entry's role bindings,
  (the agreement of a bearer's bindings on the roles the declared slot maps identify is a
  well-formedness condition, `JInput.bindingChecks`);
* **sufficient conditions**: `TypeDef.suff` implies membership;
* **generalization** along the closure of the supplied generalizations (`JInput.genStar`,
  `genStar_iff`), and **incompatibility** inherited downward along it (`JInput.exclStar`),
  between types of the same bearer.  Every declared supertype of a typed type needs its own typing
  entry for the bearer (`JInput.needs` names it otherwise), so the supertype's content is imposed
  too and membership is inherited along the whole closure (`needs_nil_inherit`);
* **classification evidence** is an attributed claim (`Claim.cls`) under its source's treatment:
  a trusted source *constrains* membership, a recorded or rejected source imposes nothing.

So necessary criteria are not sufficient (`Form.JointDemo.criteria_hold_without_membership`), a member can violate a conformance requirement (requirements are not
membership conditions), and a supported policy outcome is not membership.

#### Raw and restricted families

The **raw observational family** (`rawOf`) is the joint family without classification evidence
(classification *reports*; supplied joint constraints are assumptions of the input, not
classification evidence, and are kept).
The family with the evidence is exactly the raw family intersected with the evidence's treatment
(`restricted_iff`); evidence from recorded or rejected sources does not restrict at all
(`untrusted_cls_inert`).  `clsWarrant` lists each classification claim with the treatment that
warrants (or does not warrant) the restriction.  Nothing is deleted from the raw family to make a
hypothesis verify itself: if trusted evidence contradicts the observations and type content, the
restricted family is empty and the status is `emptyFamily`, never `established`.

#### Membership status and explanation questions (exact)

`memAssess J d t` reads the joint verdict of `⟨denotes d, member d t⟩`: `established` (a member
wherever `d` refers), `refuted`, `unresolved` (both occur), `neverRefers`, `emptyFamily`, with
characterization theorems; malformed declarations and missing type content are reported, never
read as a status.  `exists_` decides whether some admissible situation satisfies a joint formula,
exactly (`exists_true_sound`, `exists_false_sound`: each answer is proved to mean what it says);
the explanation questions below use it,
so a member violating a requirement with an uncertain criterion and an uncertain requirement is
**decided**, not left unassessed (contrast `Form.Pres.viabNoGiven`, `jointLeaf_y_certain`).
<!-- END GENERATED: moduledoc Form.Member -->

<!-- BEGIN GENERATED: moduledoc Form.Variant -->
### Form.Variant — legitimate variation relative to the disputed requirement

#### The semantic target

The conforming-alternative row of `Form.explain` asks whether the bearer may be of another
type conforming to *that* type's own requirements; it does not read the requirement in doubt
(`Form.explain_conformingAlt_indep`).  This module answers the stronger, requirement-specific
question: **why may this particular requirement be departed from?**

A supplied **variation structure** (`Variation`) is attached to a type `t` **and to one of its
requirements, by label**.  Each clause states one way the departure can be legitimate, with an
explicit meaning:

* `notApplicable cond` — the requirement applies only where `cond` holds: in a situation where the
  bearer's `cond` fails, the requirement does not bind;
* `replacedBy v q'` — for members of the declared variant type `v` (a supplied specialization of
  `t`: `genStar v t`), the requirement is replaced by the corresponding requirement `q'`;
* `permits cond q'` — where `cond` holds, the requirement is relaxed to `q'`.

`LegitimateDeparture J V s d t r` (declarative) holds in a joint situation `s` when the referent of
`d` is a member of `t`, **the disputed requirement `r` fails** for it, and some clause supplied for
`(t, r.label)` holds, with the variant's membership read in the same situation.  The bearer, its
classification, the proposed variant, the disputed requirement and the applicable conditions are
therefore connected in one situation.  `legitJF` is its formula (`legit_iff`).

#### Explanations (exact, possibly coexisting)

`varExplain` decides, each over the joint family and each with an admissible witness when viable:

| row | question |
|---|---|
| `legitimate` | some situation is a legitimate departure from `r` |
| `unexcused` | some member departs from `r` with no supplied clause holding (actual nonconformity) |
| `misclassified` | some situation departs from `r` with the referent not a member of `t` (the focal classification is false there; no classification claim is read) |
| `conformingElsewhere v` | the referent may be a member of another type `v` conforming to `v`'s own requirements — the requirement-independent question of `Form.explain`, included for contrast |

The rows need not exclude one another.  A legitimacy result depends on the disputed requirement:
with no clause supplied for `r` no departure from `r` is legitimate (`legit_needs_clause`), and a
legitimate departure is a departure (`legit_departs`).  The table is refused, not decided — with
every reason named at once, the declarations' and the legitimacy question's (`whyMalformed`) — when
the declarations are malformed, when the disputed requirement is not a requirement of `t` with a
unique label (`reqOK`), or when the records are ill-formed (`varOK`: a record naming an
uninterpreted type or a requirement label that is not exactly one of the type's requirements, or a
replacing type that is not a declared specialization); and — row by row, as `blocked` with the
missing items named (`XStat.blocked`) — when a role reading of the requirement or of a clause
cannot be instantiated (an unbound role slot is a missing supply, never a failure).

**Scope of the checks.**  The requirement and record checks bind to the legitimacy questions built
by `legitJF` and `unexcusedJF`, which carry the marker `JF.disputes t r V` naming the records the
formula was built from.  A formula written by hand with the same body and no marker is an ordinary
joint formula: it is answered exactly, but it is not certified as a legitimacy question.  Requiring
a replacing type to be a declared specialization of the record's type is a deliberate restriction
(a `replacedBy` clause then reads as "this kind of `t`"); a cross-cutting alternative can be stated
with `permits` and a membership condition.
<!-- END GENERATED: moduledoc Form.Variant -->


## 7.3 Adequacy of supplied meanings

<!-- BEGIN GENERATED: moduledoc Form.Adequacy -->
### Form.Adequacy — adequacy of supplied domain meanings for an inquiry

#### What is analyzed

A question may use **domain slots** (`JF.slot name Ds`: e.g. "drains to", "vents to") — words whose
meaning is not part of the formal vocabulary.  Two kinds of supply are distinguished:

* a **meaning** (`Meaning`): one concrete interpretation of the slot as a formula over its
  arguments (what the evaluator uses);
* a **contract** (`Contract`): what *any* faithful meaning must satisfy, as a lower and an upper
  bound (`lo ⇒ slot ⇒ hi`), supplied by whoever is entitled to say what the word means.

Detection of missing formal names (`JNeed.meaning`) is the first, syntactic stage.  This module goes beyond it with two **semantic adequacy
targets**, stated over the joint family and independent of any procedure:

* `Faithful q` — in every admissible situation, at every slot instance the question uses, the
  supplied meaning lies within its contract;
* `MeaningInvariant q` — in every admissible situation, **any two** interpretations of the slot
  instances within their contracts give the question the same answer.  The distinctions the
  contract leaves open are irrelevant to this inquiry.

#### The check and its guarantees

`adequacy` returns one of these pairwise distinct outcomes:

| outcome | meaning |
|---|---|
| `malformed` / `blocked` | malformed declarations or question; a missing meaning, type content or binding (syntactic stage) |
| `constraintSlots names` | a joint constraint uses a domain slot: the admissible family would itself depend on the meaning being assessed, which this analysis does not cover (`Form.JointSlots` does); outside its scope, never adequate here |
| `noContract names` | a slot without a contract: adequacy cannot be assessed |
| `unusableContract ps` | a supplied contract does not instantiate at these slot instances (it names an argument position the instance lacks): unusable supply |
| `blocked` (again) | a contract bound reads a membership without supplied type content (`contractNeeds`) |
| `unfaithful names` | the supplied meaning is present but violates its contract in some admissible situation (`adequacy_unfaithful`) |
| `unresolvedMeaning names` | contract-compatible interpretations answer differently in some admissible situation, so this pointwise test cannot certify the verdict (`adequacy_unresolved`); the completion-relative criterion of `Form.JointSlots` still certifies some such questions (`Form.JointSlotsDemo.jbq_routes`) |
| `adequate v` | `Faithful` and `MeaningInvariant` hold, and `v` is the joint verdict (`adequacy_sound`) |

**Sufficiency** (`meaning_independent`): if the inquiry is meaning-invariant, *every* interpretation
within the contracts — any predicate on situations, not only the supplied formula — yields the
same verdict.  So an `adequate` verdict does not depend on how the open part of the meaning is
resolved.  An `underdetermined` adequate verdict is genuine underdetermination of a fully
interpreted question; `noAdmissible` is inconsistent evidence; `unresolvedMeaning` is a refusal of
the pointwise test for want of meaning, which can be conservative (`Form.JointSlotsDemo.jbq_routes`).
The three are never conflated.

**Supply completeness.**  When the check decides (`unfaithful`, `unresolvedMeaning`, `adequate`),
every slot instance the question reads, under every reference assignment drawn from the candidate
lists (all the assignments `badLf` and `boundsLf` are evaluated at), instantiates both its meaning
and its contract, and every membership read by a contract bound has type content
(`adequacy_supplied`): no default of `slotSupplied`, `badLf` or `boundsLf` is used.

**Scope.**  Domain slots may occur in the question; the joint constraints must be slot-free
(`slotFree`), so that the admissible family does not depend on the meanings whose adequacy is
assessed.  The names reported with `unfaithful` and `unresolvedMeaning` are the slots of the
question: the checks are joint over all its slot instances and do not attribute the failure to one
slot.  `faithful_invariant_of_exact` gives an intelligible sufficient condition that needs no
search: every instance the question can use has an exact contract equal to its supplied meaning.

This does not invent physical laws from a word: meanings and contracts are supplied.  What is
constructed is the mechanism that decides whether what was supplied suffices for this inquiry; it
operates on supplied interpretations.
<!-- END GENERATED: moduledoc Form.Adequacy -->

<!-- BEGIN GENERATED: moduledoc Form.Progress -->
### Form.Progress — from an unsupported inquiry to an exact computable verdict

#### The route

`progress J q` is **supply checks, then an exact case split and an exact witness search**, in one
pass; each stage either passes or names what is missing:

1. **well-formedness** of the declarations and of the question (`malformed`);
2. **formal supply** — every slot has a meaning that instantiates where it is read, every
   membership read (directly or through a role reading, a slot meaning, a report or type content)
   has type content, every declared supertype of a typed type has its own entry, every role
   reading and every entry's content can be instantiated, and every slot identified with a bound
   slot is bound (`obligation`, the `JNeed` list).  The list may also name a membership reading for
   which no coherent entry could exist (`JNeed.noCoherentEntry`): an impossibility, labelled as
   such, not a supply to provide;
3. **adequacy of the supplied meanings** — slot-free constraints (`constraintSlots`), contracts
   present and usable at every instance (`contractObligation`, `unusableContract`), type content
   for memberships read by contract bounds (`obligation`), meanings faithful, inquiry invariant
   under the contracts (`unfaithful`, `unresolvedMeaning`; `Form.Adequacy`);
4. **exact evaluation** — reference assignments × the exact one-shot preparation of the
   presentation × the canonical-witness search (`Form.Witness`), returning the joint verdict.

#### Entry conditions and the guarantee

The entry conditions are properties of the inputs and supplies, stated without reference to the
procedure: well-formed declarations and question; no missing or unusable formal supply; slot-free
constraints; a contract for every slot the inquiry uses, usable at every instance
(`ContractsUsable`), with type content for the memberships its bounds read; faithful meanings; a
meaning-invariant inquiry.  **Under these conditions the route reaches the exact verdict** (`progress_reaches`), and
conversely it reaches a verdict only under them (`progress_verdict_iff`), so the conditions are
exactly the route's domain.  The last two are semantic and are decided by the same exact engine;
`entry_of_exact` and `entry_of_slotless` give sufficient conditions that need no search (every
slot instance has an exact contract equal to its meaning; or the question uses no domain slot).
Nothing assumes that observations arrive or that the answer is determined: an `underdetermined`
verdict is a successful computation.

#### What preparation preserves and what evidence restricts

* **Field-preserving preparation** (no information added): the reference split
  (`refSplit_exact`), the presentation's one-shot alternatives (`Form.Pres.resolveAlts_exact`,
  `prep_alts_preserve`), the representation change to the engine's formulas
  (`JInput.trF_supplied`, `JInput.JAdm_iff`) and the canonical-witness reduction
  (`Form.Pres.sat_iff`).  The verdict after preparation is the joint verdict (`jointAsk_eq`).
* **Restricting evidence** (information added): an added report restricts the family to the
  situations satisfying it under its treatment (`addReport_iff`); an added joint constraint
  restricts to the situations satisfying it (`addConstraint_iff`); presentation evidence is an
  exact intersection (`Form.Pres.observePresent_iff`, `observeAbsent_iff`, `establish_iff`).

#### The finite measure

There is no fuel and no iteration in the route (the supply checks' finite searches — the
generalization closure and the slot identification — are proved exact, `genStar_iff`,
`sameSlot_iff`): the guarantee rests on the sufficiency theorem above, not on a
search bound.  The sizes of the enumerations involved are stated separately: the number of
reference assignments is the product of the candidate counts (`refChoices_length`); the number of
presentation alternatives is the product of the choice counts (`Form.Pres.resolveAlts_length`);
on one alternative the search examines at most `2 ^ (number of free atoms)` assignments
(`assignments_length`) and, per assignment, the product over positive atoms of their shape
counts (`shapeCombos_length`), each bounded by `shapesOf_route_length_le` / `shapesOf_ex_length_le`.
These are bounds on the enumerated lists, proved one by one; no single theorem bounds the total
work of `progress`, and none is a machine-time bound.
<!-- END GENERATED: moduledoc Form.Progress -->

<!-- BEGIN GENERATED: moduledoc Form.JointSlots -->
### Form.JointSlots — joint constraints that read domain slots: locality, the listed stratum, and its
exact adequacy procedure

This module holds what every adequacy standard for joint constraints that read domain slots
shares, and one standard that is **restricted**: the listed stratum, read off the constraint list
as written.  Book I's standard is `Form.JointPotential`, which agrees with it wherever the listed
contract finds the supplied meaning faithful (`Form.Joint.JInput.crAdequate_iff_listed`).

#### Which readings an answer must survive

A domain slot is supplied by one **meaning** — a formula `SF Arg` over its arguments,
`Form.Joint.JInput.meaningOf` — and a **contract**, lower and upper bounds that are formulas too.
Under the supplied meaning the joint verdict is defined (`Form.Joint.JInput.jVerdict`).  Whether
it is an answer about the building depends on the other meanings the contract permits: the
standard is **completion-relative** (`Cascade.Answer.Readings.Space.Relative`), any reading of the
slot instances within their contracts at every member of a stratum, possibly different at different
members.  The supplied meaning is one such reading, a **rule**: one formula evaluated member by
member (`ruleReading`).  A rule can have different extensions at different members; it sees a
member only through its completion and valuation, never through reference (`ruleReading_factors`).

#### Locality and the slot-free conditions

A joint formula reads the reading only at its own instances (`jholdsS_local`); a slot-free formula
reads none (`jholdsS_slotFree`).  `Base` is the conjunction of the conditions of joint
admissibility that read no slot as written — reference from the candidate lists,
denotation-implies-existence, completion, reports under their treatments, type content, and the
constraints without `.slot`; it mentions no meaning and no contract (`base_supply`).  Admissibility
is `Base` together with the constraints that read a slot (`JAdm_iff_base`), and under any reading
(`base_cons_iff`).  When two constraint lists hold together under every reading, the admissible
family and the answers under every reading are the same, and so is the joint verdict
(`listed_repackage_family`, `listed_repackage_field`, `repackage_jVerdict`).

#### The listed stratum (a restricted standard)

`listedSpace J q` takes `Base` as the stratum and asks a reading to lie within its contracts at
every slot instance read there, by the question or by a constraint (`readInsts`).
`ListedSuppliedRelative q`: the supplied reading is one of its relative readings;
`ListedAdequate q v`: every relative reading gives `v`.  Both are needed: `ListedAdequate` alone
holds for every `v` when no reading is relative, and an invariant space can still give the supplied
reading, when it is not relative, a verdict no relative reading gives
(`Form.JointSlotsDemo.self_filtering_rejected`).  With the supplied reading relative, some verdict
is adequate iff the space is invariant, and that verdict is the joint verdict
(`exists_listedAdequate_iff`, `jVerdict_of_listedAdequate`).

This stratum depends on the wording of the constraints: a constraint that mentions a slot anywhere
is kept out of `Base` whole, so a slot-free conjunct packaged with a slot atom does not narrow it,
while the same conjunct listed separately does; and a slot mentioned without effect is still
checked.  Two lists that hold together under every reading can then differ in whether the supplied
meaning is relative on the listed stratum (`Form.JointSlotsDemo.packaging_listed`).

#### The listed procedure

`listedAdequacy` checks well-formedness and supply over every slot the question and the constraints
use, the faithfulness of the supplied meaning on the listed stratum (`listedUnfaithfulB_iff`), then
decides the exact criterion `Cascade.Answer.Readings.Space.invariant_iff` by expanding, per
reference assignment, the `2 ^ k` assignments of the `k` slot instances read
(`listedPossibleB_iff`, `listedForcedB_iff`, `expansion_length`).  It answers iff the supplies are
complete, the supplied meaning is faithful on the listed stratum and invariance holds
(`listedAdequacy_answers_iff`, `listedAdequacy_decides`); an answer is the joint verdict
(`listedAdequacy_sound`); an unresolved meaning names the contested answers
(`listedAdequacy_unresolved`).  Wherever Book I's slot-free route `Form.Joint.JInput.progress`
reaches a verdict, `listedAdequacy` reaches the same verdict (`listedAdequacy_of_progress`), and that
verdict is adequate by Book I's own `meaning_independent` (`progress_listedAdequate`), with the
supplied reading relative (`progress_listedSupplied`).  Its supply gate (`Supplied`) reads the lists
as written: a meaning and a contract for every slot mentioned.  `Form.JointPotential` asks only for
the supplies of the instances a question needs, and shows that the written gate implies them
(`Form.Joint.JInput.neededSupplied_of_supplied`).  The expansion helpers (`selLf`, `withinLf`,
`slotConsLf`, `ansIs`, `assignOf`) and the diagnostics' formulas (`badLf`, `openLf`) are shared.
An unfaithful outcome names the culprits — the instances read at which the supplied meaning leaves
its contract at a member of the stratum (`listedAdequacy_unfaithful`); an unresolved one names the
instances read whose contract leaves the reading open.  There is no allowance and no bound on total
work.
<!-- END GENERATED: moduledoc Form.JointSlots -->

<!-- BEGIN GENERATED: moduledoc Form.JointPotential -->
### Form.JointPotential — adequacy of joint answers, independent of how the constraints are written

#### The principle

A joint question whose constraints read domain slots has a verdict under the supplied meanings
(`Form.Joint.JInput.jVerdict`).  Whether that verdict is an *answer* depends on the other meanings
the contracts permit.  The standard must not depend on how the constraints happen to be written:
two constraint lists that hold together under **every** reading of the slot instances
(`ConsUnder`, the hypothesis of `crSpace_repackage`) must give the same adequacy, and the same
adequate answer.  A procedure may still differ in cost between two such lists; the standard may not.

#### The potential-admission stratum

A member is **potentially admitted** (`Potential`) when it satisfies every condition of joint
admissibility other than the constraints — reference from the candidate lists, denotation implies
existence, completion, reports under their treatments, type content — and *some* reading of the
slot instances satisfies every constraint there.  By definition it is the union, over all readings,
of the members each reading admits; it mentions no meaning and no contract (`potential_supply`).  It
contains what the supplied meaning admits (`jAdm_potential`), so faithfulness judged on it is never
judged on a family the supplied meaning has filtered.

The hypothetical readings are unrestricted.  They are not required to honour the contracts: a
contract-respecting projection can exclude members that the supplied meaning admits, and then a
verdict certified on it need not be the supplied verdict
(`Form.JointPotentialDemo.restricted_projection_misses`).

**What decides.**  Any stratum between the potential stratum and the members meeting the other
conditions (`Frame`) gives the same faithful readings and the same answer fields
(`stratum_insensitive`): at a member no reading admits, no instance is essential and nothing is
admitted.  The choice that separates this standard from the listed one of `Form.JointSlots` is where
faithfulness is required — at the instances essential at a member (`WithinEss`), not at the
instances the constraints read as written.  The potential stratum is the least base for which this
holds.

#### Which instances a reading must respect

An instance `p` is **essential** at a member `s` (`Essential`) when two readings that differ only at
`p` give `s` different contributions — one admits `s` and the other does not, or both admit it with
different answers (`SameOut`).  Readings that agree at every essential instance give the same
contribution (`sameOut_of_agree_essential`); an essential instance is read by the question or a
constraint (`essential_mem`).  A reading is **within the contracts** at `s` when it lies between its
contract's bounds at every instance essential there (`WithinEss`).

#### The reading space and the guarantee

`crSpace J q` (`Cascade.Answer.Readings.Space`): the stratum, within-the-contracts at the essential
instances, the constraints, the answer.  `SuppliedRelative q`: the supplied meaning is within its
contracts wherever it matters on the stratum.  `CRAdequate q v`: every completion-relative reading
gives `v`.  The supplied reading's verdict is the joint verdict (`jVerdict_eq`); with it relative,
some verdict is adequate iff the space is invariant, and that verdict is the joint verdict
(`exists_adequate_iff`, `jVerdict_of_adequate`).

**Representation independence.**  Every ingredient of the space is defined from the meaning of the
constraint list, not its syntax.  Two lists are **equivalent** (`ConsEquiv`) when they hold together
under every reading of the slot instances at every situation that meets the other conditions of
admissibility (`Frame`).  Equivalent lists have reading spaces that agree on their stratum
(`crSpace_agreeOn`), hence the same supplied verdict, faithfulness, invariance and adequate verdicts
(`jVerdict_repackage`, `suppliedRelative_repackage`, `crInvariant_repackage`,
`crAdequate_repackage`), and, under two further hypotheses, outcomes of the procedure of the same kind (`slotAdequacy_repackage`).  Lists that hold together at every situation have literally the same
space (`crSpace_repackage`).  The readings of the space range over all valuations of the slot instances,
and equivalence is required under all of them.

**Conservativity.**  Wherever the supplied meaning is faithful on the listed stratum of
`Form.JointSlots` (`ListedSuppliedRelative`), the two standards certify exactly the same verdicts
(`crAdequate_iff_listed`); in particular every verdict the listed contract certifies is certified
here (`listed_conservative`).  The standards differ only where the listed contract reports the
supplied meaning unfaithful: at members no reading can admit (`Form.JointSlotsDemo.packaging_listed`), or at
instances that cannot change the answer.

#### The supply a question needs

An instance is **needed** (`Needed`) when it is essential at some member of the stratum.  Being
needed is decided by the same expansion (`neededInsts`, `mem_neededInsts`) and consults no supplied meaning or contract (`needed_supply`); equivalent lists need the same instances (`needed_repackage`).  As on the stratum, the readings of the other instances range over all valuations, so an instance can be needed where no reading respecting the other contracts lets it matter; the fidelity requirement is then conservative (`Form.JointPotentialDemo.conservative_unfaithful`).
The supplies a question requires (`NeededSupplied`) are: well-formed declarations and question; the
needs that come from no domain slot (`nonSlotNeeds` — type content, role bindings and typing
entries the question, the constraints, the reports and the type content read, judged as written);
and, at every needed instance, a meaning and a contract that instantiate, with type content for every
membership they read.  Supplying every *mentioned* slot implies it (`neededSupplied_of_supplied`).
Supplies off the needed instances are immaterial: they change neither the reading space on the
stratum, nor the supplied verdict, nor faithfulness, nor adequacy (`supply_congr`); and, when the declarations stay equally well formed — well-formedness reads every supplied meaning and contract — nor the kind of response (`slotAdequacy_supply_congr`).

#### The procedure

`slotAdequacy` checks well-formedness, the needed supplies, the faithfulness of the supplied meaning
wherever it matters on the stratum (`unfaithfulB_iff`), then the exact criterion
`Cascade.Answer.Readings.Space.invariant_iff`, by expanding, per reference assignment, the
assignments of the `k` slot instances read (`possibleB_iff`, `forcedB_iff`).  Whether an instance is
essential at a member is decided by the same expansion over the other `k - 1` instances
(`essential_iff_sel`).  It answers iff the needed supplies are in place and some verdict is adequate
with the supplied reading relative (`slotAdequacy_decides`); an answer is the joint verdict
(`slotAdequacy_sound`); a missing or unusable needed supply is refused, never answered around
(`slotAdequacy_needs_supply`).  An unfaithful outcome names exactly the culprits — the needed
instances at which the supplied meaning leaves its contract where they are essential
(`slotAdequacy_unfaithful`); an unresolved meaning names the contested answers, each realized by one
relative reading and excluded by another, and the needed instances whose contract leaves the reading
open, where relative readings that agree give one field (`slotAdequacy_unresolved`,
`field_congr_open`).  Wherever the slot-free route `Form.Joint.JInput.progress` reaches a verdict,
so does `slotAdequacy`, with the same verdict (`slotAdequacy_of_progress`).

**Presentation invariance of the response.**  Equivalent constraint lists that are equally well
formed and agree on whether the needs from no slot are met receive outcomes of the same kind: the same verdict, or the same kind of refusal with the same culprits, contested answers and latitude as sets (`slotAdequacy_repackage`); the route that answers and the order of listed items may differ.  Both hypotheses are needed: an equivalent list may add an ill-formed or
an uninterpreted conjunct that changes no answer (`Form.JointPotentialDemo.malformed_written_form`,
`membership_written_form`, `role_written_form`).

**Question-relative and global fidelity.**  The entitlement to an answer asks for fidelity at the
instances that matter for the question; global fidelity of the supplied data at every contracted
instance is a separate, stricter property (`GloballyFaithful`), never a gate of the procedure.

There is no allowance and no bound on total work: the expansion is exponential in the number of
slot instances read under a reference assignment.
<!-- END GENERATED: moduledoc Form.JointPotential -->


## 7.4 Exposition: typed accounts and joint inquiry

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.  The slot-free route `joint/progress` (`Form.Joint.JInput.progress`) described here decides joint questions whose constraints read no domain slot; questions whose constraints read domain slots are decided by the completion-relative standard of §7.3 (`Form.Joint.JInput.slotAdequacy`, route `joint/completion-relative`), and on the slot-free class the two agree (`Form.Joint.JInput.slotAdequacy_of_progress`).

### Typed accounts: classification, conformance and four explanations

#### Accounts and the evidence policy

An account `Form.Account` keeps apart the observation presentation, classification hypotheses `Form.Hyp` (a bearer proposed to be of an interpreted type, with the type's role slots bound to referents), and classification evidence `Form.ClassFact`, such as a nameplate. A hypothesis carries no type content: roles, criteria (necessary classification conditions) and requirements come from a supplied interpretation `Form.Interp` with declared incompatibilities and direct generalizations, so a hypothesis cannot weaken the criteria that would refute it. Criteria and requirements are positive bounded route conditions, supplied from outside this book. When the bearer's interior is open, the typed view `Form.Hyp.viewC` exposes unobserved role referents as parts of unsettled existence and adds no observation (`Form.viewC_fieldA`); an undeclared bearer gets no view and no verdict (`Form.viewC_bearer`).

`Form.assessType` is a **specified decision policy**, not the evaluation of a membership predicate: no predicate of this layer says that a bearer *is* of a type, and facts do not restrict the completion family. Facts are read as conclusive, and the hypotheses held are never read (`Form.assessType_hyps`). After admission checks (interpreted type, well-declared observations, declared bearer, nonempty family, settled existence of the bearer; failures give `inapplicable` — out of scope —, `unassessed` or `emptyFamily` — the empty family), criteria are evaluated three-valuedly: *fails* (in every completion of the view), *not failed* (satisfied or unresolved), *unassessed* (never read as "not failed"). With *sup* (a fact supports the type) and *ref* (a fact denies it or asserts a declared-incompatible type), and with *inconsistent* meaning here that the classification facts conflict:

| criteria | sup | ref | status |
|---|---|---|---|
| fail | yes | any | inconsistent |
| fail | no | any | refuted, basis: failed criterion |
| unassessed | yes | yes | inconsistent |
| unassessed | no | yes | refuted, basis: facts |
| unassessed | any | no | unassessed |
| not failed | yes | yes | inconsistent |
| not failed | no | yes | refuted, basis: facts |
| not failed | yes | no | supported |
| not failed | no | no | unresolved |

The table equals a relation stated rule by rule (`Form.clsPolicy_iff`), and after admission the assessment is the table (`Form.assessType_policy`). Necessary criteria are not sufficient: the policy can return *supported* while the observations admit a completion in which a criterion fails, and that completion is kept (`Form.ContractChecks.supported_yet_criterion_can_fail`). Facts decide against holding criteria: every criterion can hold everywhere while one negative fact refutes the type (`Form.ContractChecks.refuted_yet_criterion_holds`).

#### Four explanations of a disputed requirement

Let *q* be a requirement of the hypothesized type *T*; *policy-gated* means the policy returns supported or unresolved. `Form.explain` decides four questions, which need not exclude one another.

1. **Unobserved:** viable iff policy-gated and one completion of the view meets every criterion **and** *q*; excluded iff policy-gated, the family is nonempty and none does (`Form.explUnobserved_viable`, `Form.explUnobserved_excluded`).
2. **A conforming alternative**, one row per supplied hypothesis of another type for the same bearer: viable iff that type's criteria are jointly possible with no refuting fact and one completion meets its criteria and requirements together (`Form.explConformingAlt_viable`). The row does not read *q* (`Form.explain_conformingAlt_indep`) and proves no membership.
3. **Misclassified:** *established*, with the policy's basis, exactly when the policy refutes *T* (`Form.explMisclassified_established`); *ruled out* when the policy supports *T*, or when the supplied competitors are exhausted with at least one rejected by evidence; neither is a structural impossibility (`Form.explMisclassified_ruledOut`). When the policy leaves *T* unresolved: viable only with a supplied competitor of a type declared incompatible with *T* whose criteria are jointly possible with no refuting fact (`Form.explMisclassified_viable`); excluded only when every competitor in a nonempty list is structurally impossible (`Form.explMisclassified_excluded`). An alternative without declared incompatibility is reported as a possible alternative (`Form.msgAltOnly`), not as misclassification.
4. **Nonconforming:** viable iff policy-gated and **one** completion meets every criterion **and fails** *q* (`Form.explNonconforming_viable`, `Form.explNonconforming_excluded`). Inconsistent or unassessed classification propagates (`Form.explNonconforming_inconsistent`, `Form.explNonconforming_unassessed`); a refuted type makes the conformance rows inapplicable.

Two separately possible facts are never combined into one witness; whether *q* alone can fail is the separate `Form.reqMayFail`. Generalization is read directly, not transitively.

**Decision power.** Nonconformance needs a joint search. `Form.Pres.viabNoGiven` excludes by entailment along containment (`Form.Pres.ans_of_entailsUp`), otherwise tries the bottom and top of each exact alternative, and finds a witness only where the criteria hold in every completion of an alternative or the requirement fails in every one (`Form.Pres.jointLeaf_y_certain`). Its viable and excluded outcomes are exact (`Form.Pres.viabNoGiven_viable`, `Form.Pres.viabNoGiven_excluded`) and its `emptyFamily` is the empty family (`Form.Pres.viabNoGiven_empty`); all else, including an uncertain criterion with an uncertain requirement, is `unassessed`. this chapter decides that case.

**Worked example (`Form.TypedDemo`).** A furnace with a collar role; types atmospheric (no criterion) and direct-vent (criterion and requirement: exhaust to the wall vent; declared incompatible with atmospheric). With the collar observed reaching the wall vent and not the flue, atmospheric nonconformance is viable with a type-consistent witness, and direct-vent is both a viable conforming alternative and the competitor making misclassification viable: the rows answer different questions. Direct-vent nonconformance is excluded, since its criterion *is* its requirement. With the collar reaching the flue instead, the raw direct-vent requirement can fail, but the failed criterion refutes that classification: typed nonconformance is inapplicable and misclassification is established on the basis *failed criterion*.

### Joint inquiry over open structure

#### Exact answers over a presentation

`Form.Witness` decides Boolean combinations of route, existence and free atoms (attributes, membership, slot instances) over the whole completion family of any well-declared presentation.

- **One-shot preparation.** Every known connection is realized between holders below its endpoints, and every settled referent has a leaf below it. `Form.Pres.resolveAlts` records one choice per such obligation; the alternatives are resolved (`Form.Pres.resolveAlts_resolved`), their families together are **exactly** the given family (`Form.Pres.resolveAlts_exact`), and their number is the product of the choice counts (`Form.Pres.resolveAlts_length`). Nothing is observed.
- **Canonical witnesses.** On a resolved alternative, `Form.Pres.canon` adds to the bottom one fresh walk per positive atom, following an actual walk's owners; it is a completion (`Form.Pres.canon_completes`) mapping homomorphically into the completion it was read from (`Form.Pres.canon_hom`). A finite search is therefore equivalent to the existence of *some* completion satisfying a set of literals (`Form.Pres.satLitsR_iff`).
- **Exact procedures.** `Form.Pres.sat` decides satisfiability over all completions and valuations (`Form.Pres.sat_iff`). `Form.Pres.askQ` returns the core's verdict: `noAdmissible` iff no completion exists, determined *a* iff every completion and valuation gives *a*, underdetermined otherwise (`Form.Pres.askQ_eq`, `Form.Pres.qVerdict_noAdmissible_iff`, `Form.Pres.qVerdict_determined_iff`). On a well-declared presentation and a question naming only declared referents it always returns a verdict (`Form.Pres.askQ_isSome`).

Finiteness comes from the homomorphism correspondence, not from a size limit on undeclared leaves. On `Form.ContractChecks.Pd` (`technical/06_incomplete_structure.md`), preparation splits the existence disjunction into two resolved alternatives covering the family (`Form.JointDemo.Pd_cover`), and the question `ask` declines receives its exact verdict, *underdetermined* (`Form.JointDemo.Pd_exact`); "part 5 or part 6 exists" is determined *yes*.

#### One family for structure, reference and attribution

A joint input `Form.Joint.JInput` has a presentation; descriptions with finite candidate lists of declared referents or none; reports with per-source `Cascade.Policy` and rejected sources; joint constraints; type content and typing entries; and slot meanings and contracts. A joint situation `Form.Joint.JSit` fixes a reference assignment, a completion, and values for attributes, memberships and slot instances. Admissibility `Form.Joint.JInput.JAdm` is declarative: reference from the candidate lists; **denotation implies existence in that completion**, correlating reference and structure; the completion conditions; every report under its treatment `Form.Joint.Treat` (constrains, qualifies, records, or rejects); the constraints; the type content. The joint verdict is `Cascade.Verdict.ofPoss` of the realized answers.

`Form.Joint.JInput.jointAsk` evaluates each reference assignment with its own completions, never a product of marginals, by translating everything into the engine's formulas (`Form.Joint.JInput.JAdm_iff`, `Form.Joint.JInput.trF_supplied`) and deciding with `sat`. Its verdict is the joint verdict (`Form.Joint.JInput.jointAsk_eq`); it returns one exactly when declarations and question are well formed and nothing is missing (`Form.Joint.JInput.jointAsk_verdict_iff`), and otherwise `malformed` with every failing check named (`Form.Joint.JInput.malformedReasons_nil_iff`) or `blocked` with the missing items (`Form.Joint.JInput.jointAsk_blocked`). **Supply completeness is a theorem:** with no needs, every slot instance and role reading the engine reads instantiates its supply (`Form.Joint.JInput.needs_nil_slot`, `Form.Joint.JInput.needs_nil_role`), every membership atom it evaluates has a typing entry (`Form.Joint.JInput.needs_nil_mem`), and supertypes along the whole declared generalization closure have entries too (`Form.Joint.JInput.needs_nil_inherit`, `Form.Joint.JInput.genStar_iff`). Nothing read falls back to a default.

**Worked example (`Form.JointDemo` §1).** Pipe A may connect only to the drain; pipe B, of unsettled existence, may connect to the drain or elsewhere; the furnace has an open interior. "The leaking pipe" is A or B; "the pipe behind the panel" is B. A supplied constraint says B does not both drain and reach the furnace; a strict source reports that the leaking pipe drains. In one family the leaking pipe may be B (`Form.JointDemo.leak_may_be_B`) and B may reach the furnace (`Form.JointDemo.B_may_reach_furnace`), but no admissible situation has both (`Form.JointDemo.not_jointly`): "does the leaking pipe reach the furnace?" is determined *no*, where pairing possible reference with possible structure would admit *yes*. Recorded, the report imposes nothing and the answer is underdetermined. When B is observed not to drain, a second strict source asserting that the leaking pipe is the pipe behind the panel leaves no admissible situation with the first (`Form.JointDemo.Jid_empty`): `noAdmissible`, not an answer.

**Overlaps, by theorem.** With single settled candidates and no reports, the joint verdict of a route question is the presentation's exact verdict (`Form.Joint.form_overlap`). With no constraints and a presentation able to realize every candidate's existence at once (`Form.Joint.Realizable`), the joint verdict of a core reference/attribute question is `Cascade.semanticAnswer` (`Form.Joint.core_bridge`), recovering testimony under the three policies (`Form.Joint.testimony_recovered`). Neither overlap embeds the core's Harel organization, constraints or laws, and no case where uncertain reference and structure *interact* is recovered; there, correctness rests on `jointAsk_eq` alone.

#### Membership as an interpreted component

Whether a bearer is of a type is a coordinate of each situation, constrained only by supplied content: membership implies the criteria and supplied necessary content, supplied sufficient content implies membership, incompatible types exclude each other, membership passes to declared supertypes, and classification evidence is a claim under its source's treatment. The policy above stands unchanged beside it. `Form.Joint.JInput.memAssess` reports `established`, `refuted`, `unresolved`, `neverRefers` or `emptyFamily`, each proved to mean the corresponding statement about all admissible situations (`Form.Joint.JInput.memAssess_status`). The joint family is the raw family without classification reports (`Form.Joint.JInput.rawOf`) intersected with those reports under their treatments (`Form.Joint.JInput.restricted_iff`); recorded or rejected evidence restricts nothing (`Form.Joint.JInput.untrusted_cls_inert`).

**Comparison (`Form.JointDemo` §2).** A nameplate makes the policy return *supported*; with its source recorded, membership is unresolved (`Form.JointDemo.policy_supported_membership_open`). Trusted, it establishes membership (`Form.JointDemo.trusted_nameplate_establishes`), and against observations under which the criterion cannot hold it leaves no admissible situation (`Form.JointDemo.trusted_contradiction_empty`): contrary observations are never deleted to let a classification verify itself. The criterion can hold everywhere while membership stays open (`Form.JointDemo.criteria_hold_without_membership`), and a member can violate a requirement in the case `viabNoGiven` leaves unassessed (`Form.JointDemo.member_violates_requirement`).

#### Legitimate variation relative to the disputed requirement

A variation record `Form.Joint.Variation` is attached to a type and one requirement *r*, with clauses *not applicable* under a condition, *replaced* for a declared specialization, or *permitted* under a condition. A departure from *r* is **legitimate** in a situation when the bearer is a member, *r* fails, and some clause for *r* holds; **unexcused** when it is a member, *r* fails and no clause holds (`Form.Joint.JInput.LegitimateDeparture`, `Form.Joint.JInput.UnexcusedDeparture`). The evaluated formulas mean exactly these (`Form.Joint.JInput.legit_iff`, `Form.Joint.JInput.unexcused_iff`); with no clause for *r*, no departure is legitimate (`Form.Joint.JInput.legit_needs_clause`). `Form.Joint.JInput.varExplain` reports *legitimate*, *unexcused*, *misclassified* and *conforming elsewhere*, each viable with a witness, excluded or `emptyFamily` (`Form.Joint.JInput.xstat_viable`, `Form.Joint.JInput.xstat_excluded`, `Form.Joint.JInput.xstat_empty`); an excluded *unexcused* row proves every member's departure legitimate (`Form.Joint.JInput.every_departure_legitimate`). Ill-formed records or a requirement that is not uniquely the type's are refused (`Form.Joint.JInput.reqOK`, `Form.Joint.JInput.varOK`); an unbound role slot is a named missing supply, never a failure.

**Example (`Form.JointDemo` §3).** An atmospheric type requires "vents to flue" and "hood to collar"; a record replaces "vents to flue", for the declared specialization power-vented, by venting to the wall within two connections. For "vents to flue", legitimate and unexcused departures are both viable (`Form.JointDemo.legitimate_departure_witness`, `Form.JointDemo.unexcused_departure_witness`); for "hood to collar", with the same bearer and classifications, none is legitimate. Without the record the bearer may conform as power-vented, yet no departure from "vents to flue" is legitimate: conforming elsewhere is not legitimacy.

### Adequacy of supplied meanings, and the route to an exact verdict

#### Meanings, contracts and adequacy

A domain word such as "vents outdoors" enters a question as a slot. A **meaning** interprets it as a formula; a **contract** is a lower and an upper bound that any faithful meaning must satisfy. Two targets are stated over the joint family: `Form.Joint.JInput.Faithful` (every used instance lies within its contract) and `Form.Joint.JInput.MeaningInvariant` (any two interpretations within the contracts answer alike). Under them every interpretation within the contracts gives the same verdict (`Form.Joint.JInput.meaning_independent`).

`Form.Joint.JInput.adequacy` keeps apart `blocked`, `constraintSlots` (a slot in a joint constraint, outside the analysed scope), `noContract`, `unusableContract`, `unfaithful` (`Form.Joint.JInput.adequacy_unfaithful`), `unresolvedMeaning` (`Form.Joint.JInput.adequacy_unresolved`) and `adequate` with the joint verdict (`Form.Joint.JInput.adequacy_sound`); a decided outcome uses no default supply (`Form.Joint.JInput.adequacy_supplied`). Exact contracts equal to the meanings suffice without search (`Form.Joint.JInput.faithful_invariant_of_exact`). An adequate `noAdmissible` is inconsistent evidence, an adequate `underdetermined` is genuine underdetermination of a fully interpreted question, and `unresolvedMeaning` is missing meaning.

**Example (`Form.JointDemo` §4).** The collar connects to a pipe and the pipe to the flue. Read "vents outdoors" as reaching flue or wall within one connection and the answer is *no*; within three, *yes*. A contract admitting both reports unresolved meaning (`Form.JointDemo.loose_contract_not_invariant`); a one-connection meaning against a contract fixing two is unfaithful (`Form.JointDemo.violated_contract`); a contract fixing two makes the inquiry adequate, determined *yes* (`Form.JointDemo.supply_changes_contract`), whatever interpretation within it is chosen (`Form.JointDemo.any_faithful_meaning_same_verdict`).

#### The route and its entry conditions

`Form.Joint.JInput.progress` checks well-formedness, formal supply and adequacy, then evaluates exactly; each stage passes or names what is missing. The entry conditions `Form.Joint.JInput.Entry` are properties of inputs and supplies: well-formedness, no missing or unusable supply, slot-free constraints, usable contracts, faithful meanings, a meaning-invariant inquiry. Under them the route reaches the exact joint verdict (`Form.Joint.JInput.progress_reaches`), only under them does it reach a verdict (`Form.Joint.JInput.progress_verdict_iff`), and otherwise it refuses with a named outcome — malformed input, the obligations still to be supplied (the need list, or, when that is empty, the contract needs: `Form.Joint.JInput.progress_obligation`), an unusable contract, or an unfaithful or unresolved meaning. There is no fuel and no iteration; an underdetermined verdict is a successful computation. Preparation preserves the field (`Form.Joint.JInput.refSplit_exact`, `Form.Joint.JInput.prep_alts_preserve`); evidence restricts it (`Form.Joint.JInput.addReport_iff`, `Form.Joint.JInput.addConstraint_iff`). The enumerations have stated, worst-case exponential sizes (`Form.Joint.JInput.refChoices_length`, `Form.Pres.assignments_length`, `Form.Pres.shapeCombos_length`); no single theorem bounds the total work, and none is machine time.

#### The furnace end to end, and a sink trap

`Form.JointDemo` §6 joins everything in one question about the furnace above, with an uncertain vent connector (one of two pipes of unsettled existence), attributed reports about it, and "vents outdoors" with an exact contract: *given that the connector refers, is the departure from "vents to flue" legitimate while the collar vents outdoors?* One call passes every stage and returns **underdetermined** (`Form.JointDemo.connected_path`). Each change is rerun through the whole route (`Form.JointDemo.connected_changes`): a trusted nameplate saying "not power-vented" excludes the only clause and gives *no*, while recorded it changes nothing; a connector referring to nothing contradicts the strict report, giving `noAdmissible`; a one-connection meaning is unfaithful and the route stops before answering; disputing "hood to collar" gives *no*.

Section 7 of `Form.JointDemo` reuses the definitions unchanged on a sink trap observed not connected to its vent stack, with an air admittance valve of unsettled existence and a record replacing "vented" for the declared specialization AAV-vented. Before the valve is observed, legitimate, unexcused and misclassified departures are all viable; once it is observed on the trap, membership is established and every departure is legitimate (`Form.JointDemo.every_trap_departure_legitimate`).

**Not provided.** Merging declared referents (descriptions may co-refer), counting, quantification over undeclared leaves, gated connections and reliability weighting; the core's organization, constraints and laws inside the joint family; any warrant that supplied type content, variation records, meanings or contracts are true of a building; and any theorem that observations arrive or that an answer becomes determined.
