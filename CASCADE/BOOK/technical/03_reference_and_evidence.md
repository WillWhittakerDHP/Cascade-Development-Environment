# Reference 3 — Descriptions, reference, evidence, organization and reorganization

Operations on what an input declares and on the evidence it carries: candidates, reports and sources,
accepted outcomes and their retraction, the organization and its executable relations, supplied
definitional laws and link catalogues; the inquiry layer above the core (needs, observation schemas,
discrimination, issues, `which` questions, revision); and reorganization — what survives a new
organization, constituency correspondence, replacement and the attributions that follow a description.

## 3.1 Modules

<!-- BEGIN GENERATED: moduledoc Cascade.Syntax -->
### Cascade.Syntax — what is admitted as input, and what can be asked

**Input layers, kept as different objects** (no layer is derived from another by fiat):

1. *Descriptions* `0 … nDesc-1`.  A description is a token that can be asked about; it is
   **not** a bearer and need not denote.  `cands d` lists the admissible referents of `d`
   (`none` = fails to refer; `some b` = the candidate bearer `b`).
2. *Candidate bearers* — natural-number tokens of the interpreted organization's domain.
   Whether a candidate bearer *exists* is a per-interpretation fact (`World.ex`), not assumed.
3. *Interpreted organization* `Org = (H, μ)`: a finite higraph presentation
   `H = (B, σ, π, E)` (`Cascade.FinHigraph`) and a model `μ : B → List bearer`, read only at
   atomic blobs.  Blob symbols, bearers and descriptions are three different kinds of object.
4. *Reports* — syntax recording that a source asserted `attr(d) = claim`.  A report is data; it
   constrains interpretations **only** through an explicit per-source `Policy`.
5. *Constraints* — closed formulas that restrict the admissible family (world-restricting laws).
6. *Laws* — definitional derived predicates (`law i args`).  They never restrict worlds; they
   define what a derived predicate *means* in each world.  Law `i` may call only laws `< i`.

**Questions.**  A polar question with presupposition `presup` and body `body` (both closed
formulas).  Qualifications live *inside* formulas, as the restrictor `κ` of `allQ κ p` /
`someQ κ p`: they select descriptions per interpretation and never filter worlds.
`Query.which` (mention-some / which-questions) is syntax that the polar procedure does **not**
support; it is answered `unsupported`.  A which-question is an issue whose alternatives need not
form a partition: on the input `IB` they do not (`Inquiry.which_not_partition`).
<!-- END GENERATED: moduledoc Cascade.Syntax -->

<!-- BEGIN GENERATED: moduledoc Cascade.Semantics -->
### Cascade.Semantics — the declarative meaning (independent of any procedure)

An **interpretation** (`World`) fixes, for *every* description, a referent or none; for every
candidate bearer whether it exists; and a Boolean value for every attribute of every bearer.
Worlds are arbitrary functions — nothing here enumerates them.

`fsem I W L env φ : Prop` is the meaning of a formula.  Organizational atoms are read through
the **declarative** relations of `Cascade.FinHigraph` — `ConstituentOf` (σ*-constituency via
`Relation.ReflTransGen`), `OrdMeans` (the label-ordered meaning, π-sensitive) and `Walk`
(blob-edge walks) — never through the executable interpreters.

`Admissible I W` is the joint admissibility condition (reference options, existence of
referents, constraints, reports under their explicit policies).  It does not mention any
question: a question cannot change the family.

`semanticAnswer I q` is defined from `∃ W, Admissible I W ∧ answerOf I q W = a` with classical
logic.  It is *not* defined from the procedure.
<!-- END GENERATED: moduledoc Cascade.Semantics -->

<!-- BEGIN GENERATED: moduledoc Cascade.Relations -->
### Cascade.Relations — how π, co-reference, qualification, reports and answer partitions relate

Four *different* relations, on four different carriers:

| relation                    | carrier                          | here                              |
|-----------------------------|----------------------------------|-----------------------------------|
| π(x) (orthogonal components)| immediate subblobs `σ(x)` of one blob | `FinHigraph.piRel`           |
| co-reference in `W`         | descriptions, one world          | `corefIn` (a partial equivalence) |
| qualification κ in `W`      | descriptions, one world (subset) | the restrictor of `allQ`/`someQ`  |
| answer equivalence of `q`   | admissible worlds                | `answerSetoid`                    |

Proved connections (no identity between them is claimed):

* co-reference is a partial equivalence on descriptions, reflexive exactly on the denoting ones
  (`corefIn_symm`, `corefIn_trans`, `corefIn_refl_iff`), and it does not depend on the
  organization (`coref_org_independent`);
* constituency is π-blind (`constituent_pi_blind`) while meaning membership is π-sensitive
  (`member_pi_sensitive`, a countermodel);
* the answer kernel of any question partitions the admissible worlds (`answer_partition`).  For a
  component-placement question the answer is a function of the description's referent alone
  (`inComponent_answer_via_ref`), so its answer partition is coarser than the kernel of reference
  (`inComponent_ker_le`); relabelling the components through a map `g` transports the question
  (`inComponent_coarsen`).  The general kernel algebra is `ker_comp`, `ker_comp_injective` and
  `ker_le_of_factor`;
* a qualification is a question parameter: admissibility never mentions the question
  (`possible_indep_question`), whereas adding the qualifying formula as a constraint is a
  different input that changes the answer (`filter_changes_answer`);
* reports constrain worlds only through their policy (`record_reports_inert`, proved here for the
  organization semantics); `strict` implies `ifDenotes` and is strictly stronger
  (`strict_imp_ifDenotes`, `ifDenotes_not_strict`); `strict` forces denotation
  (`strict_forces_denotation`) and turns conflicting testimony into distinct bearers
  (`strict_conflict_forbids_coref`).  These, and the co-reference lemmas above, restate results of the
  reference language for every atom supplier (`Cascade.Reference.Consequences`) and are derived from
  them; the two `strict_*` lemmas are their instances for admissible inputs carrying an organization.
<!-- END GENERATED: moduledoc Cascade.Relations -->

<!-- BEGIN GENERATED: moduledoc Cascade.Invariance -->
### Cascade.Invariance — what a formula can see

* **Locality** (`fsem_local`, whole language): a formula's meaning depends on an interpretation
  only through the references of descriptions, the existence flags, and attribute values **at
  referents of descriptions**; and on the environment only through the references of its
  entries.
* **Token-blindness** (`fsem_token_blind`): substituting co-referring descriptions never changes a
  formula's meaning.  Qualifications are therefore about bearers, not about description tokens.
  A token-level qualification can still be *encoded* — by shadow descriptions referring to
  dedicated token bearers (`reify`, `qualTok_reify`) — and the encoding keeps co-reference and
  denotation of the original descriptions (`coref_reify`, `denotes_reify`), never confuses a
  shadow with a real description (`reify_shadow_not_coref`), and makes the token qualification of
  a non-denoting description askable (`reify_askable_nondenoting`).
* **Unreferred bearers are invisible** (`unreferred_invisible`): changing an attribute of a bearer
  no description refers to preserves admissibility and every answer.
* **Bearer renaming** (`fsem_rename`): on the *anonymous* fragment (formulas naming no bearer
  token and not consulting the organization), meaning is invariant under any injective renaming
  of bearers, so answers are neutral (`answerOf_neutral`).  `refIs` names a bearer token and is
  not neutral (`refIs_not_neutral`).
<!-- END GENERATED: moduledoc Cascade.Invariance -->

<!-- BEGIN GENERATED: moduledoc Cascade.Org -->
### Cascade.Org — executable organization queries, each proved equal to the declarative relation
it implements

Every executable set below is computed from `H = (B, σ, π, E)` and `μ` by list operations and
is proved, **for every presentation passing the executable acyclicity check**, to coincide with
the declarative relation used by `Cascade.Semantics`:

| executable              | declarative relation                                      | theorem          |
|-------------------------|-----------------------------------------------------------|------------------|
| `constSet x`            | `ConstituentOf H μ x b` (σ*)                              | `mem_constSet`   |
| `memAtom x b`           | `OrdMeans H μ x (.atom b)` (π-sensitive)                  | `memAtom_iff`    |
| `compMember x c b`      | partitioned `x` ∧ ∃ y ∈ component x c, ConstituentOf y b   | `compMember_iff` |
| `reachSet Y ℓ`          | ∃ atomic y ∋ b, ∃ a, σ*(a, y) ∧ ∃ k ≤ ℓ, `Walk k a Y`      | `mem_reachSet`   |

`memAtom` is proved equal to membership in the interpreter `ordMean`, and the general theorem
`FinHigraph.mem_ordMeaning` then gives the declarative meaning; but `memAtom` itself never
builds product tuples (its cost is linear in the σ-subgraph, not in the product size).
<!-- END GENERATED: moduledoc Cascade.Org -->

<!-- BEGIN GENERATED: moduledoc Cascade.Reorganization -->
### Cascade.Reorganization — bearers, blobs, reorganization and replacement

The reference language keeps three kinds of object apart (`Cascade.Syntax`): a **description** is a token that may
or may not refer; a **candidate bearer** is what a description may refer to and what attributes are
values of; a **blob** is a place in the interpreted organization `Org = (H, μ)`, and `μ` places
bearers at atomic blobs.  This module states what that separation buys when an organization is
reorganized — refined, coarsened or otherwise redrawn — or a bearer is replaced.  Every change
below is a relation between two inputs; how a change happens over time is not the subject of these books.

#### What survives any reorganization

Attribute values, existence, reference and co-reference are facts about bearers and descriptions;
the organizational atoms (`constituent`, `member`, `inComponent`, `reaches`) are the only formulas
that read `Org`.  A formula without them (`Fml.orgFree`, its laws included) means the same over
every organization (`fsem_withOrg`), so admissibility and every answer of such an input are the
same whatever organization replaces the old one (`admissible_withOrg`, `semanticAnswer_withOrg`).
This holds for a refinement, for a coarsening and for a replacement alike: it is not a property of
the change but of the facts.

#### Correspondence that keeps constituency

`ConstituencyCorrespondence O O' g bs`: blob `X` of `O` corresponds to blob `g X` of `O'`, and
every bearer in `bs` is a constituent of `g X` exactly when it was a constituent of `X`.  New blobs,
new atomic parts, new bearers placed at them, new edges — all allowed.  The relation has no
direction: an intuitive refinement (exposing a furnace's parts, `furnace_constituency`) and a
coarsening that keeps constituency on `bs` both satisfy it.  It is relative to `bs`: a replacement
can keep constituency on the other bearers (`wall_stud_replaced`).  A directional refinement — new
detail added beneath old places, never removed — would need further premises and is not defined
here.  Under it, a formula whose organizational atoms
are `constituent` atoms keeps its meaning once its blobs are renamed by `g` (`fsem_constituency`), for every interpretation whose descriptions refer into `bs`, provided the laws do not read the organization (law bodies are not renamed); an input whose descriptions range over `bs`, with such laws, keeps every answer (`semanticAnswer_constituency`).  Atoms other than `constituent` are outside
this theorem: exposing an orthogonal decomposition keeps constituency and changes the place's
meaning (`memAtom`), which `member` atoms read (`furnace_member_changes`); and replacing the bearer
at a place is a constituency correspondence on no `g` for that bearer (`replace_no_correspondence`).

#### Replacement, and which attributions follow which description

A report is attached to a **description**, and constrains whichever bearer that description refers
to in a situation.  A description fixed by its place — "the furnace in the utility room", whose
candidates are fixed by a `constituent` constraint — refers to the old furnace before a replacement
and to the new one after it; its reports follow it to the new bearer
(`location_report_follows_place`).  A description anchored to the old bearer keeps its reports on
the old bearer (`anchored_report_stays`).  Re-anchoring the reports of a place description to a
fresh description of the bearer it referred to keeps exactly the constraints they imposed on that
bearer (`reanchor_report`).  Attribute values themselves are never transported: they belong to
bearers (`fsem_withOrg`).

#### Co-reference under evidence

Two descriptions may refer to one bearer or to two; evidence decides.  Conflicting reports through
two descriptions are inconsistent under identity evidence (`coref_merge_conflict`) and consistent
under distinctness evidence (`coref_split_consistent`).

#### Book II boundary

What an organization *must* be like — laws relating parts and wholes, multiscale organization,
supplied organizational relations — is not formalized here; nor is a bearer's identity over time.
Two further relations stay separate from `ConstituencyCorrespondence`, with no theorem connecting them here:
exposing parts in an open presentation (`Form.Pres.expose`) and replacing a type hypothesis of a
typed account (`Form.Account.replace`); and a refinement whose new parts are gated (present only
under world conditions) is not treated.  Gated and correlated parts are
`Cascade.Standin.Presence`; exposure of declared parts with unsettled existence, which preserves
answer fields exactly, is `Form.Pres.fieldA_expose_eq` (asserted existence restricts them,
`Form.Pres.fieldA_expose_sub`).
<!-- END GENERATED: moduledoc Cascade.Reorganization -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Basic -->
### Inquiry.Basic — conditioning an input on a supplied formula

`cond I φ` adds `φ` to the input's **world-restricting constraints**.  It is the *only* way the
`Inquiry` modules let a supplied outcome restrict interpretations, and it is used in two different
roles which must not be confused:

* **hypothetical conditioning** (`Inquiry.Schema`): "if outcome `o` of a proposed observation were
  supplied and accepted as accurate, which answers would remain?"  Nothing is supplied; the input
  is unchanged; the result is a *prediction about the field*;
* **actual update** (`Inquiry.Revision`): an outcome *has* been supplied and an explicit
  accuracy policy says to accept it.  Only then is the input replaced by `cond I φ`.

The theorems here: the admissible family of `cond I φ` is exactly the admissible interpretations
of `I` satisfying `φ` (`admissible_cond_iff`); answers per interpretation are unchanged
(`answerOf_cond`); validation of `cond I φ` is validation of `I` plus a syntactic scope check of
`φ` (`checkWF_cond`), so a whole catalogue of conditionings needs only **one** organization
validation; and on validated inputs `Reference.run` is `Reference.runPolar` (`run_eq_runPolar`).
<!-- END GENERATED: moduledoc Inquiry.Basic -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Supply -->
### Inquiry.Supply — what a question still needs before it can be interpreted

A question is *syntax* (it parses) before it is *interpretable* on an input.  The core scope
check `fmlOK` answers yes/no.  `needs` returns **what is missing**, read off the question and
the input's declared vocabulary alone — no global list of mandatory domains:

* `desc d`  — the question mentions a description the input does not declare;
* `blob X`  — the question mentions a blob outside the supplied organization;
* `law i k` — the question uses predicate/law slot `i` with `k` arguments, and no law of that
  arity is supplied at that slot (a *supplied meaning*, e.g. "leak at location");
* `unbound k` — a variable not bound by a quantifier: a defect of the question, not a supply.

`needs_nil_iff` : no needs ⇔ the core scope check passes.  `needs` is compositional: the needs
of a compound are the concatenation of the parts' needs (by definition; e.g. `needs_and`).
A missing supply is therefore **a different situation** from `underdetermined` (meaning
supplied, interpretations disagree), from `noAdmissible`, and from `exhausted` (budget).
<!-- END GENERATED: moduledoc Inquiry.Supply -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Revision -->
### Inquiry.Revision — refinement by accepted observation versus revision of the model

Four *different* operations, distinguished here:

| operation | what changes | effect on the admissible family |
|---|---|---|
| another **question** / **qualification** | the `Question` (κ is inside a formula) | none (`Admissible I` does not depend on the question) |
| an added **definitional law** (meaning supply) | `laws` (appended) | none (`admissible_appendLaws_iff`) |
| accepted **observation** under an explicit accuracy policy | `cond I φ` | restriction (`accept_subset`) |
| **revision** (added candidate referent, relaxed source policy, retracted record) | `cands`, `policy`, `reports` | may *grow* (`addCandidate_superset`) |

Proved: accepted observations are monotone and preserve definiteness or expose a contradiction
(`determined_persists`, `infeasible_outcome_noAdmissible`); revision is not expressible as any
conditioning (`Inquiry.Examples.revision_not_conditioning`, a countermodel in
`Inquiry.Countermodels`).
<!-- END GENERATED: moduledoc Inquiry.Revision -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Evidence -->
### Inquiry.Evidence — the counterparts of accepting evidence and retracting a source

Next to acceptance (`Inquiry.cond`) and retraction (`Inquiry.retractSource`): record-level inverses
exist (`uncond_cond`, `unretract_retract`); family-level restoration fails for acceptance
(`accept_forgets`); retraction is source-granular (`retract_addReport_same`) and restores a report
acceptance exactly when the source had no report before it (`retract_addReport_fresh`,
`retract_addReport_fresh_answer`), and not otherwise (`retract_addReport_not_inverse`).  Acceptance
and candidate addition commute as records (`cond_addCandidate_comm`).
<!-- END GENERATED: moduledoc Inquiry.Evidence -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Issue -->
### Inquiry.Issue — a question as a finite family of alternatives

An `Issue` is a finite list of alternatives (formulas). Alternative `k` is *possible* if some
admissible interpretation satisfies it. Alternatives need **not** partition the family (they may
overlap or fail to cover). (This finite, syntactic notion is distinct from
`Inquiry.Resolution.Issue`, the set of information states that resolve a question.) A polar question
embeds as the three-cell partition `[presup ∧ body, presup ∧ ¬body, ¬presup]`: the cells are
exclusive and exhaustive in every interpretation (`polarIssue_partition`), and cell `k` is possible
exactly when the answer with code `k` is a possible answer (`polarIssue_possible_iff`), so the
verdict's possible-answer set is recovered exactly. A `which` question's per-description statuses
are an issue with `nDesc` overlapping alternatives.

No additional syntax is needed to compute an issue: alternative `k` is possible iff `yes` is a
possible answer of the polar question `⟨tt, alt_k⟩` (`issue_alt_possible_iff`), which the core
procedure computes. What the issue view adds over `Poss` is a *name* for answer classes beyond
three; what it does not represent is the joint co-occurrence of overlapping alternatives (see
`Inquiry.Examples.which_marginals_lose_joint`).
<!-- END GENERATED: moduledoc Inquiry.Issue -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Schema -->
### Inquiry.Schema — proposed observations, the answer–outcome field, and discrimination

**Observation schema** (`Obs`).  Supplied from *outside* the theory (a consumer, an inspector's
method, an instrument description).  It declares finitely many outcomes `0 … outs.length-1` and,
for each outcome `o`, a formula `outs[o]` meaning *"in this interpretation, `o` is a
possible result of performing the observation"*.  The relation is **set-valued**: an
interpretation may predict several outcomes (unreliable / underspecified instrument), exactly one
(deterministic), or none (the schema says the observation cannot be performed / has no modeled
result there).  The theory does not represent whether the observation can actually be performed,
whether the declared outcomes are physically exhaustive, or whether the formulas are physically
right: those are the supplier's obligations.

**A schema is a proposal, never an observation.**  Nothing in this file restricts the admissible
family of the input.  Everything is *hypothetical conditioning*: "were outcome `o` supplied and
accepted as accurate, which answers would remain possible?"

**Field.**  `Field I q m a o` — some admissible interpretation answers `a` to `q` *and* predicts
outcome `o` of `m`.  This joint relation is not determined by the verdict of `q`
(`Inquiry.Examples.same_verdict_different_field`).  The verdict's possible-answer set is recovered
as a projection when the schema is total on the family (`poss_of_total`), and *exactly* for the
trivial schema (`trivialObs`).

**Discrimination guarantees** (`Analysis`): for a schema relative to a question,
* `someSplit` — some feasible outcome would exclude some currently possible answer;
* `allReduce` — every feasible outcome would exclude at least one possible answer;
* `allResolve` — after every feasible outcome at most one answer remains;
* `covers` — every currently possible answer survives under some outcome (projection law);
each proved equivalent to its semantic statement (`analysis_sound`).
<!-- END GENERATED: moduledoc Inquiry.Schema -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Inspect -->
### Inquiry.Inspect — the integrated inquiry-progress entry point

`inspect I (.polar q) catalogue budget` returns, without changing `Input`, `Query`, `Fml` or
`World`:

1. `verdict` — the guarded outcome of the core procedure (`inspect_verdict_eq_run`: *equal*
   to `Reference.run I (.polar q) none` for **every** input and polar question, malformed and unsupported
   ones included; with a budget, any verdict is the semantic answer, `inspect_verdict_sound`);
2. `needs` — the missing-supply request when the question cannot be interpreted (`Inquiry.Supply`);
3. `relevant` — the descriptions of a computed, checked, sufficient view (`Inquiry.Locality`);
4. per supplied schema: the per-outcome answer slices and discrimination guarantees
   (`inspect_schema_sound`), the world-exclusion probe (does an outcome exclude some admissible
   interpretation at all? — `probe_sound`), and on request the candidate-referent field of chosen
   descriptions per outcome (`refField_sound`), so that a supply can be seen to narrow the answer
   partition, the candidate bearers, neither, or both;
5. a ranking by a *declared* objective: worst case, over feasible outcomes, of the number of
   remaining possible answers (unweighted minimax; no probabilities are assumed).

Nothing here performs an observation or restricts the family.  The only update operation is
`Inquiry.accept`, applied by the caller when an outcome is actually supplied.
<!-- END GENERATED: moduledoc Inquiry.Inspect -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Which -->
### Inquiry.Which — a semantics and a verified procedure for `Query.which`

The core procedure `Cascade.Reference.run` reports every `which κ p` as `unsupported` (`Reference.run_which`): its
supported fragment is polar, and some `which` questions are not partition questions (on the input
`IB`, `Inquiry.which_not_partition`).  This module gives
`which` **one** meaning on the existing syntax and answers it by polar questions to the verified
polar procedure.

**Meaning.**  In interpretation `W`, description `x` is an *answer* of `which κ p` iff
`x < nDesc`, `κ` holds of `x` and `p` holds of `x` (`WhichHolds`).  Qualification `κ` selects
descriptions *within each interpretation*; it never filters interpretations.  The *answer set*
of `W` is `{x | WhichHolds W x}`.  An answer is a **description**, not a bearer: two answers may
co-refer; an answer need not be the "named bearer" of anything.

**Three derived objects**, deliberately not identified:
1. the per-description *status* (certainly / possibly / certainly not an answer) — `whichStatus`;
2. the *definite disjunction*: "some description is an answer" — the polar question with body
   `someQ κ p`, which can be `determined yes` while no single description is certainly an answer;
3. the *joint answer-set family* `{answer set of W | W admissible}` — `whichFamily`, enumerated
   (exponentially, with an explicit cap) over the possible answers.  Statuses + disjunction are a
   lossy projection of the family (`Inquiry.Examples.which_marginals_lose_joint`).

**Mechanism.**  `withWhich I κ p` appends one definitional law `λ x. κ x ∧ p x` (laws never
restrict interpretations; `admissible_withWhich_iff`).  Description `x`'s status is the polar
question "`law ℓ [x]`?".  Law appending is conservative (`fsem_laws_append`).
<!-- END GENERATED: moduledoc Inquiry.Which -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Mention -->
### Inquiry.Mention — which-questions as mention-some issues

A `which κ p` question is resolved by an information state when some description is an answer
throughout it (`whichIssue`).  On the countermodel input `IB` this issue is not closed under
overlapping unions (`which_not_overlapClosed`), so no total answer map — of any answer type —
has its resolution conditions (`which_not_partition`).  Since `which` questions are therefore not
partition questions in general, the polar procedure reports every `which` question as unsupported
instead of answering it.
<!-- END GENERATED: moduledoc Inquiry.Mention -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Resolution -->
### Inquiry.Resolution — questions as answer maps and as issues of resolving states

* A **total single-answer question** with an applicability condition is `q : W → Option A`
  (`none` = presupposition failure).  On the applicable situations its kernel partitions them
  (`applicable_partition`).  Presupposition failure is a different answer from `no`; coding it as
  `false` merges them (`presup_vs_false`), and partial applicability is its own outcome
  (`partial_presup`).
* An **issue** is the set of information states (`Set (Set W)`) that resolve it.  Partition
  questions are a special case (`partIssue`), and polar questions a special case of those
  (`polar_eq_partIssue`).  Over a finite set of situations, an issue is a partition issue exactly
  when its resolving states are closed under overlapping unions (`partition_iff_overlapClosed`).
  Representing a question by its resolving information states follows inquisitive semantics
  [I. Ciardelli, J. Groenendijk, F. Roelofsen, *Inquisitive Semantics*, Oxford University Press,
  2018]; the statements and proofs here are self-contained.
* **Mention-some** questions can have overlapping resolving states that no total answer map
  reproduces: on three situations with two witnesses (`mentionSome_not_partition`); the core's
  `which` questions can be of this kind, as on the input `IB` (`Inquiry.which_not_partition`).
* **Qualifications** `κ : W → Δ → Bool` parameterize *which candidates a question looks at*;
  applying `κ` as a filter on situations is a different policy and can change unrelated answers
  (`qualification_not_filter`).  Two qualifications can select
  overlapping candidate sets, which then form a cover and not a partition (the set-level fact:
  `qualifications_overlap`).
* **Core answers.**  The core's polar answers are exactly presupposition-carrying Boolean answers
  (`ansEquiv`, `ansOpt_answerOf`); the core's answer partition is the kernel of that map
  (`answerSetoid_eq_ker`), and polar questions are overlap-closed issues
  (`polar_overlapClosed`).
<!-- END GENERATED: moduledoc Inquiry.Resolution -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Countermodels -->
### Inquiry.Countermodels — finite examples and countermodels (kernel-checked, semantic)

The declarations live in namespace `Inquiry.Examples`.  Every statement here is about the
**declarative semantics** (`Admissible`, `answerOf`, `semanticAnswer`, `Field`, `WhichHolds`);
none is about compiled execution.  The examples are deliberately tiny and domain-neutral; the
furnace/breaker names are labels only, and every physical relation is an explicitly supplied
constraint or report, never part of the theory.

| statement | shows |
|---|---|
| `same_verdict_different_field` | the 3-bit `Poss` record cannot carry the answer–outcome field |
| `volt_resolves`, `spin_splits_two_live`, `thermo_neutral_but_restricts` | the four discrimination grades are different |
| `hum_overlaps` | relational outcome classes need not partition |
| `thermo_indistinguishable` | an offered observation that cannot separate two answer-relevant interpretations |
| `determined_no_split`, `free_unresolved_undiscriminable`, `revision_reopens` | no single linear "phase" order |
| `revision_not_conditioning` | revision is a separate operation, not a conditioning |
| `which_marginals_lose_joint` | statuses + disjunction lose the joint answer family (and a co-reference correlation) |
| `drop_remote_unsound`, `slice_drops_supply_path` | naive slices lose a remote inconsistency / an off-hierarchy supply path |
| `leak_needs`, `leak_supplied` | a missing meaning supply is reported as a composable request |
<!-- END GENERATED: moduledoc Inquiry.Countermodels -->


## 3.2 Descriptions, reference, co-reference and attributed evidence

**How an operation entry reads.**  *Carrier* — the types the operation acts on.  *Relationship* — what it
does, stated against its counterpart (inverse, converse, dual, adjoint) when there is one.  *Standing* —
*proved* (a kernel-checked theorem); *refuted* (a countermodel shows the statement fails); *conditional*
(proved under the stated premises, refuted without them); *not provided* (the counterpart would be
meaningful but no operation is defined); *by inspection of the definition*.  *Premises* — what the proof
needs and whether a procedure checks it.  *Preserved / Lost* — what can and cannot be recovered.
*Consequence* — what a user of the operation must do because of the above.  *Lean* — the declarations;
*(countermodel)* marks a refutation.

### addCandidate / region; candidate removal / tcone_narrow

* **Carrier:** addCandidate : Input → Nat → Option Nat → Input
* **Relationship:** Adding a candidate widens every region monotonically (strictly in I2: [0] → [0,1]); widening invalidates a cached cone (widen_not_reusable); narrowing permits reuse (tcone_narrow).
* **Standing:** proved
* **Premises:** organization unchanged
* **Consequence:** Invalidation rule: candidate addition → recompute regions and cone from source; candidate removal (not provided as an operation) → narrowing reuse of T is valid.
* **Lean:** `Ops.Region.region_addCandidate`, `Ops.Region.region_addCandidate_strict`, `Combined.tcone_narrow`, `Combined.widen_not_reusable` (countermodel)

### cond (accept) / uncond (drop last constraint)

* **Carrier:** cond : Input → Fml → Input
* **Relationship:** uncond (cond I φ) = I (record inverse needs the change record: the position). Family level: Adm(cond Ifree fanStill) = Adm(cond Ifan fanStill) while Adm(Ifree) ∋ w1 true true false ∉ Adm(Ifan): the accepted state does not determine the family before acceptance.
* **Standing:** proved (record inverse); refuted (family restoration)
* **Preserved:** the record (if kept)
* **Lost:** from the family alone: which worlds were excluded before
* **Consequence:** Undoing an accepted observation is done on the input record, never on a family or verdict cache.
* **Lean:** `Inquiry.uncond_cond`, `Inquiry.accept_forgets` (countermodel), `Inquiry.accept_subset`, `Inquiry.determined_persists`, `Inquiry.Examples.same_verdict_different_field`

### addReport / retractSource; retractSource / unretract

* **Carrier:** retractSource : Input → Nat → Input
* **Relationship:** Retraction is source-granular: Adm(retract (addReport I r) r.source) = Adm(retract I r.source). It undoes the acceptance exactly (same family and semantic answer) when the source had no other report; otherwise not: Irep + second report of source 0, then retract 0 reopens the determined verdict. Record level: unretract (retract I s) = I.
* **Standing:** conditional
* **Premises:** freshness of the source for the inverse
* **Lost:** all constraints of the source's other reports
* **Consequence:** A report-level retraction operation (not source-level) is the missing counterpart if per-report undo is wanted: not provided; source-level retraction is the provided revision operation.
* **Lean:** `Inquiry.retract_addReport_same`, `Inquiry.retract_addReport_fresh`, `Inquiry.retract_addReport_fresh_answer`, `Inquiry.unretract_retract`, `Inquiry.semanticAnswer_congr`, `Inquiry.retract_addReport_not_inverse` (countermodel), `Inquiry.Examples.revision_reopens`, `Inquiry.Examples.revision_not_conditioning`

### cond / addCandidate

* **Carrier:** Input → … → Input
* **Relationship:** They edit different fields and commute as records; one restricts, the other enlarges the family; neither undoes the other.
* **Standing:** proved
* **Consequence:** Order of these two edits is irrelevant to the result; caches must be invalidated by both.
* **Lean:** `Inquiry.cond_addCandidate_comm`, `Inquiry.addCandidate_superset`


## 3.3 Organization, constituents, links and supply

### Cascade.Org.reachSet (bearers whose container reaches Y) / forward "what b reaches"

* **Carrier:** reachSet : Fin O.n → Nat → List Nat
* **Relationship:** Only the backward direction exists as an atom (`reaches t Y ℓ`); the forward section is constructible from fwd/back duality but has no consumer.
* **Standing:** not provided
* **Premises:** acyclicCheck (mem_reachSet)
* **Consequence:** Not provided: no procedure in this book needs the forward section.
* **Lean:** `Cascade.Org.mem_reachSet`

### Org.constSet a (downward: bearers below blob a) / regC b (upward: blobs above bearer b)

* **Carrier:** constSet : Fin O.n → List Nat; regC : … → (b : Nat) → Costed BM
* **Relationship:** b ∈ O.constSet a ↔ bget (regC … .all b).val a = true; as candidate regions: Reduce.region I dm (.d d) = Ops.regList I sh d (list equality); consumer: Ops.es2 I sh = (Reduce.reduceView …).es.
* **Standing:** proved
* **Premises:** acyclicCheck (for constSet) and the rank certificate (for regC); both are proved checks; neither implies the other
* **Preserved:** the relation ConstituentOf restricted to allowed blobs
* **Lost:** per-bearer identity: the region (union over candidates) does not determine the candidate bearers (co-located bearers 0,1 in one atomic blob give equal regions)
* **Consequence:** The reduced view and the direct route retain the identical edge list, so every theorem about one transfers to the other; the direct route's polynomial per-bearer computation replaces the descendant-list computation without changing meaning. Because the union loses bearer identity, final evaluation must keep per-bearer regions (Ops.route uses Reg b), which it does.
* **Lean:** `Ops.Region.constSet_iff_regC`, `Ops.Region.region_eq_regList`, `Ops.Region.es2_eq_reduceView`, `Ops.Region.region_not_injective_bearer` (countermodel), `Cascade.Org.mem_constSet`, `Ops.regC_get`, `Ops.reg_iff`

### LinkSem … .atomic / LinkSem … .all

* **Carrier:** Descent
* **Relationship:** atomic ⊑ all: every atomic-descent link is an all-descent link (same edges, bound); the converse fails: a whole-level edge 0→2 links under all and is vacuous under atomic.
* **Standing:** proved / refuted
* **Consequence:** "yes" transfers from atomic to all; "no" from all to atomic. Changing the descent rule is a change of meaning (supply replacement), not a reduction.
* **Lean:** `Prep.Descent.linkSem_atomic_all`, `Prep.Descent.descent_converse_fails` (countermodel)

### introduce (append) / withdraw (name-keyed filter)

* **Carrier:** Catalogue := List (Nat × Supply); introduce, withdraw : Catalogue → … → Catalogue
* **Relationship:** prepare depends on a catalogue only through lookup. withdraw S n is the greatest catalogue below S (Keeps order) leaving n unsupplied: Keeps g (withdraw S n) ↔ Keeps g S ∧ lookup g n = none (right adjoint of the inclusion of n-free catalogues). Hence every request prepared by an n-free sub-catalogue survives withdrawal with the same question; a slot of n reports missing meaning. withdraw ∘ introduce restores the lookup exactly when n was fresh; re-introducing a supplied name is a no-op (first match wins).
* **Standing:** proved
* **Premises:** freshness for the left inverse
* **Preserved:** lookup function
* **Lost:** list order/duplicates (irrelevant to prepare)
* **Consequence:** Withdrawal has an exact survival rule (consumer: prepare_mono). Introduction cannot replace a meaning; replacement needs its own operation (next entry).
* **Lean:** `Prep.Catalogue.lookup_withdraw`, `Prep.Catalogue.keeps_withdraw`, `Prep.Catalogue.keeps_withdraw_iff`, `Prep.Catalogue.prepare_survives_withdraw`, `Prep.Catalogue.prepare_congr_lookup`, `Prep.Catalogue.prepare_withdraw_mono`, `Prep.Catalogue.slotNeed_withdraw`, `Prep.Catalogue.withdraw_introduce_fresh`, `Prep.Catalogue.introduce_supplied_noop`, `Prep.prepare_mono`, `Prep.lookup_resupply`

### replace (shadow) / restore (from recorded old entry)

* **Carrier:** replace : Catalogue → Nat → Supply → Catalogue; restore : Catalogue → Nat → Option Supply → Catalogue
* **Relationship:** replace S n s = (n,s) :: S keeps S as its tail (replace_tail), so the complete representation and the lookup behavior before the replacement are restorable from the full result itself; information is lost only after the lookup projection (replace_forgets). restore_replace restores lookup semantics from a change record. Lookup semantics, complete representation and history are three different restoration targets.
* **Standing:** proved
* **Premises:** the change record lookup S n : Option Supply
* **Preserved:** new meaning of n; all other names
* **Lost:** old meaning of n (unless recorded)
* **Consequence:** A replacement must log the displaced Option Supply; with that one datum restoration is exact and cheap, without it impossible.
* **Lean:** `Prep.Catalogue.lookup_replace`, `Prep.Catalogue.restore_replace`, `Prep.Catalogue.prepare_restore_replace`, `Prep.Catalogue.replace_forgets` (countermodel), `Prep.Catalogue.withdraw_replace_loses` (countermodel), `Prep.Catalogue.replace_tail`

### appendLaws / law withdrawal

* **Carrier:** appendLaws : Input → List Law → Input
* **Relationship:** Appending laws is conservative for every old supported question (semanticAnswer_appendLaws); withdrawal is record truncation (argument not formalized) and turns questions using the law into `law` needs.
* **Standing:** not provided (withdrawal operation); proved (conservativity)
* **Premises:** checkWF, checkQ
* **Consequence:** The law counterpart of catalogue withdrawal; no law-withdrawal operation is provided.
* **Lean:** `Inquiry.semanticAnswer_appendLaws`, `Inquiry.needs_blocks_run`


## 3.4 Exposition: attributions, inquiry beyond a verdict

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### Attributions, policies, laws and constraints

A report "this pipe leaks" can exist whether or not the pipe is the leaking one.  In the core a
`Cascade.Report` records a source, a description, an attribute and a claimed Boolean value.  A
**policy** (`Cascade.Policy`) says what the report imposes on admissible interpretations
(`Cascade.reportHolds`):

* `record` — nothing;
* `ifDenotes` — the claim holds *if* the description denotes;
* `strict` — the description denotes *and* the claim holds.

The policies have exactly their stated logical effect.  Recorded reports are inert
(`Cascade.record_reports_inert`).  `strict` implies `ifDenotes` (`Cascade.strict_imp_ifDenotes`)
and is strictly stronger (`Cascade.ifDenotes_not_strict`).  Strict reports force denotation
(`Cascade.strict_forces_denotation`), and two strict reports with conflicting values about one
attribute forbid co-reference of their descriptions (`Cascade.strict_conflict_forbids_coref`).
The last is a consequence *of the strict policy*, not evidence that two observers saw different
motors.  With conflicting testimony about two descriptions, whether they co-refer is open under
`record` and determined *no* under `strict` (`Cascade.Examples.Inference.conflict_run`).  If strict
reports leave no admissible interpretation, the outcome is "no admissible situation", not a licence
to infer anything.

Under the three policies, the question "does the attribute hold of the bearer of d0?" (presupposing
that d0 refers), for a description that may fail to refer and a report that it holds, has the
possible answers {yes, no, inapplicable} under `record`, {yes, inapplicable} under `ifDenotes`, and
the determined answer *yes* under `strict` (`Cascade.Examples.Inference.testimony_run`).

Two further kinds of supplied content are kept apart.

* **Definitional laws** (`Cascade.Law`) are parameterized formula bodies; law `i` may call only
  laws `< i`.  A question that calls a law expands its meaning.  Adding laws is conservative for
  every question that does not use them (`Inquiry.semanticAnswer_appendLaws`), and a question that
  uses an unsupplied law is refused as out of scope, not answered (`Inquiry.needs_blocks_run`,
`Inquiry.needs_outOfScope`).  A supplied
  response law over a finite kind is exactly a definitional law
  (`Cascade.Examples.Inference.response_translate`).
* **Constraints** restrict the admissible family.  Adding one can only remove interpretations, and
  answers under it are the answers of the restricted family (`Cascade.constraint_monotone`,
  `Cascade.answerOf_withConstraints`).

A physical regularity intended to rule out arrangements is therefore supplied as a constraint,
with its warrant supplied by whoever supplies it.  A report about one bearer can settle a question
about another through a supplied law: the motor question is *no* with a report about the breaker
and open without it (`Cascade.Examples.Inference.motor_breaker_run`).

Attribute values in the core are Booleans.  Units, tolerances and probability are not represented.
Richer predicates are defined through the vocabulary-extension interface, with proofs (`technical/04_core_evaluation_and_relevance.md`).

### Observation fields, discrimination, referents and missing supply

#### Observation schemas and the answer–outcome field

`Inquiry.cond I φ` appends a formula to the input's world-restricting constraints. Its admissible family is exactly the admissible interpretations of *I* satisfying φ (`Inquiry.admissible_cond_iff`), answers per interpretation do not change (`Inquiry.answerOf_cond`), and validating it is validating *I* plus a linear scope check of φ (`Inquiry.checkWF_cond`), so a catalogue of conditionings needs one organization check. Conditioning has two roles that are never confused: *hypothetical* ("were outcome *o* accepted, which answers would remain?"; nothing changes) and *update* (an outcome has been supplied and an explicit policy accepts it, this chapter).

An observation schema `Inquiry.Obs` is a name and a finite list of outcome formulas; outcome *o* is predicted in *W* when its formula holds there (`Inquiry.Obs.Predicts`). The relation is set-valued: an interpretation may predict several outcomes, one, or none. Whether the observation can be performed and whether its formulas are physically right is supplied from outside this book.

**Definition.** `Inquiry.Field I q m a o` holds when some admissible interpretation answers *a* to *q* and predicts *o*; *o* is feasible when some admissible interpretation predicts it.  It is the answer field (Book I, §2) of the pair (answer, predicted outcome) over the admissible interpretations taken with each outcome they predict (`Inquiry.field_iff_answerField`).

**Propositions.** The field *is* conditioning: for an outcome in range, `Field I q m a o` iff *a* is a possible answer of `cond I (m.out o)` (`Inquiry.field_iff_cond`). Hypothetical effects of an observation are therefore computed by the core evaluator, not by a second logic of observation. An outcome is feasible iff its slice is nonempty (`Inquiry.feasible_iff_field`). For a total schema the possible answers are the union of the slices (`Inquiry.poss_of_total`). For any sound solver (`Inquiry.Solver.Sound`; the core's polar procedure is one, `Inquiry.polarSolver_sound`) and a schema whose formulas pass the scope check, a verdict computed on a slice has exactly the answers of the field there (`Inquiry.slice_sound`); without a budget every slice is a verdict (`Inquiry.slices_complete`).

#### Discrimination

A schema may *split* (some feasible outcome excludes a possible answer), *reduce* (every feasible outcome excludes one), *resolve* (every outcome leaves at most one answer) or *cover* (every possible answer survives in some slice). `Inquiry.analysis_sound` proves that the computed flags mean exactly these statements, provided the solver is sound, the schema is ready, the supplied base answer set is correct, and every slice was computed; an exhausted slice gets no guarantee. `Inquiry.inspect_schema_sound` lifts this to the report.

**Worked countermodel.** `Inquiry.Examples` has one description, "the blower motor", with one candidate bearer and three Boolean attributes: energized, shaft free, thermostat display on. `Ifan` carries the supplied constraint "not (energized and free)"; `Ifree` carries none. "Is the motor energized?", presupposing that the description refers, is underdetermined {yes, no} in both (`Inquiry.Examples.fan_verdict`, `Inquiry.Examples.free_verdict`). Yet the outcome "shaft spins freely" excludes *yes* in `Ifan` and not in `Ifree`, so the possible-answer record cannot carry the field (`Inquiry.Examples.same_verdict_different_field`). The voltage test resolves (`Inquiry.Examples.volt_resolves`); the spin test splits without resolving (`Inquiry.Examples.spin_splits_two_live`); the thermostat display leaves both answers under both outcomes while still excluding admissible interpretations, reducing a family but not the inquiry (`Inquiry.Examples.thermo_neutral_but_restricts`); the hum test's outcome classes overlap (`Inquiry.Examples.hum_overlaps`). There is no linear order of phases: a determined verdict admits no splitting schema (`Inquiry.Examples.determined_no_split`, a general theorem), and an underdetermined inquiry need not be discriminable by the supplied catalogue (`Inquiry.Examples.free_unresolved_undiscriminable`).

Schemas are ranked by a declared objective, the worst case over feasible outcomes of the number of remaining answers (`Inquiry.rank`); no probabilities are assumed. The ranking does not measure referent refinement, and the `which` inspector takes no observation catalogue.

#### Referents

An observation may narrow which declared candidates a description can denote without changing the polar answers. The yes-bit of a sound solver's verdict on the probe of `Inquiry.refFml d c` is exactly "some admissible interpretation gives *d* the referent *c*" (`Inquiry.refField_sound`), and a second probe asks whether an outcome excludes any admissible interpretation at all (`Inquiry.probe_sound`). With the slices, the report shows whether a supply would narrow the answers, the candidate bearers, neither, or both.

#### Missing formal supply

`Inquiry.needs` lists what a question lacks on an input, read off the question and the declared vocabulary alone: an undeclared description, a blob outside the organization, a law slot without a law of the required arity, or an unbound variable (a defect of the question). The list is empty exactly when the core's scope check passes (`Inquiry.needs_nil_iff`, `Inquiry.questionNeeds_nil_iff`); a nonempty list is reported by `Cascade.Reference.run` as `unsupported`, whatever the reports, constraints or candidates (`Inquiry.needs_blocks_run`), and on a well-formed input with the reason `outOfScope` (`Inquiry.needs_outOfScope`). A need is about meaning, not evidence: it is never `underdetermined` (meaning supplied, interpretations disagree), `noAdmissible` or `exhausted`.

*Example.* "There is a leak here" applies an unsupplied law slot to the stain description; its need list is exactly that law (`Inquiry.Examples.leak_needs`), and supplying a law of the right arity, with any body, removes it (`Inquiry.Examples.leak_supplied`). *Not provided:* nothing discovers from the word *leak* that a wetness law is needed. Supplied meanings are checked against supplied contracts in `technical/07_typed_and_joint.md`; inferring adequate domain knowledge from an uninterpreted word is not provided anywhere in this book.

### Accepting evidence, revising the model, issues and locality

#### Accepting an outcome is not revising the model

| operation | changes | effect on the admissible family |
|---|---|---|
| another question or qualification | the question | none |
| a definitional law | the laws | none (`Inquiry.admissible_appendLaws_iff`) |
| accepting an outcome, `Inquiry.accept` | the constraints | restriction (`Inquiry.accept_subset`) |
| revision: `Inquiry.addCandidate`, `Inquiry.retractSource` | candidates, a source's policy | may grow (`Inquiry.addCandidate_superset`, `Inquiry.retractSource_superset`) |

Accepted outcomes only remove possible answers (`Inquiry.accept_possible_mono`). A determined answer survives any conditioning or becomes `noAdmissible` (`Inquiry.determined_persists`), and accepting an outcome no admissible interpretation predicts gives `noAdmissible` (`Inquiry.infeasible_outcome_noAdmissible`), never a confident verdict. A law supply is conservative for every question supported before it (`Inquiry.semanticAnswer_appendLaws`).

**Countermodel.** In `Inquiry.Examples.Irep` a strict source reports "the motor is not energized" and the motor question is determined *no*; relaxing the source to `record` makes it underdetermined (`Inquiry.Examples.revision_reopens`). No list of accepted formulas turns `Irep` into the revised state (`Inquiry.Examples.revision_not_conditioning`), since every conditioning is contained in the family it conditions (`Inquiry.condAll_subset`). A determined verdict is relative to its information state.

#### Questions as answer maps and as issues

`Inquiry.Resolution` works over an arbitrary type of situations. A total single-answer question with an applicability condition is a map to Option *A*; its kernel partitions the applicable situations (`Inquiry.Resolution.applicable_partition`). Presupposition failure is not *no*: coding it as *false* merges a determined "inapplicable" with a determined "no" (`Inquiry.Resolution.presup_vs_false`, `Inquiry.Resolution.inapplicable_vs_no`), and partial applicability is its own outcome (`Inquiry.Resolution.partial_presup`).

An *issue* is the set of information states that resolve it, following the inquisitive representation of questions (Ciardelli, Groenendijk and Roelofsen 2018); the proofs are self-contained. Partition questions are a special case, polar questions a special case of those (`Inquiry.Resolution.polar_eq_partIssue`), and over finitely many situations a covering, downward-closed issue is a partition issue iff its resolving states are closed under overlapping unions (`Inquiry.Resolution.partition_iff_overlapClosed`). A mention-some issue can fail this: on three worlds and two witnesses no total answer map of any type reproduces them (`Inquiry.Resolution.mentionSome_not_partition`). Qualifications are question parameters, not world filters: filtering situations by a qualification can change the answer to an unrelated question (`Inquiry.Resolution.qualification_not_filter`), and two qualifications may select overlapping candidate sets, which then form a cover and not a partition (the set-level fact is `Inquiry.Resolution.qualifications_overlap`).

On a core input, a finite issue `Inquiry.Issue` is a list of alternative formulas, possibly overlapping or not covering; alternative *k* is possible iff *yes* is possible for ⟨true, alternative *k*⟩ (`Inquiry.issue_alt_possible_iff`). A polar question is the three cells presupposition ∧ body, presupposition ∧ ¬body, ¬presupposition, exclusive and exhaustive in every interpretation (`Inquiry.polarIssue_partition`) and recovering the possible answers exactly (`Inquiry.polarIssue_possible_iff`). Which alternatives hold *together* is not represented; that is `Prep.jointFamily` (`technical/05_requests_reduction_public.md`).

#### `which` questions

In *W*, a description *x* answers `which κ p` iff it is declared and κ and *p* hold of it in *W* (`Inquiry.WhichHolds`); the qualification selects descriptions within each interpretation, and an answer is a description, not a bearer. On the input `IB` the issue of a `which` question is not overlap-closed, so no total answer map has exactly its resolving states (`Inquiry.which_not_partition`); this is why `Cascade.Reference.run` reports `which` as unsupported (`Cascade.Reference.run_which`).

Three derived objects are computed by polar questions after appending one definitional law, which leaves the family unchanged (`Inquiry.admissible_withWhich_iff`), and are not identified: per-description statuses, sound and complete (`Inquiry.whichStatus_sound`, `Inquiry.whichStatus_complete`); the definite disjunction "some description is an answer", which can be determined *yes* while no description is certainly an answer; and the joint answer-set family `Inquiry.whichFamily`, one polar run per candidate subset under an explicit cap, exact when the candidate list contains every possible answer and every run returned a verdict (`Inquiry.whichFamily_correct`). Inputs `IA` (exactly one of two descriptions refers to bearer 0) and `IB` (at least one does) have the same statuses and the same determined disjunction, yet only in `IB` can both descriptions be answers together, co-referring (`Inquiry.Examples.which_marginals_lose_joint`).
