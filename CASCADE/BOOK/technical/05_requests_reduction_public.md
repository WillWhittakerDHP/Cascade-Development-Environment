# Reference 5 — Requests with supplied link meanings: preparation, reduction and the admitted public route

One question shape followed through to counted answers: bounded, possibly gated, directed reachability
between the referents of two descriptions through a supplied link meaning.  Preparation with supplied
meanings, settlement and the reduced view, the route cone and the certified direct class, the combined
cone and admission, and the public route with its resource contract.  Resource contracts are stated in an
abstract work model; no count is a statement about machine time.

## 5.1 Preparation

<!-- BEGIN GENERATED: moduledoc Prep.Request -->
### Prep.Request — an inquiry *before* its relations have a supplied meaning

A `Request` is the object that exists **before preparation**. It is the core formula syntax plus
*open relation slots* `slot name args`. A slot carries a **name and argument descriptions only**: it
has no formula, no table and no meaning inside the request. ("Is the tub in *direct solid contact*
with the ceiling below?" names a relation; it does not say what the relation is.)

The declarative meaning of a request is therefore a **function of a slot interpretation**
`σ : SlotInterp` (`rsem`, `rAnswerOf`, `rSemanticAnswer`).  Nothing here gives an unsupplied slot
a default meaning: there is no `rsem` without `σ`.  `Prep.Examples.missing_meaning_not_a_value`
shows two interpretations of one slot under which the same request, on the same input, has two
different *determined* answers — a request with a missing meaning has no answer to be uncertain
about, which is a different situation from `underdetermined`.

`elabR c r` replaces every slot by the formula a compile function `c` returns. `elabR_correct` is
the generic correctness statement: if `c` is exact for every slot that occurs in `r` (a hypothesis
discharged in `Prep.Prepare` from the *constructed* compilations of `Prep.Supply`, never assumed
there), the elaborated formula means what the request means.
<!-- END GENERATED: moduledoc Prep.Request -->

<!-- BEGIN GENERATED: moduledoc Prep.Supply -->
### Prep.Supply — inspectable supplies of meaning, and the representations *constructed* from them

A `Supply` is **data** a caller (for instance an inspection method) hands over to give a relation
slot a meaning.  It contains primitive facts only — a bearer table; a selection of the
organization's blob edges with, for each, the condition under which that edge carries the
relation, a step bound and a descent rule.  It contains **no formula for the slot, no answer
table and no proof**.  Two things are then defined *independently of each other*:

* `Supply.Sem` — the declarative meaning of the relation, over interpretations, the declarative
  Harel constituency `FinHigraph.ConstituentOf` (σ* via `ReflTransGen`) and an inductive
  gated walk `GWalk`.  It mentions no formula.  It does use one executable helper, the
  admitted-edge filter `Descent.edgesOf` (shared with the construction); `mem_edgesOf` states
  what that filter means as a proposition.
* `Supply.compile` — the formula that preparation **constructs** from the supply and the
  input's organization.

`compile_correct` proves them equal for every input, interpretation, law list and environment.
The formula is constructed by `compile`, not by the supplier (contrast `Cascade.Vocab`, where the
supplier hands over `translate` *and* its proof `correct`).

#### Harel content actually used — and what is merely supplied

For `link edges ℓ dm`, two descriptions `x`, `y` are related when `x` refers to a bearer `b`,
`y` to a bearer `c`; some blob `a` with `b` among its σ*-constituents and some blob `z` with `c`
among its σ*-constituents are joined by a walk of **at least one** and at most `ℓ` admitted
supplied edges, every one of whose gates holds **in the same interpretation**.

* **Hierarchy (σ\*)** enters through constituency at the two ends of a walk: an edge drawn at a
  *whole* reaches the bearers of its atomic descendants only under `Descent.all`.
* **Edges are blob-to-blob (set-to-set).**  Harel 1988 leaves the member-level reading of a
  whole-level edge to the application, and names the all-to-all reading as common but optional.
  That choice is therefore a field of the supply (`Descent`): `all` is all-to-all descent at the
  ends; `atomic` admits only supplied edges both of whose blobs are atomic.
* **Edge meaning is application-supplied**: which edges carry the relation, and when (`Gate`).
  The organization's edges are untyped, so the *selection* is not derived from Harel structure;
  the organization only whitelists it (`Prep.Supply.problems`).  `GWalk` walks the *admitted
  supplied* edge list; no theorem here relates it to `Cascade.FinHigraph.Walk` or to the
  `reaches` atom.
* π (orthogonal components) is **not** used by this construction; it remains available to
  requests through the core `member` / `inComponent` atoms in `base` formulas.

#### Two constructions for one meaning

`linkFml` uses a backward frontier (`back1`) when no admitted edge is gated, and a bounded
unrolling (`gReach1`) otherwise; the switch is syntactic (`allAlways`), so a single gated edge
unrolls the whole link.  The unrolling is a formula *tree*: its size grows like (out-degree)^ℓ
per endpoint pair.  Both are proved exact for the same `Sem` (`linkFml_correct`).  The
exponential growth is a property of **this construction**, not of the relation: when no admitted
edge is gated the backward frontier gives a formula of size `O(n²)` (`linkFml_size_static`), and
no sub-exponential construction for gated links is given here.
<!-- END GENERATED: moduledoc Prep.Supply -->

<!-- BEGIN GENERATED: moduledoc Prep.Validate -->
### Prep.Validate — what a request must satisfy before any supplied meaning is consulted

A request is **valid on an input** (`requestValid`) when the input is well formed, the arguments of
its slots are in scope (`argNeeds`), and its **skeleton** — the request with every slot replaced by
`tt` (`Request.skeleton`) — passes the evaluator's scope check (`Cascade.Input.checkQ`).  Validity
consults no catalogue: it concerns only the input and the request's own vocabulary.

* `fmlOK_elabR` — the scope check of an elaborated formula is **exactly** the scope check of its
  skeleton together with the scope check of each slot's compiled formula at the binder depth where
  the slot occurs (`RFml.slotsAt`).
* `prepare_ready_valid` — a request that preparation admits is valid; `prepare_blocked_of_invalid` —
  an invalid request is blocked by preparation.  Refusing invalid requests therefore never refuses a
  request that has a prepared meaning.
* `prepare_blocked_supply` — on a **valid** request, every reason preparation blocks concerns the
  supplied meanings: either every listed need is about a slot's supply (`PNeed.concernsSupply`), or
  some supplied slot compiles to a formula that is out of scope where the slot occurs.  A refusal of a
  valid request for a blocked preparation is therefore a refusal for missing or defective supplied
  meaning, never a statement about the input or the request's own vocabulary.
<!-- END GENERATED: moduledoc Prep.Validate -->

<!-- BEGIN GENERATED: moduledoc Prep.Prepare -->
### Prep.Prepare — preparing a question, and composing preparation with assessment

**Preparation** is the executable `prepare S I r`: from a catalogue `S` of supplied meanings, an
input `I` and a request `r` it returns either

* `ready q` — a concrete `Question` whose prerequisites for the evaluator have been
  *checked* (`I.checkWF`, `I.checkQ q`), or
* `blocked needs` — a non-empty list of precise unmet requirements (`PNeed`).

`prepare` never calls the evaluator and never inspects an answer; it does not change the input.

**Assessment** is the core evaluator `Cascade.Reference.run` (or the sound-and-complete
`Inquiry.localSolver`).

The theorems, in the order they compose:

| | statement | kind |
|---|---|---|
| `prepare_ready_iff` | `ready q` ⇔ the input validates, no slot or slot-argument need remains, `q` is the constructed question and it passes the evaluator's own scope check | characterization of the procedure |
| `prepare_fidelity_answer` / `prepare_fidelity` | if `ready q`, then for **every** slot interpretation `σ` extending the catalogue at `I`, `q` has the request's answer in every interpretation, hence the request's semantic answer | **preparation fidelity** (source request ↔ prepared question) |
| `Cascade.Reference.run_eq_semanticAnswer` | (core theorem) | evaluator correctness |
| `prepare_then_run` | `ready q` ⇒ `Reference.run I (.polar q) none = verdict (rSemanticAnswer σ I r)` | **composition**: the source request under the stated supply |
| `prepare_then_run_budget`, `prepare_then_local` | budgeted and local-slice forms | |
| `prepare_blocked_ne_nil`, `prepare_missing_meaning`, `prepare_blocked_or_ready` | blocked results are never empty; an unsupplied slot is reported as `meaning`; every result is `ready` or `blocked` | blocked side |
| `prepare_mono` | adding supplies never changes an already-prepared question | supplies compose |
| `prepare_alt_supplies` | two catalogues with the same meaning on this input give the same semantic answer (a congruence) | supplies with one meaning |
| `verdict_requires_prepared` | a verdict presupposes validation and scope (bookkeeping) | |

`ExtendsAt σ S I` quantifies over all completions of the catalogue (on the input at hand), so
the statements need no default meaning for unsupplied names: a `ready` result does not depend
on them.  `exists_extends` shows a completion always exists.
<!-- END GENERATED: moduledoc Prep.Prepare -->

<!-- BEGIN GENERATED: moduledoc Prep.Joint -->
### Prep.Joint — a question as a family of alternatives **with its joint patterns**

`Inquiry.Issue` records, per alternative, whether it is possible.  It loses which alternatives
hold *together* (`Inquiry.Examples.which_marginals_lose_joint`).  Here the answer to a family of
`k` alternatives is the set of **realized patterns**: Boolean vectors `v` such that some
admissible interpretation makes alternative `i` true exactly when `v i` is.

* `Realized I alts v` — the declarative definition;
* `patternFml alts v` — the formula of one pattern;
* `jointFamily I alts b` — the executable: one polar run per pattern, **`2^k` runs**
  (`length_patterns`).  The exponential output is the price of the joint family and is not
  hidden: `k` alternatives can have `2^k` realized patterns.
* `jointFamily_correct` — each run's `yes`-bit is exactly `Realized`.

The alternatives may be one request under different supplied relations ("same bathroom,
different questions"); this is how joint patterns connect to preparation: they are not a
different account of what a question is, but the shape of the *answer* when several prepared
questions must be read jointly (`jointPrepared`).  A polar question is the case `k = 1` (plus
applicability), cf. `Inquiry.polarIssue_partition`.
<!-- END GENERATED: moduledoc Prep.Joint -->

<!-- BEGIN GENERATED: moduledoc Prep.Ops -->
### Prep.Ops — preparation operations and what each one changes

A preparation `State` is (catalogue of supplied meanings, input, request).  Five operations act
on it.  They are **different kinds of act**, distinguished by theorems, not by labels:

| operation | what it touches | proved effect on the admissible family | effect on the request |
|---|---|---|---|
| `supply n s` — give slot `n` a meaning | catalogue | none: the input is untouched (`run_meaning_scope_input`) | text unchanged; supplies already in the catalogue keep their meaning (`Prep.keeps_append`); **a second supply for an already supplied name is ignored** (`resupply_ignored`) |
| `rescope κ` — qualify the question | request | none | a **different question**: `rescope_answer` (the unqualified answer where `κ` holds, `inapplicable` elsewhere) |
| `accept φ` — admit evidence as accurate | input (constraints) | can only shrink (`family_narrow`) | text unchanged |
| `addCandidate d o` — an added candidate referent | input (candidates) | can only grow (`family_widen`) | text unchanged |
| `retract src` — withdraw trust in a source | input (policy) | can only grow (`family_widen`) | text unchanged |

`family_exact`, `family_narrow`, `family_widen` are the three composition laws for traces; they
are list-lifts of the `Inquiry` lemmas (`admissible_cond_iff`, `addCandidate_superset`,
`retractSource_superset`).  For a trace that mixes narrowing and widening operations **no**
monotone relation holds in general (`Inquiry.Examples.revision_reopens` is the countermodel);
none is claimed.

**Not proved, and not true in general:** that an operation preserves *readiness*.  `accept φ`
with an out-of-scope `φ` makes the input fail validation, so a request that was `ready` becomes
`blocked [inputMalformed]`.  **Not available:** replacing or withdrawing a supplied meaning;
evidence that mentions a slot (`accept` takes a core formula); extending the organization.

Three kinds of change are distinct here: changing the *question* with the situation fixed
(`supply`, `rescope`: the family is literally unchanged), changing the *evidence* with both fixed
(`accept`, `retract`), and changing the *candidates* (`addCandidate`).  Changing the *situation*
(a state change) is **not** an operation of this file: the theory has no transition structure.
<!-- END GENERATED: moduledoc Prep.Ops -->

<!-- BEGIN GENERATED: moduledoc Prep.CatalogueRevision -->
### Prep.CatalogueRevision — introducing, withdrawing, replacing and restoring supplied meanings

The operations of a catalogue of supplied meanings, each with its counterpart.  The prepared
question depends on a catalogue only through `lookup` (`prepare_congr_lookup`).  Withdrawal is the
greatest `n`-free catalogue below the original (`keeps_withdraw_iff`), so it preserves every request
prepared without `n` (`prepare_survives_withdraw`) and undoes a fresh introduction
(`withdraw_introduce_fresh`); re-introduction is a no-op (`introduce_supplied_noop`).  Replacement
keeps the replaced catalogue as the tail of its result (`replace_tail`) and is restored exactly from
the recorded replaced entry (`restore_replace`, `prepare_restore_replace`); after the `lookup`
projection the recorded entry is necessary (`replace_forgets`, `withdraw_replace_loses`).
<!-- END GENERATED: moduledoc Prep.CatalogueRevision -->

<!-- BEGIN GENERATED: moduledoc Prep.DescentOrder -->
### Prep.DescentOrder — the descent rule is an ordered supply parameter

A link under atomic descent is a link under all-to-all descent for the same edges and bound
(`linkSem_atomic_all`), not conversely (`descent_converse_fails`).
<!-- END GENERATED: moduledoc Prep.DescentOrder -->


## 5.2 Reduction

<!-- BEGIN GENERATED: moduledoc Reduce.Walk -->
### Reduce.Walk — conservative reachability and the question-directed edge cone

A supplied link (`Prep.Supply.link`) is an *existential* route relation: two descriptions are
related when some walk of `1 … ℓ` supplied edges, **all of whose gates hold in one and the same
interpretation**, joins a blob holding the first referent to a blob holding the second.

For such a relation an edge can contribute only if it lies on a walk from a possible *source*
blob to a possible *target* blob.  This file proves the pruning rule for that fragment:

* `UWalk` — a walk that ignores gates (the conservative "may be active" graph);
* `fwdSet` / `backSet` — blobs reachable from the sources / reaching the targets within `k`
  conservative steps (`mem_fwdSet`, `mem_backSet`);
* `cone` — the supplied edges whose source is forward-reachable within `ℓ-1` steps and whose
  target reaches a target blob within `ℓ-1` steps;
* `gwalk_cone_aux` / `gwalk_cone_iff` — **every gated walk of length ≤ ℓ from a source to a target
  uses only cone edges**, so the cone preserves the walk relation between those endpoints in
  *every* interpretation (no admissibility hypothesis is needed for this step).

Scope.  This rule is proved for the existential binary-route reading of `GWalk` only.  It is not
claimed for conjunctive prerequisites, simultaneous distribution or hyperedges, which need their
own constructions.
<!-- END GENERATED: moduledoc Reduce.Walk -->

<!-- BEGIN GENERATED: moduledoc Reduce.Context -->
### Reduce.Context — admitted premises that resolve edge conditions

A gated supplied edge carries its relation only where its gate holds (`Prep.Gate.Holds`).  The
*admitted premises* of an input — its world-restricting constraints and its reports under their
explicit policies — can settle some gates in **every admissible interpretation**.  Then:

* an edge whose gate is false in every admissible interpretation can never be used by a walk
  (it is deleted);
* an edge whose gate is true in every admissible interpretation is used exactly when its
  endpoints are (its gate is replaced by `always`, which can switch the whole link to the
  polynomial frontier construction);
* every other gate is kept **symbolic, unchanged**: nothing is decided from one selected world.

What counts as "settled" is deliberately syntactic and cheap (no inference engine):

* `litsOfFml` reads the top-level conjuncts of a constraint that are attribute literals about a
  *declared description* (`attrIs a (d i) v` or its negation);
* `litsOfReport` reads a report under its policy: `strict` gives the positive literal,
  `ifDenotes` gives the negative literal of the opposite value (if the description refers, the
  value is the reported one; if it does not refer, no attribute literal about it holds);
  `record` gives nothing.

`known_sound`: every extracted literal holds in every admissible interpretation.
`gEval3_sound`: Kleene three-valued evaluation against true literals is sound.
`gwalk_ctx_iff`: in every interpretation satisfying the literals, the gated walks over the
context-resolved edge list are exactly the gated walks over the unresolved list.

This is the deterministic analogue of context-specific edge deletion (Boutilier et al. 1996,
Def. 2.3): a context makes a dependency vacuous.  The analogue is adapted, not imported: the
theorem here is about `GWalk`, not about probabilistic independence.
<!-- END GENERATED: moduledoc Reduce.Context -->

<!-- BEGIN GENERATED: moduledoc Reduce.Settlement -->
### Reduce.Settlement — what literal settlement and the plan checks do not decide, and attribution

Literal settlement is sound, not complete: it misses a tautological gate (`gEval3_taut_unsettled`,
`ctxEdges_keeps_taut`) and an atom entailed by two coupled literals (`gEval3_coupled_unsettled`); the
unate plan check rejects a constant compiled gate (`unate_rejects_constant`); the refinement reuse
condition is not necessary (`refine_not_necessary`).  On a valve example the deletion of every edge
belongs to settlement and the cone together (`valve_closed_attribution`); with the valve open,
settlement ungates an edge and deletes none, which a count of admitted edges cannot see
(`valve_open_ungates`).
<!-- END GENERATED: moduledoc Reduce.Settlement -->

<!-- BEGIN GENERATED: moduledoc Reduce.Prepare -->
### Reduce.Prepare — question-guided input reduction, its fidelity, and the sufficiency checks

#### The reduction (one link slot occurrence `slot n [t, u]`)

From the supplied link `link edges ℓ dm`, the input `I` (its organization, candidate referents and
admitted premises) and the two argument terms, `reduceView` **constructs** a `View`:

1. `es₀ := dm.edgesOf I.org edges` — the edges the descent rule admits (as in `Prep.LinkSem`);
2. `es₁ := ctxEdges (known I) es₀` — gates settled by admitted premises: settled-false edges
   deleted, settled-true edges ungated, the rest unchanged (`Reduce.Context`);
3. `S := region I dm t`, `T := region I dm u` — the blobs the descent rule allows that hold some
   **candidate** referent of a literal argument (all allowed blobs for a bound variable);
4. `es₂ := cone n es₁ S T ℓ` — the edges on some conservative `S → T` walk (`Reduce.Walk`).

**Reduction fidelity** (`reduceView_fidelity`): in every *admissible* interpretation, the
supplied link relation (`Prep.LinkSem`, its declared meaning) holds of the arguments
iff the view's meaning (`ViewSem`) does.  The hypotheses are exactly the admitted premises
(admissibility) and the organization check (`acyclicCheck`, part of `checkWF`).  Nothing is
assumed about the answer; the checker is the construction itself, proved once.

#### The procedure

`prepareR S I r B` is `Prep.prepare` with two changes: link slots are compiled from the reduced
view by the plan `choosePlan` selects; and **before any formula is built** the certified size
`C` of the whole question is computed from the views (`rBound`).  If `C > B` the result is
`notCertified C B` — "not certified by this method under this allowance", never an answer.

`assessR S I r B₁ B₂` adds a second bound, from the core: after preparation it computes
`Reference.boundPolar I q` (the proved bound on the frontier program's operation counter, computed without
states but **after full grounding and ordering**, whose work it does not bound) and solves only if
it is `≤ B₂`.  `B₁` bounds the formula size of the question before grounding; `B₂` bounds the
frontier program's counter.  Neither bounds the reduction, the size computation, validation
(`checkWF`), grounding or ordering.  The view of each slot is computed twice (once for the bound,
once for the construction).

Theorems: `prepareR_size` (ready ⇒ size ≤ C ≤ B), `prepareR_fidelity` (ready ⇒ the prepared
question's semantic answer is the request's, under the same admitted premises),
`prepareR_then_run`, and `assessR_sound` (answered ⇒ correct verdict ∧ counter ≤ bound ≤ B₂).
<!-- END GENERATED: moduledoc Reduce.Prepare -->

<!-- BEGIN GENERATED: moduledoc Reduce.Request -->
### Reduce.Request — a request-level reduction: constant folding before needs are collected

`Prep.prepare` (and `prepareR`) report a need for **every** slot occurring in a request.  That is
a requirement of *this procedure*, not a proof that the answer depends on the slot: in
`tt ∨ slot n [t, u]` the answer is *yes* under every meaning of the slot.

`simpR` folds syntactic constants (`base tt`, `base ff`) through `not`, `and`, `or`. It gives no
slot a meaning and inspects no answer. `rsem_simpR`: for **every** slot interpretation σ the folded
request means what the given request means; hence (`rSemanticAnswer_simpR`) the two have the same
semantic answer under every σ, and a slot removed by folding is genuinely not needed for this
request. `prepareS` prepares the folded request; `prepareS_fidelity` states the result for the
*given* (unfolded) request. Folding is incomplete by design: it does not detect semantic invariance
(`slot ∨ ¬slot`), only syntactic constants.
<!-- END GENERATED: moduledoc Reduce.Request -->

<!-- BEGIN GENERATED: moduledoc Reduce.Plan -->
### Reduce.Plan — the reduced link representation, its meaning, three constructions and their sizes

A **view** `V : View O` is the reduced object the constructions consume: an edge list
(context-resolved and cone-pruned), the step bound, and explicit lists of candidate source and
target blobs.  `ViewSem` is its meaning — stated over interpretations, the declarative Harel
constituency and `GWalk`, mentioning no formula and no construction.

Three constructions (*plans*) build a formula from a view; each is proved exact for
`ViewSem` in **every** interpretation (`planFml_correct`), and each has a size bound computed
from the view **without building the formula** (`planFml_size_le`):

| plan | applicable | formula | certified size |
|---|---|---|---|
| `frontier` | every edge of the view ungated | ⋁ over source/target pairs joined by a frontier walk | `4·|joined pairs| + 1` (exact) ≤ `4·|src|·|tgt| + 1` |
| `unrolled` | always | the bounded unrolling `Prep.gReach1`, one tree per pair | `unrolledSize V`, the **exact** size, by a row-by-row dynamic program |
| `valuation` | always | ⋁ over truth patterns of the *distinct* gates of the view other than `always`: pattern ∧ frontier plan on the edges active under it | `2^g·(P + 4·|src|·|tgt| + 3) + 1`, `g` distinct non-`always` gates, `P` their pattern size |

The unrolled size grows with out-degree^ℓ; the valuation size grows with 2^(distinct gates) and
not with ℓ or out-degree; the frontier size grows with neither.  `choosePlan` takes the frontier
plan when it applies, otherwise the smaller of the two other certified sizes.  **The bound is
computed before the formula exists**, so a formula whose certified size exceeds the allowance is
never built (`Reduce.Prepare`).  This protects against an oversized *formula* only: the work of
computing the view and the certificate, validation, and grounding are not bounded by it.
<!-- END GENERATED: moduledoc Reduce.Plan -->

<!-- BEGIN GENERATED: moduledoc Reduce.Improve -->
### Reduce.Improve — a scoped improvement theorem for the certified representation size

**`linkRBound_le_compile`**: for every supplied link, the size the reduced path certifies
(and then builds) is **never larger** than the exact size of the unreduced construction
(`Prep.Supply.compile`, which is `Prep.linkFml`) for the same slot on the same input.  The gated
case is `linkRBound_le_compile_gated`; the ungated case is `linkRBound_le_compile_ungated` (with
`ctxEdges_allAlways`, `cone_allAlways`, `back1_mono_static`, `compile_link_ungated_size`).  The gated
proof is structural:

* `Shrinks es' es` — `es'` is obtained from `es` by deleting edges and replacing the remaining
  edges by edges with the same endpoints and a gate whose formula is no larger.  Context resolution
  (`ctxEdges`) and the cone (a filter) both produce `Shrinks` (`shrinks_ctxEdges`,
  `Shrinks.filter`).
* the unrolled tree's size is monotone under `Shrinks` and under taking sub-lists of sources and
  targets (`gReach_size_mono`, `unrolledSize_mono`);
* the chosen plan's certified size is at most the unrolled size of the same view
  (`planBound_choose_le_unrolled`).

Scope.  This is an improvement theorem for **pre-grounding representation size** only.  It says
nothing about the solver's bound (`Reference.boundPolar`): `choosePlan` selects by representation size, and
nothing here prevents the selected plan from having a larger frontier bound than another plan on
the same reduced view.  There is no question-level corollary here.
<!-- END GENERATED: moduledoc Reduce.Improve -->


## 5.3 The direct route on the route cone

<!-- BEGIN GENERATED: moduledoc Ops.Link -->
### Ops.Link — counted implementations of the `Reduce` operations, proved equal to them

* `coneBMC` computes **exactly `Reduce.cone`** (`coneBMC_eq`), with bitmaps instead of
  list membership scans: `O(ℓ·(n + |E|))` counted steps instead of `O(ℓ·n²·|E|)`.
* `tabC` reads the organization's `sub`/`μ` functions once per blob (the declared input
  representation) into arrays.
* `rankC` / `rankOKC` is a polynomial acyclicity certificate (`n` relaxation rounds); the core `acyclicCheck` is defined by recomputing heights along containment paths, which is exponential on shared-descendant hierarchies; the compiled code runs its one-pass form `Cascade.FinHigraph.acyclicFast` instead (`Cascade.FinHigraph.acyclicCheck_eq_fast`).
* `regC` is the candidate endpoint region of one bearer, computed by backward containment
  reachability with sharing.  `regC_get` characterizes it by the declarative
  `FinHigraph.ConstituentOf` under the rank certificate alone (no `acyclicCheck`).
<!-- END GENERATED: moduledoc Ops.Link -->

<!-- BEGIN GENERATED: moduledoc Ops.Gates -->
### Ops.Gates — gates compiled over bearer-level variables, polarity, and monotone extremes

A gate of the reduced view mentions attributes of *fixed* descriptions only (the supported
class, `Ops.Class`).  Each atom `attr a d v` then speaks about the bearer-level variable `(a, b_d)`:
either the admitted premises settle it (`const`), or it is one of the `g` unsettled variables and
is read from bit `i` of a mask (`var i`, negated when `v = false`).

`cg_mono` — **monotone extremes**: if every variable occurs with one polarity only (*unate*), then
moving a mask towards each variable's enabling value can only switch edges on.  Hence some mask
gives a route iff the all-enabling mask does, and some mask gives no route iff the all-disabling
mask does (`Ops.Direct`).  This is the polarity condition under which two evaluations replace
`2^g`.  It is a solving plan, proved here; it is not a reduction of the organization.
<!-- END GENERATED: moduledoc Ops.Gates -->

<!-- BEGIN GENERATED: moduledoc Ops.Catalogue -->
### Ops.Catalogue — a minimal interface for edge operations, their composition, and two countermodels

This module gives a common interface to the *edge* operations only; heterogeneous operations
(endpoint regions, plans, request folding) keep their own types and are not forced into one type.
The `id` field of an operation is a label only.

* `LinkQ` — the bounded-route question an edge operation must preserve in one interpretation.
* `EdgeOp` — an operation on a supplied edge list with an explicit premise on the interpretation
  and its preservation contract.  `settleOp` (context settlement) and `coneOp` (route cone) are
  instances, each proved from its own theorem (`Reduce.gwalk_ctx_iff`, `Reduce.gwalk_cone_iff`).
* `EdgeOp.seq` — sequential composition: the second operation runs **on the output of the
  first** (the cone is recomputed on the settled graph; no certificate is reused), premises
  conjoin.
* `unionRoute_refuted` — a countermodel: deleting `A → C` because the union graph
  has an alternative `A → B → C` changes the answer when `A → B` needs `g` and `B → C` needs `¬g`.
* `boundedRoute_refuted` — deleting the shortcut of the ungated triangle changes the one-step
  route answer.  Static transitive reduction preserves unbounded reachability only.
<!-- END GENERATED: moduledoc Ops.Catalogue -->

<!-- BEGIN GENERATED: moduledoc Ops.Direct -->
### Ops.Direct — the reduced view evaluated directly, and the exact answer field

For a task in the class (`ClassOK`), the reduction composes the `Reduce` operations

  admitted-edge filter → context settlement (`Reduce.ctxEdges`) → candidate regions (`regC`,
  per candidate bearer) → route cone (`Reduce.cone`)

and the gates of the reduced edges are compiled over the `g` unsettled bearer-level variables.
The answer of one choice (argument referents `rx`, `ry`, mask `m`) is `ansAt`, computed by bitmap
reachability over the compiled reduced edges (`route`).

* `linkSem_iff_route` — in every admissible world, the **supplied** link relation
  (`Prep.LinkSem`) holds iff the reduced route holds under that world's mask: settlement, regions
  and cone are transported step by step, each by its own theorem (`gwalk_ctx_iff`,
  `gwalk_cone_iff`, `regC_get`).
* `possible_iff` — an answer is possible for the **request itself** iff the premises are
  feasible and some allowed choice and mask produce it.
* `evalPoss_correct` — the two direct plans compute exactly the request's semantic answer:
  `valuation` scans all `2^g` masks; `extremes` (applicable when the occurrences are unate) uses
  the two extreme masks only (`Ops.cg_mono`).
<!-- END GENERATED: moduledoc Ops.Direct -->

<!-- BEGIN GENERATED: moduledoc Ops.Class -->
### Ops.Class — the supported class: premises that are literals, gates over fixed descriptions

The certified path (`Ops.Certified`) answers polar requests `presup ⟹ slot n [x, y]` with a
gated link supply, for inputs in which

* every world-restricting constraint is a conjunction of attribute literals (`litConj`), so the
  constraints and the reports mean **exactly** their literals (`lits_iff`; `known` from
  `Reduce.Context`);
* every description a gate of the reduced view mentions is *fixed* — it has exactly one candidate
  referent and that candidate refers (`fb`);
* every literal description that is not fixed is *isolated*: its candidate bearers are disjoint
  from the fixed bearers and from every other such description's (`Isolated`).  Partial and
  unresolved reference of the request's own arguments is allowed (they need not be literal at
  all), as is partial reference of an isolated literal description.

Under these conditions the admissible interpretations are exactly described by finite choices:
the two arguments' referents among their *allowed* candidates (`allowed`), and a value for each
of the `g` unsettled bearer-level variables (`mkWorld` constructs a witness for every choice,
`mkWorld_admissible`).  A remote inconsistency is not lost: `Feasible` quantifies over **all**
declared descriptions and all literal descriptions, whether or not they occur in the request.
<!-- END GENERATED: moduledoc Ops.Class -->

<!-- BEGIN GENERATED: moduledoc Ops.Certified -->
### Ops.Certified — the certified whole path for the supported class

`runC S I r B` is the complete procedure, written once in the counted monad:

1. shape recognition (`shapeC`) and a linear parameter pass (`paramsC`: tabulation of the
   organization and the candidates, lengths and maxima);
2. **preflight**: the preparation certificate `prepBound p`, a closed-form expression in those
   parameters, is evaluated with saturating word arithmetic and compared with `B` *before* any
   reduction is run;
3. preparation (`prepC`): class check, the composed reduction (admitted edges → settlement →
   regions → cone), premise analysis, variables, compiled gates, polarity, choices;
4. plan certificates for **both** direct plans, computed from the reduced view (`solveBound`),
   and plan selection by the smaller certified total (`selectC`); the selection's own work is
   counted;
5. the chosen plan (`solveC`) and the verdict.

`runC_answered` — if the run answers, the verdict is the request's semantic answer
(every completion of the catalogue), and **the counted work of the whole run is at most the
certificate `C`, which is at most `B`**.  `runC_work_le` bounds the work of every run, refusals
included: at most `B` once the preflight passes, and the linear shape-and-parameter pass otherwise.

Primitive charges.  A *primitive* is one traversal whose per-step operation is a constant number
of word operations and constructor applications (`List.map`, `filterMap`, `contains`, `all`,
`++`, nested scans).  Its charge is an upper bound of its iteration count, including the cells a
`++` copies, the inner cells a `length` or `size` visits and the cells of a materialized
`List.range`; each primitive below states which loop it charges.  These charges are annotations:
they are the trusted base of the work model, checked by inspection.  Everything else is composed
from primitives and the counted combinators of `Ops.Costed`.
<!-- END GENERATED: moduledoc Ops.Certified -->

<!-- BEGIN GENERATED: moduledoc Ops.Counted -->
### Ops.Counted — counted versions of the preparation and reduction steps

Each function here is the code the certified path runs. Its value is proved equal to the uncounted
function (of the core, `Prep`, `Reduce`, `Ops.Class` or `Ops.Direct`) that it implements, and its
counted work is bounded. List scans go through the counted combinators of `Ops.Costed`, and formula
or gate traversals are counted recursions (one step per visited node). Where a stage is written as
`⟨value, charge⟩` — a *primitive* — the charge is an annotation stating which loop it covers; these
annotations are the trusted base of the work model, checked by inspection, not derived from an
instrumented semantics.
<!-- END GENERATED: moduledoc Ops.Counted -->

<!-- BEGIN GENERATED: moduledoc Ops.Costed -->
### Ops.Costed — an explicit counted-work model

A computation of type `Costed α` returns a value **and** the number of primitive steps it
charged.  The certified path (`Ops.Certified`) is written *once*, in this monad: the executable
runs exactly this code, and the counter it reports is the counter the theorems bound.  Nothing is
estimated after the fact.

#### The work model (declared)

* Abstract machine: a RAM with unit-cost access to an array cell (`Array.getD`,
  `Array.setIfInBounds`), unit-cost comparison / addition / `testBit` on machine words, and
  unit-cost list cons-cell visits.
* Every list traversal charges one step per cell visited plus one for the end of the list
  (`mapC`, `filterC`, `anyC`, `foldlC`); every array allocation of size `n` charges `n + 1`.
* Word-size assumption: every natural number compared or added in unit time is below `2^62`.
  For counts, lengths and certificates the certified path enforces this itself: it refuses
  unless the allowance `B` is below `2^62`, its certificate arithmetic saturates at `2^62`
  (`Ops.Certified`: `satAdd`, `satMul`, `satPow2`), and every count it relies on is bounded
  by the certificate.  For *identifiers* in the input (blob, description, bearer and attribute
  numbers) it is an assumption about the input representation, stated and not checked.  *Masks*
  (numbers below `2^g` for `g` unsettled variables) are built and tested only when they fit:
  `Ops.runC_answered_wordRange` proves it for every answered run, and the extremes plan is used
  only below 62 unsettled variables.
* Primitive charges written as `⟨value, charge⟩` are annotations (the trusted base): each states
  the loop it covers and is checked by inspection, not derived from an instrumented semantics.
* What is **not** modeled: the Lean runtime's own allocation, reference counting and garbage
  collection; closures supplied *as input* (the organization's `sub`/`μ` functions) are read once
  per blob and charged by the length of the list they return (the declared input representation
  is their tabulation).
<!-- END GENERATED: moduledoc Ops.Costed -->

<!-- BEGIN GENERATED: moduledoc Ops.Bitmap -->
### Ops.Bitmap — blob sets as bitmaps, and counted bounded reachability

The list-based cone of `Reduce.Walk` (`Reduce.fwdSet`, `Reduce.backSet`) represents blob sets as
lists and tests membership by scanning (`O(ℓ·n²·|E|)` list operations). Here a blob set is an `Array
Bool` of size `n` and one relaxation step costs `O(n + |E|)` counted steps. The membership theorems
are stated for an arbitrary step relation given by an edge list, a source/target projection and a
costed activity test, so that the same code serves the conservative cone (every edge active) and the
gated evaluation (an edge active when its compiled gate holds under an assignment).
<!-- END GENERATED: moduledoc Ops.Bitmap -->

<!-- BEGIN GENERATED: moduledoc Ops.Region -->
### Ops.Region — ancestors versus constituents: two sections of one relation

The downward region of `Reduce` (`Reduce.region`, through `Org.constSet`) and the direct route's
upward per-bearer region (`Ops.regList`, through `Ops.regC`) are the two sections of one relation
`ConstituentOf` (`constSet_iff_regC`); they are equal as lists under the two organization checks
(`region_eq_regList`), hence both implementations build the same reduced edge list
(`es2_eq_reduceView`).  The region does not determine the candidate bearers
(`region_not_injective_bearer`); adding a candidate widens regions (`region_addCandidate`, strictly:
`region_addCandidate_strict`).
<!-- END GENERATED: moduledoc Ops.Region -->

<!-- BEGIN GENERATED: moduledoc Ops.Select -->
### Ops.Select — plan selection by both allowances, with failed attempts reported

`Reduce.assessR` builds the question with the plan `choosePlan` selects by representation size
only, and refuses when the frontier bound `Reference.boundPolar` of *that* question exceeds `B₂` — even
when another proved plan on the same view fits both allowances.

Here a *selector* chooses a plan for every link slot's view; `prepareRS sel` is `prepareR` with
that selector (fidelity is proved for every selector: `prepareRS_then_run`).  `assessSelect` tries the
candidate selectors whose certified representation size fits `B₁`, cheapest representation
first, up to a declared number `K` of groundings, and accepts the first whose frontier bound fits
`B₂`.  Every grounded candidate is recorded with its bound (`Attempt`), so failed candidates are
reported and counted (number of groundings), not hidden.

* `assessSelect_sound` — an answer is the request's semantic verdict; the representation and
  the reported counter are within their certified bounds and allowances.
* `assessSelect_exhausted` — a refusal flagged `exhausted` means every candidate selector whose
  certified size fits `B₁` was grounded and its frontier bound exceeds `B₂`.

Scope.  Grounding and ordering (inside `Reference.boundPolar`) have no work model in this path, so no bound
on their work is proved here.  A complete work bound is proved for the direct path
(`Ops.Certified`).
<!-- END GENERATED: moduledoc Ops.Select -->


## 5.4 The combined cone, admission and the public route

<!-- BEGIN GENERATED: moduledoc Combined.Semantics -->
### Combined.Semantics — the combined-distance cone `T` and its operation laws

The module imports the `Reduce` library and changes nothing in it.

The route cone `Reduce.cone` (written `C` below) keeps an edge `u → v` when `u` is within `ℓ-1`
conservative steps of a source **and** `v` is within `ℓ-1` conservative steps of a target, the
two budgets checked separately.  `C` is not idempotent as a representation (the four-vertex chain
of `Combined.Op`, `cone_not_idem_chain4`).  This file defines the stronger filter `T` (`tcone`), which
charges the two budgets jointly:

    keep `u → v`  iff  `dS(u)` and `dT(v)` are finite and  `dS(u) + 1 + dT(v) ≤ ℓ`,

where `dS`/`dT` are shortest conservative (gate-ignoring) distances from a source / to a target.

Proved here, at fixed `n`, `S`, `T`, `ℓ` (no `sorry`, standard axioms only):

* distance semantics: `dFwd_eq_some_iff`, `dFwd_eq_none_iff` (and the backward analogues);
  the reference distance search is capped at `n` by a proved stabilisation lemma `fwd_cap`;
* the safe comparison `a < ℓ && b ≤ (ℓ-1)-a` is equivalent to `a + 1 + b ≤ ℓ` (`okDist_iff`);
* **edge-support characterisation**: `e ∈ tcone es ↔ e ∈ es ∧ Supported es e`, where `Supported`
  means that `e`'s endpoints split a conservative source-to-target walk of `i + 1 + j ≤ ℓ` edges
  (`mem_tcone`; `supported_iff_occurs` shows this is occurrence on a walk of positive length
  `≤ ℓ`, vertices and edges may repeat);
* **witness retention**: every edge of such a witness walk is itself retained (`uwalk_retain`);
* contractive (`tcone_sublist`), monotone under edge-set inclusion (`tcone_mono`), idempotent as a
  list (`tcone_idem`), absorbing `C` on either side as lists (`tcone_cone`, `cone_tcone`),
  contained in every iterate of `C` (`tcone_sublist_iterate`);
* interaction with any **endpoint-preserving per-edge partial map** `d` (deletion/ungating, in
  particular the context settlement `ctxEdges K` of `Reduce`): `tcone (D es) = tcone (D (tcone es))`
  (`tcone_filterMap_absorb`, `tcone_settle_absorb`).

The order on edge lists used for "inclusion" is membership inclusion (`∀ e ∈ X, e ∈ Y`) unless a
`List.Sublist` is stated; list equalities are stated as equalities.  Gates are never inspected by
`T` and are kept unchanged on every retained edge.  Exactness here is **ungated** walk support;
it is not simple-path membership and not joint gated feasibility (see `Combined.Op`).
<!-- END GENERATED: moduledoc Combined.Semantics -->

<!-- BEGIN GENERATED: moduledoc Combined.Op -->
### Combined.Op — `T` against the consuming interfaces, compositions and discriminating cases

* `gwalk_tcone_iff` — `T` preserves **every gated walk of length `≤ ℓ`** between a source and a
  target, in **every** interpretation (no admissibility premise), by the same induction as
  `gwalk_cone_aux` for the route cone `C`, carrying the joint budget instead of splitting it.
* `tconeOp : Ops.EdgeOp` — the operation against the `LinkQ` contract of `Ops.EdgeOp`, with the
  preservation proof supplied (not assumed by the record).
* Composition laws on the `EdgeOp` interface: `C;T = T`, `T;C = T`, `T;T = T`, and
  `T;settle;T = settle;T`; and `settle;T` preserves `LinkQ` in admissible worlds.
* Kernel-checked discriminating cases (`decide`): a four-vertex chain on which `C` is not
  idempotent while `T` removes every edge at once (`cone_not_idem_chain4`, `chain4_tcone`), the
  `C`-stable diamond with a cross edge and the smaller cyclic separator, the `2n-2`/`2n-1`
  back-edge threshold, an irrelevant branch whose distance disappears, `ℓ = 0` / `ℓ = 1` loops,
  empty sources/targets, `n = 0`, unreachable endpoints at a large bound, overlapping endpoints,
  parallel/duplicate edges with invalid endpoints, a `g`/`¬g` route showing that ungated support
  is not joint gated feasibility, and settlement non-commutation.
<!-- END GENERATED: moduledoc Combined.Op -->

<!-- BEGIN GENERATED: moduledoc Combined.Request -->
### Combined.Request — the combined cone against the original link request

The request bridge `Ops.linkSem_iff_route` connects the **original** supplied link meaning
`LinkSem` to a counted route evaluation on the reduced view `Ops.es2` (settlement, then the route
cone `C` between the two candidate regions).  Its proof uses the cone only through
`gwalk_cone_iff`.

Here the same bridge is proved for the view `es2T` (settlement, then the combined cone `T`) and
for **any** gate compilation that agrees with the interpretation on the retained edges
(`linkSem_iff_routeG`).  Because `es2T ⊆ es2` (`es2T_sub_es2`), the compiled gates `cgOf I sh` of
`Ops` satisfy the hypothesis whenever they satisfy the one stated on `es2`
(`linkSem_iff_route_es2T`): the stronger reduction fits the same request bridge with a weaker
gate-agreement obligation, and the two routes agree (`route_iff_routeT`).

Not proved in this module: that `es2T` can replace `es2` inside the certified pipeline of `Ops`
(`Ops.prepC`, `Ops.runC`, the class decision `classB` and the preparation certificate with
`pbCone`); the combined-cone route `runT`, with its own class `ClassT` and its own certificate,
is built in `Combined.Public`.  In particular `ClassOK.fixed` is checked on the **pruned** view
`es2`, so substituting `es2T` also changes which inputs fall in the class
(`classFixed_view_dependence` below makes the effect concrete).
<!-- END GENERATED: moduledoc Combined.Request -->

<!-- BEGIN GENERATED: moduledoc Combined.Question -->
### Combined.Question — `T` under reversal and under changes of the question

* **Directional duality** (`tcone_rev`): reversing every edge and exchanging sources with targets
  commutes with `T`, as lists.  This is a converse at the operation level, not an inverse:
  it relates two questions, it does not recover discarded edges.
* **Reuse after narrowing the question** (`tcone_narrow`): for `S ⊆ S'`, `T ⊆ T'`, `ℓ ≤ ℓ'`,
  `T_{S,T,ℓ} (T_{S',T',ℓ'} E) = T_{S,T,ℓ} E`.  A view computed for a broader bounded-route
  question can be reduced for a narrower one without returning to the source.  In particular
  `T_ℓ ∘ T_ℓ' = T_ℓ' ∘ T_ℓ = T_{min ℓ ℓ'}` (`tcone_bound_comm`).
* **Widening is not reusable** (`widen_not_reusable`): the view for `ℓ = 1` has lost the edges a
  bound-2 question needs; recomputation from the stored source is required.
* **Hidden route length** (`quotient_hidden_length`): merging two genuinely connected hidden
  blobs into one unit-length stand-in invents a bounded route.  This is distinct from
  `Cascade.Abstraction.zoom_spurious_path` (invented passage through a *disconnected*
  interior): here the interior is connected and only its length is lost.  A bounded-route
  summary needs its hidden lengths.
<!-- END GENERATED: moduledoc Combined.Question -->

<!-- BEGIN GENERATED: moduledoc Combined.Reach -->
### Combined.Reach — capped positive-length gated reach

The reach stage `reachWithinC n src dst on es ℓ S` of the `Ops` evaluator marks every blob reachable
from a marked blob by a walk of `1 … ℓ` active edges (`reachWithinC_get`).  Its counted work is
linear in `ℓ`.  Under one fixed activity predicate (one fixed mask) the active-edge relation is an
ordinary finite relation whose targets lie below `n` (`StepRel`), so:

* `posReach_cap` — positive reach within `ℓ` steps equals positive reach within `min ℓ n` steps.
  The proof is the counting argument `stab_generic` applied to the **positive** layers
  `P k = {j | reached by a walk of 1 … k steps}`, whose successor is
  `P (k+1) = step(S) ∪ step(P k)` — not the reflexive closure.  Overlapping sources and targets,
  loops, `ℓ = 0`, `n = 0` and out-of-range endpoints keep the meaning `1 ≤ k ≤ ℓ`.
* `reachWithinC_cap` — the two **bitmaps are equal** (`reachWithinC_size`, `bm_ext`).
* `route_cap`, `routeG_cap` — `Ops.route` and the combined-cone route are unchanged when
  the reach stage runs `min ℓ n` rounds; hence `linkSem_iff_routeG_cap` (original request).
* `reachCapC_work_le`, `reachCapC_work_le_n` — work `≤ n + 3 + min ℓ n · (2n + 4 + |E|(c+3))`,
  with the uniform envelope `n + 3 + n · (…)` that does not mention `ℓ`.

This caps the **existential** positive-route computation.  It is not the support criterion of
`tcone`, whose combined threshold can reach `2n − 1` (`chainBack4_threshold`) and is not capped.
<!-- END GENERATED: moduledoc Combined.Reach -->

<!-- BEGIN GENERATED: moduledoc Combined.Provenance -->
### Combined.Provenance — which retained views survive a change of evidence

Two retained objects must be distinguished:

* the **raw structural view** `T(E)` — original edges, original gates;
* a **context-specialised view** `T(settle K E)` — edges deleted or ungated by the settlement
  premises `K`.

Proved here:

* `raw_view_any_context` — from the raw view, **any** context `K'` gives the same result as
  recomputing from the source: `T(settle K' (T E)) = T(settle K' E)`.
* `specialised_view_refine` — a **sufficient incremental condition** for the specialised view:
  if `K'` refines `K` (every literal value `K` settles, `K'` settles the same way), then
  `T(settle K' (T(settle K E))) = T(settle K' E)`.  Evidence strengthening is safe
  (`refines_strengthen`).
* `revision_deletes_needed_edge` — **revision** (`g` false → `g` true) is not: the view specialised to
  `g` false is empty, recomputation from the source under `g` true keeps two edges, and *no*
  per-edge map of the specialised view can recover them.
* `retraction_needs_erased_gate` — **retraction** (`g` true → no premise) is not safe either, even though no
  edge is deleted: in the world `W0`, where `g` fails, the view specialised to `g` true (its gate
  erased) has a bounded route and the source has none.
* `refines_fail_*` — both failing changes violate the refinement premise (it is not vacuous).

Provenance contract that suffices: keep the base edge list with original gates (or the raw
`T(E)`), the question `(n, S, T, ℓ)` and the settlement premises `K` used.  Reuse a specialised
view only under refinement; otherwise recompute from the stored base.
<!-- END GENERATED: moduledoc Combined.Provenance -->

<!-- BEGIN GENERATED: moduledoc Combined.Summary -->
### Combined.Summary — a weighted port summary of a known finite ungated interior

**Supported question class.** Ungated bounded **positive-length** route questions
`∃ k, 1 ≤ k ≤ ℓ ∧ walk of k edges from s to t` between **visible** blobs `s`, `t`, on a known
finite edge list over blobs `< n` with a known hidden set `hid`.  Gates are ignored (every edge
active): the summary is for an ungated interior, or for a question where all interior gates are
`always`.  Separately feasible gated segments need not share a world
(`gated_support_not_feasible`); no gated extension is claimed.

**Constructor.** `summary n es hid ℓ` lists weighted connections `(p, q, w)` between visible
blobs, `w` the least length (`1 ≤ w ≤ ℓ`) of a walk from `p` to `q` whose **intermediate** blobs
are all hidden.  A direct visible edge is the case `w = 1`.  A cycle through the interior back to a
port `p` gives `(p, p, w ≥ 1)`; there is no zero diagonal.

**Contract** (`summary_exact`): for visible `s`, `t`,
`(∃ k, 1 ≤ k ≤ ℓ, walk s → t of k edges) ↔ (∃ w, 1 ≤ w ≤ ℓ, weighted summary walk s → t of total w)`.
Projection (→) cuts a walk at its visible blobs; lifting (←) replaces each summary connection by
a witness walk of exactly its weight.  Summary connections are **not** edges of the original
list: a weighted connection is a summarised route, not contact or adjacency
(`summary_not_adjacency`).

Built with `N = ℓ` rounds per pair, so exactness needs no cap lemma; capping at `min ℓ n` (as for
reach) is plausible and not proved here.  Construction work is not formally counted.
<!-- END GENERATED: moduledoc Combined.Summary -->

<!-- BEGIN GENERATED: moduledoc Combined.Admission -->
### Combined.Admission — original-supply admission before pruning

The preparation route `Prep.prepare` checks a link supply with `Prep.Supply.problems` on the
**original** supplied edges: organization edges, descent admission, gate-description scope and
vacuity.  The direct route's class check (`ClassOK.fixed`, `fixOK`) instead inspects gate
descriptions only on the **retained** view (`classFixed_view_dependence`).

Here, at the scope of one link supply and the route stage:

* `supplyProblemsC` — a counted computation of `Supply.problems` for a link supply, proved
  **equal** to it (`supplyProblemsC_val`), with work exactly
  `|E|·(|H.edge| + 7) + Σ gate sizes + 2|E| + 4` (`supplyProblemsC_work`).  The per-edge
  charge (organization-edge scan, descent test, gate traversal) is a declared annotation, like the
  primitive charges of `Ops`.
* `gateDesc_problem` — an undeclared description on **any** supplied edge is reported, whatever
  any view retains (for the cross edge of `diamond99`: `desc99_reported`).
* `admittedRoute` — check the original supply first; only an admitted supply reaches the route
  stage on the combined-cone view with capped reach.  `admittedRoute_answered_admitted` (answered
  ⇒ admitted) and `admittedRoute_correct` (admitted ⇒ the answer is the original `LinkSem`, under
  the bridge's premises).
* `empty_view_no_route` — an admitted supply whose combined-cone view is **empty** has no route
  in any admissible world (under the rank premises): a semantic "no", not `vacuousLink`, which is
  decided on the original admitted edges.  Non-denotation, inapplicability and the global
  `noAdmissible` guard are decided above this stage (`Ops.runC`) and are unaffected by it.

This module treats one link supply at the route stage.  Organization-level admission (`checkWF`,
the rank certificate) and request-level outcome precedence are treated in `Combined.Public`
(`wfC_val`, `admT`, `runT`).
<!-- END GENERATED: moduledoc Combined.Admission -->

<!-- BEGIN GENERATED: moduledoc Combined.Fitting -->
### Combined.Fitting — present state does not determine future answers

A world `Cascade.World` records present referents, existence and attribute values; gates read
present attribute values (`Gate.Holds`).  A **future** question needs supplied transition
semantics.  `future_needs_transitions`: two transition maps applied to the **same** present
world `W` give different answers to the same future question, and the gate `gOn` holds after one
transition and fails after the other; a present-state question is a function of `W` alone and
cannot tell the two apart.  So the present-condition fit does not extend to future behaviour
without an explicit transition/horizon contract.  The transition type here is a placeholder for
that contract, not a proposal for it.
<!-- END GENERATED: moduledoc Combined.Fitting -->

<!-- BEGIN GENERATED: moduledoc Combined.Counted -->
### Combined.Counted — a counted construction of `T`, proved equal to the semantic filter

The construction is a **distance-round** construction over full edge scans (not a queue BFS with
constructed adjacency):

* a layer bitmap `A` advances by the counted `stepC` and `bOrC` of `Ops.Bitmap`;
* a distance array `D : Array (Option Nat)` records, for each blob, the first round at which it
  entered the layer (`none` = not reached), exactly mirroring `firstIdx`;
* the number of rounds is `R = min (ℓ - 1) n`: distances above `ℓ - 1` can never pass the test,
  and by the proved cap (`fwd_cap`, `back_cap`) no further blob is reached after `n` rounds;
* the final edge filter applies the safe comparison `okDist` (`a < ℓ && b ≤ (ℓ-1)-a`).

Results:

* `tconeC_eq` / `tconeLC_eq` — the counted output **equals** `tcone` as a list (proved directly
  against `tcone`; `Ops.coneBMC_eq`, which proves equality with `C`, is not used);
* `tconeC_work_le` — counted work `≤ 2·(n + 2 + R·(3n + 4|E| + 5)) + 7|E| + 2`, with
  `R = min (ℓ-1) n`; `tconeLC_work_le` adds the two seed bitmaps (`|S|`, `|T|`);
* `tconeC_work_le_n` — the same bound with `R ≤ n`: **independent of `ℓ`**;
* `distC_range` — every stored distance is `≤ R ≤ n`.  The combined length `a + 1 + b` (which
  can be `2n-1`) is never formed; the only arithmetic on `ℓ` is `ℓ - 1` and the guarded
  `(ℓ - 1) - a`.

The work model here is the declared one of `Ops.Costed`: the per-cell charge of `updDC` (`n + 1`)
and the per-edge charge of the final test (`6`) are annotations of the same kind as the `bOrC`
and `coneBMC` charges of `Ops`, stated here and checked by inspection.  Under the explicit
primitive model P of `Combined.CostP` these annotations are **not** upper bounds; the same
computation written in model P is `Combined.CostP.tconeP`, which returns the same list
(`tconeP_val`) and has a derived count (`tconeP_work_le`).
<!-- END GENERATED: moduledoc Combined.Counted -->

<!-- BEGIN GENERATED: moduledoc Combined.CostP -->
### Combined.CostP — an explicit primitive-operation model with derived counts

The counted path of `Ops` writes many charges as annotations `⟨value, charge⟩`, which are
checked by inspection, not derived: nothing forces an annotation to cover the loop it annotates.
This file supplies a finite, explicit list of primitive
operations, and counted combinators that charge **one tick per primitive at the place in the code
where the primitive happens**.  A computation written only with these combinators has a *derived*
count: its `work` is the number of model-P primitives performed along the executed path, not an
annotation of it.  Its `val` is computed by the same code (the combinators compute value and count
together).

#### Model P (declared; each item costs one step)

* **P1 list step** — visiting one cell of a list in a traversal, or reaching its end
  (`allP`, `Ops.Costed.anyC`, `Ops.Costed.foldlC`, `foldrP`, `Ops.Costed.filterC`,
  `Combined.Public.getP`);
* **P2 loop step** — one iteration of a counted index loop over `0 … N-1`, or its exit
  (`natAllP`, `Ops.Costed.anyNatC`, `Ops.Costed.iterC`);
* **traversal control**: a P1 or P2 step includes the control of the traversal or loop that
  takes it — the end test, and a count-down or count-up index used only to stop or to select a
  cell (the counter of `natAllP`, the index of `getP`, the fuel of `distLoopP`).  Arithmetic
  whose **result is used as data** is P5 and charged where it happens (the distance value `r + 1`
  of `distLoopP`, the quantifier depth `dep + 1` of `fmlOKP`);
* **P3 array read** — `a[i]?.getD d` (`rdP`);
* **P4 array write** — `setIfInBounds` (`wrP`);
* **P5 word operation** — one comparison (`==`, `<`, `≤`), one `+`, `-`, `min`, `max`, or one
  Boolean connective (`&&`, `||`, `!`), together with branching on its result (`opP`);
  dispatching on the constructor of an `Option` is one P5 operation;
* **P6 allocation** — creating an array of `k` cells costs `k + 1` (`allocP`, `ofFnP`); the
  primitives performed by each cell's initialiser are charged **separately** (P1–P5).

Not modelled: the Lean runtime (allocation, reference counting, sharing, garbage collection),
word size (a separate word-range assumption applies: size parameters fit in a word, see
`Combined.Public.gsatInter_le`), and **input reading** (I1): the input organization's closures
are read once per entry into tables (`Ops.tabC`, and `Combined.Public.compTabC` for component
labels); those two charges are annotations of input reading, not of computation, and are stated
as such where they are used.

#### Contents

* the kit (`rdP`, `wrP`, `opP`, `allocP`, `ofFnP`, `allP`, `foldrP`, `natAllP`) with value and
  work lemmas;
* `tconeP` — the combined cone (`Combined.tconeC`) written in the kit: `tconeP_val` proves it
  returns **the same list** as `tconeC` (hence `tcone`, by `tconeC_eq`), and `tconeP_work_le`
  bounds its derived count.  Under model P the declared charges of `tconeC` are too low: `n + 1`
  for the bitmap union `bOrC` (`4n + 1` model-P primitives, `bOrP_work`), `n + 1` for
  `initDC` / `updDC` (`3n + 1` / at most `5n + 1`), and `6` for the per-edge distance test (up to
  `9`: two reads and the safe test `okDistP`, at most 7), so the bound
  `2·(n + 2 + R·(3n + 4|E| + 5)) + 7|E| + 2` of `tconeC_work_le` is **not** an upper bound of
  its own loop under model P; the derived bound is `2·(3n + 2 + R·(10n + 4|E| + 6)) + 10|E| + 3`.
* `updDP` charges the `Option` dispatch on both branches (one-cell instance:
  `updDP_work_one_cell`, count 6), and each distance round charges its increment `r + 1`, which
  is distance data; the per-round constant is `10n + 4|E| + 6`, used in
  `Combined.Public.pbTcone` / `pbTconeE`.
* The per-edge safe test `okDistP` inspects **two** `Option` arguments and charges one dispatch
  for each (`okDistP_work_none` / `_some_none` / `_some_some`: 1 / 2 / 7); the per-edge filter
  constant is `10|E|`, used in `tconeP_work_le`, `tconeP_work_le_n` and
  `Combined.Public.pbTcone` / `pbTconeE`.  On the one-vertex cone with a single self-edge the
  count is 23 and the derived envelope is tight (`tconeP_selfEdge`, `tconeP_selfEdge_envelope`).

The model-P guarantee covers organization and formula admission and the cone; the other stages
carry assigned-cost annotations (`Combined.CostAudit`).
<!-- END GENERATED: moduledoc Combined.CostP -->

<!-- BEGIN GENERATED: moduledoc Combined.Public -->
### Combined.Public — the combined-cone direct route on the public path

This file builds `runT`, a direct-route procedure alongside `Ops.prepC` / `Ops.runC`, and proves
its contracts.  Section map:

1. **The T-view kit** — the reduced view `es2T = T(settle(admitted edges))`, its *explicit*
   variable set `UT` (the unsettled bearer-level variables of the gates `T` retains; a smaller
   edge view may shrink it, and the mask space is `2 ^ |UT|`), the view-relative class
   `ClassT`, and the exact answer field of the original request (`possible_iffT`,
   `evalPossT_correct`).  Reach is the **capped** reach `routeGCap` (`min ℓ n` rounds).
2. §§2–18: the clamped route bound, the counted preparation `prepT`, organization and
   request-level admission, the guarded certificate arithmetic, `runT` and its theorems;
   §19 clamp invariance at `runT` level (`runTFrom_clamp`, `runT_clamp`); §20 the public
   resource contract (`publicT`, allowance-bounded, and the separate general route `generalT`).

Representation equality, semantic equivalence and resource statements are kept separate.

**Cost meaning.**  Organization and formula admission (`wfC`) and the combined cone (`tconeP`)
are written in the explicit primitive model P of `Combined.CostP`: their counts are derived, not
annotated, except the input-reading charges of `Ops.tabC` and `compTabC`.  The remaining charges
of the path, those of the `Ops` stages, are annotations, listed in `Combined.CostAudit`; the
whole-run inequality of `runT_answered` is a model-P statement only for the derived stages.
<!-- END GENERATED: moduledoc Combined.Public -->

<!-- BEGIN GENERATED: moduledoc Combined.PublicClass -->
# Combined.PublicClass — the view-relative class contains the direct class

`Combined.Public.ClassT` is the class of requests the combined-cone public route answers; it is
`Ops.ClassOK` with the `fixed` and `iso` conditions required only for the gates the combined cone
`T` retains.  The inclusion `ClassOK ⇒ ClassT` follows from `es2T ⊆ es2` (`es2T_sub_es2`); it is
proved here (`classT_of_classOK`), so the comparison of the two routes' classes is a theorem.

Only the inclusion is proved.  Its strictness for some inputs (a declared but unfixed gate
description on an edge that `T` prunes; compare `Combined.classFixed_view_dependence`) is not
stated as a theorem in this module.
<!-- END GENERATED: moduledoc Combined.PublicClass -->

<!-- BEGIN GENERATED: moduledoc Combined.CostAudit -->
### Combined.CostAudit — a derived bound for the admission check, and the charges of the direct path

#### 1. Atomic disjointness in model P

`atomSortC_disjointMemberOrg_bound` (kernel-checked): the table-based check `atomSortC` of
`Combined.OrgCheck` (the member pairs sorted by bearer), on 20 atomic blobs with pairwise disjoint
member lists of length 3 (`disjointMemberOrg`), computes the atomic-disjointness conjunct `atomB`
of `Org.wellFormed` and stays within its derived bound; `atomSortC_work_le` holds for every
table.

#### 2. Which charges of the direct path's whole-run bound are derived

`runT_answered` bounds the counted work of the whole run by the certificate `C ≤ B`.  That
statement is a theorem about the counter; what the counter *means* depends on each stage's charge.
Charges by stage (model P = `Combined.CostP`):

| stage | charge | standing in model P |
|---|---|---|
| `orderedC`, `heightsUntilC`, `passC`, `descLevelsC`, `unpartedC`, `disjOwnC`, `atomSortC` (organization admission, `Combined.OrgCheck`) | derived | model P (`*_work_le`; combined in `wfC_work_le_height`) |
| `fmlOKP`, `lawsP`, report / candidate checks (formula admission) | derived | model P |
| `compTabC` (component labels), `Ops.tabC` (sub/atomic/μ tables) | input reading | annotation (I1), stated |
| `tconeP` (combined cone in `prepT`) | derived | model P (`tconeP_work_le`; each `Option` dispatch of the per-edge test `okDistP` is charged, `okDistP_work_some_some`; tight on the one-vertex cone, `tconeP_selfEdge`) |
| `gsat` (guarded certificate evaluation) | `4 · nodes` | proved against its own recursion (`gsat_work`) with unit node cost; not re-expressed in model P |
| `shapeT` / `findIdxC`, `paramsT` (+ top-up), `admPC` | annotations | not derived in model P (top-ups for uncharged traversals, by inspection) |
| `supplyProblemsC` (+ `supplyTopUp`), need-list append | annotations | not derived in model P |
| `prepT` stages other than the cone: `rankC`, `rankOKC`, `litConjC`, `knownC`, `edgesOfC`, `ctxEdgesC`, `cbT` reads, `regEntryC` (`regC`, `closureC`, `seedsC`, `bOfC`), `unionC`, and the inline charges `fx`, `gd`, `ld`, `sl`, `slok`, `fbs`, `iso`, `ax`, `ay`, `fe`, `vs`, `U`, `oc`, `cm`, `ch`, `compileC`, `unateC`, `cgOcc` | annotations | **not derived in model P** |
| `traceC`, `selectT` (masks), `solveC` (`routeC`, `reachWithinC`, `bMeetC`, `cgEvalC`, `presupC`) | annotations | **not derived in model P** |

One annotation of the non-derived part is known not to be a model-P upper bound: `Ops.bOrC`
charges `n + 1` for an `n`-cell union that performs `4n + 1` model-P primitives
(`Combined.CostP.bOrP_work`); it is used inside `Ops.closureC` / `Ops.reachWithinC` (regions,
routes, solving).  Those charges are therefore not upper bounds under model P either (at most a
factor 4 on the union term); the whole-run bound of `runT_answered` is a model-P theorem **only
for the stages marked derived**.
<!-- END GENERATED: moduledoc Combined.CostAudit -->


## 5.5 Reductions and their counterparts

**How an operation entry reads.**  *Carrier* — the types the operation acts on.  *Relationship* — what it
does, stated against its counterpart (inverse, converse, dual, adjoint) when there is one.  *Standing* —
*proved* (a kernel-checked theorem); *refuted* (a countermodel shows the statement fails); *conditional*
(proved under the stated premises, refuted without them); *not provided* (the counterpart would be
meaningful but no operation is defined); *by inspection of the definition*.  *Premises* — what the proof
needs and whether a procedure checks it.  *Preserved / Lost* — what can and cannot be recovered.
*Consequence* — what a user of the operation must do because of the above.  *Lean* — the declarations;
*(countermodel)* marks a refutation.

### settle K / restore after revision or retraction

* **Carrier:** ctxEdges : List Lit → List GEdge → List GEdge
* **Relationship:** Raw T(E) can be re-specialized for any K (raw_view_any_context); a specialized view is reusable under refinement (sufficient); revision and retraction need the base (a revision can delete a needed edge and a retraction can need an erased gate; both have concrete countermodels).
* **Standing:** conditional
* **Premises:** keep base edges with original gates, question, K
* **Lost:** deleted edges; erased gates
* **Consequence:** Provenance contract: keep base + question + K.
* **Lean:** `Combined.raw_view_any_context`, `Combined.specialised_view_refine`, `Combined.revision_deletes_needed_edge` (countermodel), `Combined.retraction_needs_erased_gate` (countermodel)

### T ∘ D / D ∘ T

* **Carrier:** List GEdge → List GEdge
* **Relationship:** T(D(T E)) = T(D E) (absorption) for every endpoint-preserving per-edge partial map D; T and D do not commute; T is idempotent and absorbs C on both sides.
* **Standing:** proved
* **Consequence:** Settle first for the smaller view; T is an interior operator on edge sets.
* **Lean:** `Combined.tcone_settle_absorb`, `Combined.tcone_idem`, `Combined.tcone_cone`, `Combined.cone_tcone`, `Combined.settle_noncommute` (countermodel), `Combined.cone_not_idem_chain4` (countermodel)

### reachCapC / reachWithinC

* **Carrier:** … → Costed BM
* **Relationship:** Same bitmap, different cost.
* **Standing:** proved
* **Premises:** targets < n
* **Lean:** `Combined.reachWithinC_cap`

### simpR / the original request

* **Carrier:** RFml → RFml
* **Relationship:** Meaning preserved under every slot interpretation; not injective (folding merges requests), so restoration needs the original request.
* **Standing:** no inverse — by inspection of the definition (folding merges requests); not stated as a theorem
* **Preserved:** meaning
* **Lost:** syntax, slots made unnecessary
* **Consequence:** Keep the original request with the folded one.
* **Lean:** `Reduce.rsem_simpR` (`simpR` folds both `tt ∨ p` and `tt` to `tt`, by inspection of the definition)


## 5.6 Preparation, admission, computability, cost and refusal

### gEval3_sound / its logical converse

* **Carrier:** gEval3 : List Lit → Gate → Option Bool
* **Relationship:** Sound: gEval3 K g = some b ⇒ (g holds ↔ b) under K. Converse fails twice: (i) g ∨ ¬g holds in every world, gEval3 [] = none; (ii) consistent K = {d0 refers via attr 1; if d0 refers then attr 0 ≠ false} entails attr 0 0 true, gEval3 K = none.
* **Standing:** refuted (completeness); weaker counterpart: exact for the literal-matching criterion by definition; a semantically complete settlement is unresolved (general gate validity is propositional validity, so a complete polynomial checker is not expected — argument not formalized)
* **Consequence:** "Not settled" never means "semantically open": the edge stays gated, becomes a compiled variable, may force the valuation plan or, if its description is not fixed, an outOfClass refusal (Ops.ClassOK.fixed) — refusals, not wrong answers.
* **Lean:** `Reduce.gEval3_sound`, `Reduce.Settlement.tautG_holds`, `Reduce.Settlement.kCouple_entails`, `Reduce.Settlement.kCouple_consistent`, `Reduce.Settlement.gEval3_taut_unsettled` (countermodel), `Reduce.Settlement.ctxEdges_keeps_taut` (countermodel), `Reduce.Settlement.gEval3_coupled_unsettled` (countermodel)

### unateC_sound / converse

* **Carrier:** unateC : List (Nat × Bool) → Costed Bool
* **Relationship:** unate ⇒ extremes plan exact (unateC_sound, cg_mono); converse fails: the compiled tautology (var0 ∨ ¬var0) is rejected though constant. Exact counterpart in the interval setting: Cascade.Family.twoSearch_exact_iff (two-search exact for every monotone question iff the family contains its bottom and top).
* **Standing:** refuted (completeness of the syntactic check); proved
* **Consequence:** Plan selection may pay 2^g where two masks would do; cost, not correctness.
* **Lean:** `Ops.unateC_sound`, `Ops.cg_mono`, `Reduce.Settlement.unate_rejects_constant` (countermodel), `Cascade.Family.twoSearch_exact_iff`

### Refines K K' ⇒ specialized view reusable / converse

* **Carrier:** Refines : List Lit → List Lit → Prop
* **Relationship:** Refinement is sufficient (specialised_view_refine); not necessary: kTrue does not refine kFalse, yet on a chain whose gates do not mention the revised literal the old specialized view is reusable.
* **Standing:** refuted (necessity)
* **Consequence:** A policy "reuse only under refinement" is safe but can recompute unnecessarily; a sharper (gate-relevant) condition is a cost improvement, not a correctness repair.
* **Lean:** `Combined.specialised_view_refine`, `Reduce.Settlement.refine_not_necessary` (countermodel)

### supplyProblemsC / Supply.problems; rejection / semantic failure

* **Carrier:** supplyProblemsC : … → Costed (List PNeed)
* **Relationship:** The counted checker equals the uncounted definition (complete relative to that definition). Rejection is a policy, not semantic failure: vacuousLink rejects a determinate (empty) relation (not_linkSem_vacuous); edgeNotInOrg rejects a meaningful transposed supply; fixedness is view-relative (classFixed_view_dependence).
* **Standing:** proved (equality); by inspection of the definition, not a theorem (rejections are policy)
* **Consequence:** Admission outcomes must be reported as defective supply / malformed input / unsupported class, never as "no".
* **Lean:** `Combined.supplyProblemsC_val`, `Prep.not_linkSem_vacuous`, `Combined.classFixed_view_dependence` (countermodel), `Cascade.Reversal.transpose_refused` (countermodel)


## 5.7 Compositions on the request and public routes

### Settle / cone order

* **Stages:** Reduce.ctxEdges → Combined.tcone → Combined.settleThenTcone
* **Preconditions:** settlement is an endpoint-preserving per-edge partial map — structural (definition); K' refines K for reuse — checked by the reuse policy (sufficient condition)
* **Fixed:** Question (S, T, ℓ); context K (an intentional specialization).
* **Preserved:** Route answer in every admissible world. T(D(T E)) = T(D E); T is idempotent and absorbs C. T and D do not commute as representations.
* **Reuse:** The raw view serves any context; a specialized view is reusable under refinement (sufficient, not necessary).
* **Invalidated by:** revision or retraction of K; widening the bound; candidate addition (regions widen)
* **Cost:** Counted `tconeC` with an ℓ-free envelope; counted settlement. Component counters only.
* **Lean:** `Combined.tcone_settle_absorb`, `Combined.tcone_idem`, `Combined.tcone_cone`, `Combined.settle_noncommute` (countermodel), `Combined.raw_view_any_context`, `Combined.specialised_view_refine`, `Combined.revision_deletes_needed_edge` (countermodel), `Combined.retraction_needs_erased_gate` (countermodel), `Reduce.Settlement.refine_not_necessary` (countermodel), `Combined.widen_not_reusable` (countermodel), `Combined.tcone_narrow`

### Settled T-view → capped reach → original LinkSem

* **Stages:** Combined.tcone → Combined.reachCapC → Combined.linkSem_iff_routeG_cap
* **Preconditions:** fixed activity mask; targets < n — structural (StepRel)
* **Fixed:** Original request; admissible world.
* **Preserved:** bitmap equality (capped = uncapped); route answer and the original LinkSem
* **Reuse:** bitmap reusable while mask, edges and seeds are fixed
* **Invalidated by:** mask, edge list or seeds change
* **Cost:** Component counters `tconeC_work_le_n`, `reachCapC_work_le_n`; not a whole-path bound.
* **Lean:** `Combined.reachWithinC_cap`, `Combined.route_cap`, `Combined.linkSem_iff_routeG_cap`, `Combined.tconeC_work_le_n`, `Combined.reachCapC_work_le_n`

### Supply-catalogue change → prepare

* **Stages:** Prep.Catalogue.introduce → Prep.Catalogue.withdraw → Prep.Catalogue.replace → Prep.Catalogue.restore → Prep.prepare
* **Preconditions:** restoration: the displaced entry is recorded — caller keeps the change record
* **Fixed:** Input and request; the catalogue changes.
* **Preserved:** prepared result for every request not using the changed name; exact restoration from the record
* **Reuse:** requests prepared by an n-free sub-catalogue survive withdrawal
* **Invalidated by:** withdrawing or replacing a name the request uses; re-introducing a supplied name is a no-op
* **Cost:** not counted
* **Lean:** `Prep.Catalogue.prepare_congr_lookup`, `Prep.Catalogue.prepare_survives_withdraw`, `Prep.Catalogue.prepare_restore_replace`, `Prep.Catalogue.withdraw_introduce_fresh`, `Prep.Catalogue.introduce_supplied_noop`, `Prep.Catalogue.replace_forgets` (countermodel)

### Public route: admission → clamp → preflight → T-view preparation → class → plan certificates → solve (`runT`, `publicT`)

* **Stages:** Combined.Public.shapeT → Combined.Public.paramsT → Combined.Public.admT → Combined.Public.runCore → Combined.Public.prepT → Combined.Public.selectT → Combined.Public.runT → Combined.Public.publicT
* **Preconditions:** organization well-formed — checked by wfC (= checkWF); supply admitted, arguments in scope — checked by admT (identical need list to prepare); allowance covers the preflight certificate — checked (gsat preTE), resourceRefused "preflight" otherwise (classDecided = false); class on the T-view — checked by classB on es2T; a refusal is outsideDirect naming the separate generalT — publicT never falls back; allowance covers the plan certificate — checked (gAdd pre cert ≤ B), resourceRefused "solve" otherwise (classDecided = true)
* **Fixed:** The original request and input. The representation changes (T-view; bound clamped to ℓc); the question does not.
* **Preserved:** verdict: the original request's semantic answer for every completion (`runT_answered`, `publicT_sound`); blocked/malformed parity with `prepare` (`runT_blocked_iff`, `runT_malformed`); representation: counted view = es2T (`rdT_es2`); resource equality under the clamp (`runCore_clamp`)
* **Reuse:** None cached across requests. The clamp makes every ℓ ≥ 2n+1 the same run.
* **Invalidated by:** any change to catalogue, input, request or allowance
* **Cost:** Answered runs: whole counted work ≤ C ≤ B. Every run ≤ max B (prefE + 3953). The certificate envelope is ℓ-free, but still exponential in E·GM through the valuation plan. The catalogue tail is never scanned. Relative to the cost annotations of the counted primitives; the general-core branch is uncounted.
* **Lean:** `Combined.Public.runT_answered`, `Combined.Public.runT_work_le`, `Combined.Public.runT_cert_env`, `Combined.Public.runT_blocked_iff`, `Combined.Public.runT_malformed`, `Combined.Public.rdT_es2`, `Combined.Public.runCore_clamp`, `Combined.Public.runT_tail`, `Combined.Public.runT_tail_gen`, `Combined.Public.publicT_sound`


## 5.8 Exposition: from questions to admitted, counted answers

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### Preparing a request with supplied link meanings

#### Requests and slot interpretations

A request `Prep.Request` is a polar question whose formulas (`Prep.RFml`) may contain **open relation slots** `slot name args`, with no meaning attached. Its meaning is a function of a *slot interpretation* ι : `Prep.SlotInterp`, assigning each slot name a property of an input, an interpretation and argument referents. The per-interpretation answer `Prep.rAnswerOf` and the source-level verdict `Prep.rSemanticAnswer` — the verdict of the request itself, before
preparation — are defined from admissibility and ι only; there is no default for an unsupplied slot. If a compile function is exact on every slot of a request, the elaborated formula means what the request means (`Prep.elabR_correct`).

**Missing meaning is not an uncertain value.** On one fixed input, the request "slot 0 holds of description 0" is determined *yes* when every slot means *true* and determined *no* when every slot means *false* (`Prep.Examples.missing_meaning_not_a_value`); consequently any procedure that sees only the input and the request is wrong under one of the two (`Prep.Examples.no_supply_free_procedure`). An unsupplied meaning can be reported neither as `underdetermined` (meaning supplied, admissible interpretations disagree) nor as *no*.

#### Supplied link meanings

A supply `Prep.Supply` is data: a bearer table, or a link given by gated edges (blob edges of the input's organization, each with a `Prep.Gate`, a condition on attributes of declared descriptions read within one interpretation), a step bound ℓ, and a descent rule `Prep.Descent`, `atomic` or `all`. It contains no formula and no proof.

**Definition.** `Prep.LinkSem` relates descriptions *x*, *y* in *W* when *x* refers to a bearer *b* and *y* to *c*, *b* is a Harel σ*-constituent of a blob *a* and *c* of a blob *z*, both allowed by the descent rule, and a walk `Prep.GWalk` of **at least one** and at most ℓ admitted edges, all gates holding in *W*, joins *a* to *z*. Under `atomic` every edge of the walk joins atomic blobs (`Prep.mem_edgesOf`).

A bound of 0, or a descent rule admitting no edge, gives the empty relation (`Prep.not_linkSem_vacuous`). Descent happens **at the two endpoints only**, so under `all` and ℓ ≥ 2 the relation is in general not the composition of its one-step relation. The atomic reading implies the all-constituents reading, not conversely (`Prep.Descent.linkSem_atomic_all`, `Prep.Descent.descent_converse_fails`).

**Compilation is exact.** Preparation constructs the formula itself: a bounded unrolling `Prep.gReach1` for gated edges, or a backward frontier `Prep.back1` when all admitted edges are ungated. It holds exactly when `Prep.LinkSem` does (`Prep.linkFml_correct`), and every supply's compiled formula means exactly its declarative meaning, with no hypothesis on supply, organization or arity (`Prep.Supply.compile_correct`). For ungated links the formula has size at most 4·*n*² + 1 for *n* blobs, independently of ℓ (`Prep.linkFml_size_static`); the unrolled formula grows exponentially in ℓ at out-degree two or more, and no polynomial bound is claimed for it.

#### Preparation and its fidelity

A catalogue `Prep.Catalogue` maps names to supplies; ι *extends* it at *I* (`Prep.ExtendsAt`) when each supplied name means, on *I*, its supply's meaning, and every catalogue has an extension (`Prep.exists_extends`). `Prep.prepare` calls no evaluator. It returns `ready q`, a core question, or `blocked` with a nonempty list of `Prep.PNeed`: malformed input, a missing meaning, an arity mismatch, an edge the organization lacks, a gate naming an undeclared description, an edge the descent rule rejects, a vacuous link, or a scope need of the constructed question.

**Propositions.** `ready q` holds iff the input validates, no need remains, *q* is the constructed question and it passes the evaluator's scope check (`Prep.prepare_ready_iff`); there is no third, silently answered outcome (`Prep.prepare_blocked_or_ready`). **Fidelity:** if `ready q`, then for every ι extending the catalogue, *q* answers in every interpretation as the request does (`Prep.prepare_fidelity_answer`). **Composition:** `Cascade.Reference.run` on *q* then returns the request's source-level verdict (`Prep.prepare_then_run`), and with a budget that verdict or `exhausted` (`Prep.prepare_then_run_budget`). A missing meaning is reported as such (`Prep.prepare_missing_meaning`; on the example above, `Prep.Examples.prepare_rOpen_missing_meaning`). A catalogue that keeps every supply prepares the request to the same question (`Prep.prepare_mono`), and catalogues with the same meanings on *I* give the same semantic answer (`Prep.prepare_alt_supplies`).

**Validity of a request's own vocabulary.** A request is *valid* on an input (`Prep.requestValid`) when the input is well formed, its slot arguments are in scope, and its *skeleton* — the request with every slot replaced by `tt` (`Prep.Request.skeleton`) — passes the evaluator's scope check; validity consults no catalogue. The scope check of an elaborated formula is exactly the check of its skeleton together with the checks of the compiled slot formulas at the binder depths where the slots occur (`Prep.fmlOK_elabR`, with `Prep.RFml.slotsAt`). A request that preparation makes ready is valid (`Prep.prepare_ready_valid`), so refusing invalid requests refuses none that has a prepared meaning (`Prep.prepare_blocked_of_invalid`). On a valid request every reason preparation blocks concerns the supplied meanings: each need listed concerns a slot's supply (`Prep.PNeed.concernsSupply`), or a supplied slot compiles to a formula out of scope where the slot occurs (`Prep.prepare_blocked_supply`). The request setting of `Cascade.ask` validates first (`Cascade.Answer.validateRequest`, equal to validity by `Cascade.Answer.validateRequest_eq_none_iff`), so a blocked preparation it reports afterwards is a missing or defective meaning and nothing else.

#### Joint patterns, and operations on a preparation

For alternatives φ₁ … φₖ, a Boolean vector is *realized* (`Prep.Realized`) when some admissible interpretation makes φᵢ true exactly where the vector says so. `Prep.jointFamily` tests each pattern with one polar run, exactly 2ᵏ runs (`Prep.length_jointFamily`), and each run's *yes*-bit is realization (`Prep.jointFamily_correct`); for prepared requests the same holds in terms of the requests under every extending ι (`Prep.jointPrepared_correct`), and if any alternative is blocked the result is its need list.

On a preparation state (`Prep.State`), supplying a meaning and rescoping never touch the input (`Prep.run_meaning_scope_input`), and rescoping yields a different question (`Prep.rescope_answer`); accepting evidence only shrinks the family (`Prep.family_narrow`); adding a candidate or retracting a source only grows it (`Prep.family_widen`); mixed traces have no monotone relation in general. A change of situation is not an operation: there is no transition structure, and two transition maps applied to one present interpretation can answer one future question differently (`Combined.future_needs_transitions`).

### Reducing the representation without changing the answer

#### Settlement, the route cone and the reduced view

`Reduce.known` reads attribute literals from top-level conjuncts of constraints and from reports under their policies; each holds in every admissible interpretation (`Reduce.known_sound`), and Kleene evaluation of gates against them is sound (`Reduce.gEval3_sound`). `Reduce.ctxEdges` deletes edges settled false, ungates edges settled true and keeps every other gate symbolic, preserving gated walks wherever the literals hold (`Reduce.gwalk_ctx_iff`). Settlement is **not complete**: a tautological gate and an atom entailed by two coupled literals stay unsettled (`Reduce.Settlement.gEval3_taut_unsettled`, `Reduce.Settlement.gEval3_coupled_unsettled`). "Unsettled" means "not settled by this procedure".

The route cone C (`Reduce.cone`) keeps an edge whose source is within ℓ − 1 gate-ignoring steps of a source blob and whose target is within ℓ − 1 steps of a target blob; every gated walk of length at most ℓ between them uses only cone edges, in every interpretation (`Reduce.gwalk_cone_iff`). `Reduce.reduceView` composes the descent filter, settlement, candidate regions (`Reduce.region`) and the cone, and in every admissible interpretation the link relation holds iff the view's meaning does (`Reduce.reduceView_fidelity`).

**Plans and certificates.** Three plans build a formula from a view, each exact (`Reduce.planFml_correct`), each with a size bound computed **before** the formula exists (`Reduce.planFml_size_le`): frontier (ungated views; size independent of ℓ), unrolled (grows with out-degree to the power ℓ), valuation (one frontier per truth pattern of the *g* distinct gates; grows with 2^*g*). `Reduce.prepareR` refuses with `notCertified`, never an answer, when the certified size exceeds the allowance; otherwise it is faithful (`Reduce.prepareR_then_run`) and within size (`Reduce.prepareR_size`). The reduced certified size never exceeds the exact size of the unreduced construction (`Reduce.linkRBound_le_compile`); this concerns representation size before grounding, not solver work. `Reduce.assessR` adds an allowance on the solver's counter (`Reduce.assessR_sound`). Since the plan of least size need not have the least solver bound, `Ops.assessSelect` tries fitting plan selectors cheapest first, records every attempt, and is sound (`Ops.assessSelect_sound`); its `exhausted` refusal means every fitting candidate exceeded the solver allowance (`Ops.assessSelect_exhausted`).

#### The direct class and the certified route `Ops.runC`

`Ops.ClassOK` holds for a request of the supported shape (presupposition true or a conjunction of denotation atoms over the arguments; body one link slot on two description terms) when every constraint is a conjunction of attribute literals, the hierarchy has a rank certificate, every description a kept gate mentions has exactly one candidate, which refers, and every other literal description is isolated (`Ops.Isolated`). Then constraints and reports mean exactly their literals (`Ops.lits_iff`) and every finite choice of argument referents and unsettled values has an admissible witness (`Ops.mkWorld_admissible`). On the class the link relation is a route on the reduced view under the interpretation's mask (`Ops.linkSem_iff_route`), the possible answers are exactly those some allowed choice and mask produce (`Ops.possible_iff`), and both direct plans return the semantic verdict (`Ops.evalPoss_correct`): `valuation` scans 2^*g* masks; `extremes` uses two masks, justified when each variable occurs with one polarity (`Ops.cg_mono`). The class check is sound (`Ops.classB_sound`); completeness is not claimed; the polarity check rejects a constant gate (`Reduce.Settlement.unate_rejects_constant`).

**Work model.** `Ops.Costed` pairs a value with counted primitive steps on a declared machine (unit-cost array cells, word operations below 2^62, list-cell visits); charges written as annotations are a trusted base, checked by inspection. `Ops.runC` recognizes the shape, evaluates a preflight certificate (a bound on the work of the remaining stages, computed from the
request's size) *before* any reduction, prepares, tests the class, certifies both plans, selects one and solves. It returns `answered` (verdict, plan, certificate), `outOfClass` with a reason, or `notCertified` with stage, certificate and allowance; the last two are not verdicts. An answer is the request's semantic verdict under every extending ι, with counted work at most the certificate, which is at most the allowance (`Ops.runC_answered`); every run with a recognized shape costs at most the maximum of the allowance and the linear shape-and-parameter pass (`Ops.runC_work_le`); answered runs stay in the word range (`Ops.runC_answered_wordRange`).

#### Edge operations and refuted candidates

An `Ops.EdgeOp` carries a premise and a preservation contract for the bounded-route question `Ops.LinkQ`; settlement and the cone are instances, and sequential composition recomputes the second operation on the first's output (`Ops.settleThenCone_preserves`). Two plausible deletions are refuted by kernel-checked counterexamples: deleting *A* → *C* because the gate-ignoring union graph has *A* → *B* → *C* fails when *A* → *B* needs a gate *g* and *B* → *C* needs ¬*g* (`Ops.unionRoute_refuted`); transitive reduction of an ungated triangle changes the one-step answer (`Ops.boundedRoute_refuted`). Deleting edges on *no* bounded route is the operation above, and it preserves answers.

### The combined cone and the admitted public route

#### The combined-distance cone T

With *dS*(*u*), *dT*(*v*) the gate-ignoring distances from a source blob to *u* and from *v* to a target blob, the combined cone T (`Combined.tcone`) keeps *u* → *v* iff *dS*(*u*) + 1 + *dT*(*v*) ≤ ℓ (compared without forming the sum, `Combined.okDist_iff`). Gates are kept unchanged on kept edges.

**Propositions.** An edge is kept iff it occurs on a gate-ignoring source-to-target walk of positive length at most ℓ (`Combined.mem_tcone`, `Combined.supported_iff_occurs`): exact support, not simple-path membership and not a minimal representation. Every gated walk of length at most ℓ between the endpoint sets uses only kept edges, in every interpretation (`Combined.gwalk_tcone_iff`). T is idempotent (`Combined.tcone_idem`), absorbs and is absorbed by C (`Combined.tcone_cone`, `Combined.cone_tcone`), absorbs settlement in the stated order (`Combined.tcone_settle_absorb`), commutes with reversing every edge and exchanging the endpoint sets (`Combined.tcone_rev`), and can be narrowed: for smaller endpoint sets and bound, T of a broader view equals T of the source (`Combined.tcone_narrow`).

**Laws that fail.** C is not idempotent: on the chain 0 → 1 → 2 → 3 with bound 2, one pass keeps 1 → 2 and a second keeps nothing (`Combined.cone_not_idem_chain4`), while T removes every edge at once (`Combined.chain4_tcone`). Settlement and T do not commute as representations (`Combined.settle_noncommute`). Ungated support is not joint gated feasibility (`Combined.gated_support_not_feasible`). Widening is not reusable: the view for bound 1 has lost edges a bound-2 question needs (`Combined.widen_not_reusable`).

**Counting and capping.** The counted construction returns exactly T (`Combined.tconeC_eq`) with work independent of ℓ (`Combined.tconeC_work_le_n`). Positive reach within ℓ steps equals reach within min(ℓ, *n*) steps (`Combined.posReach_cap`), and the link relation is the capped route on the T-view (`Combined.linkSem_iff_routeG_cap`).

#### Reuse of stored views, and summaries

A raw view, T of the edge list with its gates, gives under any later context what recomputation from the source gives (`Combined.raw_view_any_context`). A view specialized to settlement premises may be reused under premises that refine them (`Combined.specialised_view_refine`), a sufficient condition that is not necessary (`Reduce.Settlement.refine_not_necessary`). Revision fails: the view specialized to *g* false is empty and no per-edge map recovers the edges *g* true needs (`Combined.revision_deletes_needed_edge`); so does retraction, though no edge is deleted (`Combined.retraction_needs_erased_gate`).

For a known finite ungated interior, `Combined.summary` lists weighted connections between visible blobs, weighted by the least length of a walk through hidden blobs; routes between visible endpoints exist iff weighted summary walks of the same bounded total do (`Combined.summary_exact`). A summary connection is a passage, not adjacency (`Combined.summary_not_adjacency`), and a quotient forgetting lengths invents bounded routes (`Combined.quotient_hidden_length`).

#### Admission and the public route

Admission examines the whole supply; the class test examines only the kept view, so it depends on which view is kept (`Combined.classFixed_view_dependence`). `Combined.supplyProblemsC` computes exactly preparation's supply problems (`Combined.supplyProblemsC_val`), and an admitted supply whose T-view is empty has no route in any admissible interpretation: a semantic *no*, not a defective supply (`Combined.empty_view_no_route`). The core's well-formedness check, as defined, unrolls the containment hierarchy without sharing; `Combined.Public.wfC` computes the same Boolean by polynomial dynamic programs (`Combined.Public.wfC_val`), and for the supported shape admission decides exactly what `Prep.prepare` decides without building the link formula (`Combined.Public.prepare_eq_admT`).

`Combined.Public.ClassT` asks the fixed and isolated-description conditions only for gates T keeps; it contains `Ops.ClassOK` (`Combined.Public.classT_of_classOK`), and strictness is not stated as a theorem. `Combined.Public.runT` returns `answered`, `blocked`, `outOfClass` or `notCertified`. Its blocked outcome is exactly preparation's (`Combined.Public.runT_blocked_iff`), malformed input takes precedence (`Combined.Public.runT_malformed`), and every outcome that is not blocked comes from a request preparation makes ready (`Combined.Public.runT_not_blocked_ready`). An answer is the semantic verdict within certificate and allowance (`Combined.Public.runT_answered`) and equals the value of `Cascade.Reference.run` on the prepared question (`Combined.Public.runT_answered_parity`, not resource parity); under `ClassT` an empty T-view never makes *yes* possible (`Combined.Public.empty_viewT_not_yes`). When the other outcomes occur is not characterized.

The public entry `Combined.Public.publicT` normalizes the allowance below the word cap. Its outcomes are `answered`, `blocked`, `outsideDirect` (wrong shape or outside the class; not a verdict) and `resourceRefused`, naming stage, certificate, allowance and whether the class was decided (neither a semantic nor a class verdict).

- An answer is correct and costs at most its certificate, which is at most the allowance (`Combined.Public.publicT_answered`); every call costs at most the maximum of the allowance and `Combined.Public.prefixBound`, the separately stated polynomial cost of mandatory admission (`Combined.Public.publicT_work_le`).
- Answers are monotone in the allowance (`Combined.Public.publicT_mono`); allowances above the cap act as the cap (`Combined.Public.publicT_large`).
- A *solve* refusal concerns a request in the class, and any allowance at least its certificate answers it (`Combined.Public.publicT_solve_retry`). A *preflight* refusal precedes the class test: such an allowance passes the preflight (`Combined.Public.publicT_preflight_retry`), after which the request may be outside the class. Both need the certificate below the cap; a saturated certificate is a representation refusal no allowance meets.
- A class refusal comes from a request preparation makes ready (`Combined.Public.publicT_outside_cls`). The general entry `Combined.Public.generalT` is preparation followed by the core (`Combined.Public.generalT_eq`) and is sound (`Combined.Public.generalT_sound`); it is uncounted, and its budget bounds only the core's search states.

Certificate evaluation never forms a number above the cap (`Combined.Public.gsatInter_le`).

#### What the counts mean

Model P (`Combined.CostP`) declares its primitives: list step, loop step (with the control of its traversal), array read, array write, word operation (an `Option` dispatch counts as one), allocation. Code written with its combinators has a *derived* count. Organization and formula admission are derived, and so is T: `Combined.CostP.tconeP` returns the same list (`Combined.CostP.tconeP_val`) within a derived bound (`Combined.CostP.tconeP_work_le`), the per-edge test costs 1, 2 or 7 by case (`Combined.CostP.okDistP_work_some_some` and its two companions), and the bound is tight on the one-vertex self-edge cone, at 23 (`Combined.CostP.tconeP_selfEdge`). The remaining stages carry annotations, listed stage by stage in `Combined.CostAudit`, and some are not model-P upper bounds: a bitmap union charged *n* + 1 performs 4*n* + 1 primitives (`Combined.CostP.bOrP_work`). The whole-run inequality of `runT_answered` is a theorem about the counter, and a model-P statement only for the derived stages. Outside every count: input decoding and I/O, the presentation checks of `technical/06_incomplete_structure.md`, enumeration of alternatives, and summary construction. Reuse theorems prove equal answers, not saved work.
