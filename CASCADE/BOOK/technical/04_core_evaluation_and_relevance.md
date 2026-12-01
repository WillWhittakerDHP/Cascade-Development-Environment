# Reference 4 — Evaluation of the core: grounding, frontier search, locality and relevance closure

The executable form of the declarative answer of the core (Book I, §15; Book II, §9): the compilation of a
question and an input into a finite constraint problem, the frontier solver and its counters, the
reference evaluator, extension by proved definitions, certified locality, the polarity certificate that
removes apparent couplings, and the relevance closure with its separated guard.

## 4.1 Modules

<!-- BEGIN GENERATED: moduledoc Cascade.Ground -->
### Cascade.Ground — compilation of Cascade formulas over an interpreted organization

The ground language (`GV`, `G`, smart constructors, `encode`/`decode`) is that of
`Cascade.Reference.Ground`.  `compile` does the preprocessing for an input that carries an
interpreted organization: it evaluates every structural atom to an explicit bearer set using
`Cascade.Org` (each set proved equal to the declarative relation), intersects it with the
description's candidates, inlines definitional laws, and expands description quantifiers over
the declared descriptions.  Smart constructors fold constants, so a qualification that no
candidate of a description can satisfy removes that description from the compiled question —
the *qualification-directed slice*, derived from supplied candidates and organisation, not from
an oracle.

**Main theorem** `compile_correct`: for every assignment `w` whose `ref` codes lie in the
declared candidate domains and every acyclic organisation,
`(compile I L env φ).eval w = true ↔ fsem I (decode w) L env φ`.

The same grounding over any certified supplier of the structural relations is
`Cascade.Supplied.compile`; at the decider of the organization it is this one
(`Organization.Supplier.compile_eq`).
<!-- END GENERATED: moduledoc Cascade.Ground -->

<!-- BEGIN GENERATED: moduledoc Cascade.Chain -->
### Cascade.Chain — verified accumulator chains for qualified quantifier questions

A qualified question `∃x. κx ∧ px` (or `∀x. κx → px`) compiles to one disjunction
(conjunction) over all declared descriptions.  As a *single* ground constraint it forces every
qualifying description's variables into the frontier at once.  Here it is replaced by fresh
auxiliary bits `aux 0 … aux (n-1)` with local defining constraints
`aux i ↔ (aux (i-1) ∘ gᵢ)` (Tseitin-style), and the question reads `aux (n-1)`.

`chain_equiv` proves that the replacement preserves, for every output value, the existence of a
consistent in-domain assignment — so the possible answers are unchanged.  Nothing here is
assumed: the auxiliary values are *constructed* (`ext`) in one direction and *read* in the
other (`chain_sound`).
<!-- END GENERATED: moduledoc Cascade.Chain -->

<!-- BEGIN GENERATED: moduledoc Cascade.Frontier -->
### Cascade.Frontier — an exact frontier dynamic program for ground finite-domain problems

Input: an ordering `vars` of variables with finite domains, a list of ground constraints, and a
set of *output* variables.  The program processes variables in order.  After a prefix `P` it
holds a *frontier* `F ⊆ P` (every variable of `P` that is an output or still shares a
constraint with an unprocessed variable) and a list `S` of value vectors on `F`.

**Invariant** (`Inv`, proved preserved by every step): `s ∈ S` iff `s = F.map w` for some
assignment `w` that is in-domain on `P` and satisfies every constraint whose variables all lie in
`P`.  After the last variable, `S` is therefore exactly the set of output projections of the
*globally* consistent assignments: a remote inconsistency empties `S` (global guard), and a
remote coupling is reflected exactly (no product-of-marginals approximation).

Positions (`pos`) and last-use bounds (`lastPos`) are *inputs* of the program; correctness is
proved for any functions satisfying the premises of `PosOK`, which the pipeline either checks
for a fast hash-based construction or establishes by proof for a slow fallback construction.

Cost: the program accumulates an explicit operation count from the actual sizes it touches
(`cnt`), bounded where costs are treated.  A state budget makes it return `exhausted` instead of a
verdict; `exhausted` is never read as a semantic answer.
<!-- END GENERATED: moduledoc Cascade.Frontier -->

<!-- BEGIN GENERATED: moduledoc Cascade.Pipeline -->
### Cascade.Pipeline — the reference evaluator and the end-to-end theorem

`Cascade.Reference.run I Q budget : Outcome` is the **reference evaluator**: the executable form
of the declarative answer `Cascade.semanticAnswer`, proved equal to it.  It is the standard
against which every question-directed route is checked, the procedure behind the explicit,
budgeted reference fallback of `Cascade.ask`, and a diagnostic; it is not the way an ordinary
question is asked (that is `Cascade.ask`).  Its stages:

1. **validate** — `Input.checkWF` (organisation acyclic + printed σ⁺ disjointness + atomic
   disjointness; candidate table length; report descriptions declared).  Failure →
   `unsupported (malformed …)`.
2. **dispatch** — `Query.which` → `unsupported (unsupportedQuestion …)`.
3. **ground** — reference-domain, existence, constraint, report-policy and answer constraints
   (`Input.problemWith`); Harel atoms become bearer sets (`Cascade.compile`).
4. **order** — a hash-based variable ordering, *checked* (`fastOK`); if the check fails, a
   proved fallback ordering is used instead.
5. **solve** — the frontier program (`Cascade.Frontier.Problem.run`), with an optional state
   budget → `exhausted`.  A budget `some b` stops the search after the first variable step whose
   frontier holds more than `b` distinct states; it bounds nothing else — not validation,
   grounding or ordering, not the work of the step that crosses it, and not machine time.
6. **answer** — read the possible output values and classify them (`Verdict.ofPoss`).

**End-to-end theorems** (`Reference.run_sound`, `Reference.run_complete`,
`Reference.run_eq_semanticAnswer`):

* every `verdict v` returned (with any budget) equals `semanticAnswer I q`;
* without a budget, every well-formed input and polar question yields
  `verdict (semanticAnswer I q)`.

Neither `checkWF` nor the polar-question restriction mentions answers or the procedure.
<!-- END GENERATED: moduledoc Cascade.Pipeline -->

<!-- BEGIN GENERATED: moduledoc Cascade.Cost -->
### Cascade.Cost — a proved bound on the operation counter of the executed frontier program

The frontier program (`Cascade.Frontier.Problem.loop`) accumulates an operation counter `ops`
computed from the sizes it actually touches at each step `i` (variable `v`, frontier `F`,
states `S`, new constraints `N`, next frontier `F'`):

  `|S|·|dom v|·(1 + Σ_{c∈N} size c + |F'|) + (|due| + 1) + |ext|`,   `|ext| ≤ |S|·|dom v|`.

**Theorem `loop_ops_le`** (formal): if the loop finishes, the counter is at most
`costBound`, an explicit expression computed from the ordering, the domains and the
constraints alone — states are replaced by the product of the frontier domains:

  `Σ_i [(Π_{u∈F_i} |dom u|) · |dom v_i| · (2 + Σ_{c∈N_i} size c + |F_{i+1}|) + |due_i| + 1]`,
where `Σ_i |due_i| ≤ |cs|` (each constraint is due exactly once).

The key lemma is that every state list is duplicate-free (`uniq_nodup`) and consists of value
vectors drawn from the frontier domains, so `|S_i| ≤ Π_{u∈F_i} |dom u|` (`states_le_prod`).

**Not proved here** (stated in COMPUTATION_AND_COST.md as unverified analysis): that machine time
is proportional to `ops` — the counter does not include the `O(m log m)` comparisons of the
sort in `uniq` or the `O(|F|)` cost of each `look`; nor any bound on the grounding step
(`Cascade.compile`), which is measured, not certified.
<!-- END GENERATED: moduledoc Cascade.Cost -->

<!-- BEGIN GENERATED: moduledoc Cascade.EndToEndCost -->
### Cascade.EndToEndCost — the formal cost bound of the reference evaluator's search

`Reference.boundPolar I q` is computed from the input and question only (ordering, domains,
constraints, frontier sequence; no states).  `Reference.runPolar_ops_le`: whenever the reference search
returns a verdict, the operation counter it reports is at most `Reference.boundPolar I q`.
<!-- END GENERATED: moduledoc Cascade.EndToEndCost -->

<!-- BEGIN GENERATED: moduledoc Cascade.Extension -->
### Cascade.Extension — the verified interface for extension vocabulary

An extension (any consumer of the core) may introduce vocabulary (location / zone, system
membership, operating time, state, behaviour under a law, …) **without** the core pretending to
know its physical meaning.
It does so by supplying a `Vocab` item:

* `Sem` — the extension's own meaning of the predicate, over an interpretation and the
  argument descriptions (any `Prop`; the library does not inspect it);
* `translate` — a reference formula for the predicate;
* `correct` — **proof obligation**: for every input, interpretation, law list and environment,
  the meaning of the translation is the extension's meaning;
* `sizeBound`, `size_le` — **cost obligation**: a proved bound on the size of the translation
  in terms of the input.  (No free-standing cost number: `size_le` is a theorem about the
  actual `translate` function.)

Formulas mixing reference syntax and extension atoms (`XFml`) are elaborated to reference formulas
(`elabX`) and then answered by the **same** reference evaluator `Cascade.Reference.run`.  `elab_correct` and
`Reference.run_ext_eq` give the end-to-end statement for extended questions; `defs_conservative` says that
adding vocabulary changes no old answer (it does not touch the input); `constraint_monotone`
says what a *world-restricting* supplied law can do (only remove possible answers), and
`Cascade.filter_changes_answer` shows it can change answers, so it must be represented as
a separate operation on the input.
<!-- END GENERATED: moduledoc Cascade.Extension -->

<!-- BEGIN GENERATED: moduledoc Cascade.Json -->
### Cascade.Json — reading the compact JSON encoding of `Input` and `Query`

Unverified adapter (syntax only): it builds the `Input` and the question that the verified
procedures receive.  Every correctness theorem is about the parsed values; the driver prints the
parsed sizes so that the parse can be audited.  Schema (also summarized in `README.md`):

* term: a natural number `d` (description literal) or `{"v": k}` (bound variable);
* formula: `"tt"`, `"ff"`, `["not",f]`, `["and",f,g]`, `["or",f,g]`, `["imp",f,g]`,
  `["denotes",t]`, `["exists",b]`, `["refIs",t,b]`, `["coref",t,u]`, `["attrIs",a,t,bool]`,
  `["constituent",X,t]`, `["member",X,t]`, `["inComponent",X,c,t]`, `["reaches",t,Y,l]`,
  `["law",i,[t,…]]`, `["allQ",κ,p]`, `["someQ",κ,p]`.
<!-- END GENERATED: moduledoc Cascade.Json -->

<!-- BEGIN GENERATED: moduledoc Cascade.Core -->
### Cascade.Core — the general inference core over one interpreted organization

* `Cascade.Verdict`, `Cascade.Syntax`, `Cascade.Semantics` — answers and verdicts, the input and
  query language, and the declarative semantics (`semanticAnswer`).
* `Cascade.Org` — executable organization queries proved equal to their declarative relations.
* `Cascade.Ground`, `Cascade.Frontier`, `Cascade.Chain`, `Cascade.Pipeline` — grounding,
  frontier search and the reference evaluator `Cascade.Reference.run`, proved equal to the declarative
  answer (questions are asked through `Cascade.ask`, which uses it as a checked standard and an explicit
  fallback).
* `Cascade.Cost`, `Cascade.EndToEndCost` — counted work and its bounds.
* `Cascade.Extension` — extending the input vocabulary.
* `Cascade.Relations` — how π, co-reference, qualification, reports and answer partitions relate.
* `Cascade.Invariance` — what a formula can see: locality, token-blindness, bearer renaming.
* `Cascade.Exact` — computing the declarative answer from a finite answer-exact list of worlds.
* `Cascade.Json` — the JSON input/output format.
<!-- END GENERATED: moduledoc Cascade.Core -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Locality -->
### Inquiry.Locality — a *computed and checked* query-relative sufficient view

The view theorem of `Cascade.Abstraction` takes a sufficient view as a hypothesis. Here the view is
**computed** (a connected component of the ground constraint hypergraph containing the answer
variable, found by an unverified hash-based search) and then **checked** (`sepOK`: every ground
constraint lies entirely inside or entirely outside the component). Soundness never depends on how
the component was found.

**What is proved** (`local_eq_semanticAnswer`): if the check passes, the possible answers are
exactly those of the component sub-problem — *provided the admissible family is non-empty*.
That proviso is essential: a remote inconsistency outside the component empties the whole family
(`Inquiry.Examples.drop_remote_unsound`).  The procedure therefore pairs the local solve with
a **global guard** — the question-independent polar question `⟨tt, tt⟩` on the whole input, whose
verdict is `noAdmissible` iff the family is empty.  The guard is a whole-input computation; its
cost is counted (it can be computed once and reused for every question and every hypothetical
observation slice on the same input, but no cache is claimed here).

**Relevance field.**  The descriptions whose reference variable is in the component.  It is a
*sufficient* view for this question on this input; it is not a claim that other descriptions are
non-existent or permanently irrelevant, and it is recomputed after every conditioning (an
observation formula can couple remote parts).
<!-- END GENERATED: moduledoc Inquiry.Locality -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Apparent -->
### Inquiry.Apparent — apparent couplings of the ground problem, and their exact elimination

In the ground problem of a polar question (`Cascade.Input.constraintsG2`) the existence bit
`ex b` of a candidate bearer occurs in one implication `ref d = b+1 → ex b` for every description
that has `b` as a candidate.  Those implications tie every pair of descriptions that share a
candidate bearer into one connected constraint system, even when nothing in the input or the
question can tell whether `b` exists.  Such a coupling is **apparent**: making every such bearer
exist satisfies all the implications at once, whatever the references are.  The same holds for an
attribute bit `val a b` that every report, constraint and the question mention with one polarity
only.  A coupling is **genuine** when the bit occurs with both polarities — a question or
constraint that reads `exists_ b`, two reports with conflicting claims about one attribute of a
shared bearer — and then it stays.

A **fixing** `σ` assigns 0 or 1 to some Boolean variables.  The **polarity certificate**
`monoOK σ true c` checks, by one pass over `c`, that every occurrence of a fixed variable in `c` has
the polarity of its fixed value (positive for 1, negative for 0).  When every constraint passes,
moving the fixed variables to their values never falsifies a constraint (`monoOK_spec`), so the
problem and the problem with the fixed variables substituted (`fixG`) have the same solutions on
every other variable (`fix_iff`).  The certificate is the proof obligation; how `σ` was proposed
(`polarityFixing`, a hash-map pass that is not trusted) does not matter.

The module also gives one-pass forms of the existence constraints (`existFrom`,
`existList_eq_existFrom`, `constraintsFast_eq`) and of the ground domains (`fastDom_eq`): the
definitions in `Cascade.Pipeline` look a candidate list up by its index, which over all
descriptions is quadratic; the forms here read the table once and are proved equal, so replacing
one by the other is a pure cost change.
<!-- END GENERATED: moduledoc Inquiry.Apparent -->

<!-- BEGIN GENERATED: moduledoc Inquiry.Closure -->
### Inquiry.Closure — the relevance closure of a polar question, and its separated guard

`Cascade.Reference.run` solves the whole ground problem of a polar question at once, whatever the
question looks at.  `closureRun` solves the same problem in three steps, each certified by a
check, none trusted otherwise:

1. **Eliminate apparent couplings** (`Inquiry.Apparent`): existence and attribute bits that pass
   the polarity certificate are fixed and substituted (`fix_iff`).
2. **Separate the question's closure**: the connected component of the answer variable in the
   reduced constraint hypergraph — the **relevance closure** of the question — is found by an
   unverified search (`Inquiry.component`) and checked to separate the reduced constraints
   (`sepCheck`); the separation lemma `Inquiry.sol_split` splits the problem into the *answer block*
   and the *rest*.
3. **Solve the answer block; guard the rest separately**: one frontier search on the answer block
   gives the possible answers; one frontier search on the rest decides whether the rest is
   satisfiable — the **separated guard**.  If it is not, the admissible family is empty and the
   verdict is `noAdmissible`.  Each search runs in the variable order with the smallest estimated
   frontier among the constraint order as listed, a depth-first order (from the answer variable;
   for the rest, from its first variable), and the component layout of `groupOrder` (`blockOrder`,
   unverified, checked by `fastOK`; ties keep the listed order for the answer block and the
   component layout for the rest).

**Theorems.**  On every input with an acyclic organization every verdict returned is
`Cascade.semanticAnswer I q` (`closureRun_sound`); with no state allowance a verdict is always
returned (`closureRun_complete`); otherwise the only other outcome is `exhausted`
(`closureRun_cases`).  `closureRunW` runs the same searches under a counted-work allowance for both
together as well; it only adds stops (`closureRunW_verdict`, `closureRunW_sound`).

**Cost.**  No complexity bound is claimed.  The procedure is exact on every polar question.  A
coupling removed under the certificate adds no variable to either search, and the first search is
confined to the question's relevance closure.  The orders of `blockOrder` change the order of a
search, never its result; the estimate that chooses among them is a heuristic.  When the reduced
hypergraph is connected, the answer block is the whole reduced problem and the procedure is a
frontier search of all of it, in a variable order of its own that may hold more states than the
reference evaluator's.
<!-- END GENERATED: moduledoc Inquiry.Closure -->


## 4.2 Reduction of the ground problem

### fixG σ (apparent couplings eliminated) / the ground problem

* **Carrier:** ground constraint lists over finite domains
* **Relationship:** substituting fixed values for existence and attribute bits that pass the polarity certificate preserves the solutions on every other variable, and the answer value.
* **Standing:** conditional
* **Premises:** the polarity certificate `Inquiry.monoOK`, checked on every constraint; fixed bits are Boolean, never the answer variable (`Inquiry.FixOK`)
* **Lost:** the fixed bits' values (they are not read by any constraint after substitution)
* **Consequence:** a fixing proposed without the check can change the answer: fixing an existence bit that the question reads turns `underdetermined` into *yes*.
* **Lean:** `Inquiry.monoOK_spec`, `Inquiry.fix_iff`, `Inquiry.fix_sat_iff`, `Cascade.Answer.Examples.IexOpen` (countermodel, executed check)

### relevance closure + separated guard / whole problem

* **Carrier:** Problem
* **Relationship:** the answer block (the answer variable's component after elimination) plus the separated satisfiability of the rest = semantic answer; the answer block alone is unsound.
* **Standing:** proved for every polar question on an input with an acyclic organization
* **Premises:** the certificate and the separation, both checked by the procedure (a failed separation check makes the whole reduced problem the answer block)
* **Preserved / Lost:** nothing about the answer is lost; the rest contributes only whether it is satisfiable.
* **Consequence:** the first search is confined to the answer block and the second decides only satisfiability; no bound on either is claimed, and when the reduced hypergraph is connected the answer block is all of it.
* **Lean:** `Inquiry.closureRun_sound`, `Inquiry.closureRun_complete`, `Inquiry.closureRun_cases`, `Inquiry.closureCore_sound`, `Cascade.Answer.Examples.answerBlockAlone` with `Cascade.Answer.Examples.IremoteOpen` (countermodel, executed check)

### qualified quantifier / unqualified quantifier of the counted predicate

* **Carrier:** polar questions
* **Relationship:** `someQ κ φ` has the answers of `someQ tt (κ ∧ φ)`, and `allQ κ φ` those of `allQ tt (¬κ ∨ φ)`, in every interpretation.
* **Standing:** proved
* **Consequence:** on a free family with unary reference κ and φ, the interval of the counted predicate decides the question without search; an empty qualification makes `every` vacuously *yes*.
* **Lean:** `Cascade.Answer.semanticAnswer_someQ`, `Cascade.Answer.semanticAnswer_allQ`, `Cascade.Answer.unaryQuantifierPoss_eq`, `Cascade.Answer.Examples.w_qualified`


## 4.3 Exposition: the reference evaluator, locality and relevance closure

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### The reference evaluator

The **reference evaluator** `Cascade.Reference.run : Input → Query → Option Nat → Outcome` is the
executable form of the declarative answer of Book I, §2.  For a supported polar query it validates
the organization and the question's scope; compiles the formula into a finite constraint problem
by proved grounding and accumulator chains; orders the variables with a verified ordering check;
and solves the problem with a frontier dynamic program whose final state set represents exactly
the feasible answers, including the empty case.  It searches the whole admissible family whatever
the question looks at, so its cost can grow with distinctions the question cannot see (`technical/01_answering.md`):
it is the standard against which every route of `Cascade.ask` is checked, the explicit fallback of
that entry under a finite allowance, and a diagnostic — not the way a question is asked.

**Correctness.**  For a well-formed input and an in-scope polar question (`checkWF`, `checkQ` —
decidable syntactic and organizational checks that do not mention the answer), the unbudgeted run
returns exactly the semantic verdict:

```lean
Cascade.Reference.run_eq_semanticAnswer :
  I.checkWF = true → I.checkQ q = true →
  Cascade.Reference.run I (.polar q) none = .verdict (Cascade.semanticAnswer I q)
```

A budget `some b` stops the search after the first variable step whose frontier holds more than
`b` distinct states; it bounds nothing else.  With a budget the run returns that verdict or `exhausted` (`Cascade.Reference.run_budget_cases`).  Malformed
and out-of-scope queries are reported as such — with the reasons `malformed` and `outOfScope`
(`Cascade.Reference.run_malformed_reason`, `Cascade.Reference.run_outOfScope_reason`) — and are never verdicts (`Cascade.Reference.run_malformed`,
`Cascade.Reference.run_outOfScope`, `Cascade.unsupported_ne_verdict`, `Cascade.exhausted_ne_verdict`).
Reporting a budget stop as underdetermination would violate this contract.

**What the cost theorem covers.**  The frontier solver's own operation counter is bounded
(`Cascade.Frontier.Problem.run_ops_le`), and so is the counter of a polar run that returns a
verdict (`Cascade.Reference.runPolar_ops_le`, `Cascade.Reference.runStats_ops_le`).  These bound the solver phase; they are not
a whole-pipeline bound covering parsing, validation, grounding and ordering, and they are not
machine time.  `checkWF` unrolls shared subblobs, so on deeply shared organizations its own cost can
grow quickly; the admitted public route of `technical/05_requests_reduction_public.md` (the entry point that checks the input and supply before
answering, `technical/05_requests_reduction_public.md`) uses a table-based admission check proved equal to
it as a Boolean, with a derived polynomial bound in the primitive-operation model of `technical/05_requests_reduction_public.md`
relative to the annotated cost of reading its tables (`Combined.Public.wfC_val`,
`Combined.CostAudit`).  A compact input can still encode tightly coupled
alternatives that make the solver expensive: correctness does not imply scalability.

**Extension by definitions.**  New vocabulary is added without changing the core.  A
`Cascade.Vocab` item carries an arity, an independent semantic predicate, a translation into core
formulas, **a proof** that the translation agrees with the predicate, and **a proof** bounding the
translation's size.  From these, `Cascade.elab_correct` and `Cascade.Reference.run_ext_eq` show that
questions in the extended language are answered by the same procedure with the extended meaning; a
question that uses no new vocabulary translates to itself (`Cascade.defs_conservative`).  Zones
(`Cascade.zoneVocab`) and a supplied behavioral law (`Cascade.lawVocab`) are examples.  The two proofs
are part of the data: no `Vocab` value exists without them.

#### What a formula can see (`Cascade.Invariance`)

* **Locality.**  A formula's meaning depends on an interpretation only through the references of
  descriptions, existence, and attribute values *at referents of descriptions*
  (`Cascade.fsem_local`).  Consequently an attribute of a bearer that no description refers to is
  invisible to every question: changing it keeps the interpretation admissible and every answer
  unchanged (`Cascade.unreferred_invisible`).  A bearer that is no description's candidate is
  unreferred in every admissible world (`Cascade.uncandidate_unreferred`).  Questions about
  *unlisted* bearers therefore need a placeholder description that may fail to refer (or a new
  bearer-level atom); no theorem about such an encoding is stated.  Scoping such a question by
  blobs instead is wrong in general: in the listed examples a blob-level scope gives a determined
  answer where the truth is open (`Cascade.Examples.Listed.presence_scope_wrong`), and scoping by
  descendant blobs does not reach the bearer-level truth (`Cascade.Examples.Listed.splus_not_bearer`).
* **Token-blindness.**  Substituting co-referring descriptions never changes a formula's meaning
  (`Cascade.fsem_token_blind`): every qualification is about bearers, not about description
  tokens.  A qualification of the token itself is not native but is *encodable*: shadow
  descriptions refer to dedicated token bearers carrying the qualification as an attribute
  (`Cascade.reify`, `Cascade.qualTok_reify`); the encoding keeps co-reference and denotation of the
  real descriptions (`Cascade.coref_reify`, `Cascade.denotes_reify`), never lets a shadow co-refer
  with a real description when the token bearers are fresh (`Cascade.reify_shadow_not_coref`), and
  makes the token qualification of a non-denoting description askable
  (`Cascade.reify_askable_nondenoting`, `Cascade.tokenQual_encoded`).
* **Bearer renaming.**  On the anonymous fragment — formulas that name no bearer token and do not
  consult the organization (`Cascade.Anon`) — meaning is invariant under any injective renaming of
  bearers (`Cascade.fsem_rename`), so answers are neutral (`Cascade.answerOf_neutral`).  `refIs`
  names a bearer token and is not neutral (`Cascade.refIs_not_neutral`); this is intended, because
  candidate bearers are input-declared tokens placed in the organization by `μ`.

#### Computing the answer from a finite list (`Cascade.Exact`)

The admissible family is never finite — worlds are arbitrary functions — so `semanticAnswer` is
not computed by enumeration.  It can be computed from any finite list of admissible
interpretations that is **answer-exact**: every admissible interpretation gives the answer of some
listed one (`Cascade.AnswerExact`, `Cascade.semanticAnswer_of_exact`); on such a list the declarative
answer is the verdict of the generic listed evaluator of `technical/02_families.md`
(`Cascade.semanticAnswer_listedEval`).  A Boolean question over any listed model encodes a polar
question when the encoded family is answer-exact (`Cascade.Translates`); the model's verdicts are then
the core's (`Cascade.translate_determined`, `Cascade.translate_underdetermined`).  Every core example
of this book is proved this way and then run through `Cascade.Reference.run` by `Cascade.Reference.run_eq_semanticAnswer`
(`Cascade.Examples.Inference`), for instance:

* **definite disjunction without a witness**: a description that refers to the Gas bearer or the
  Electric bearer of the Heater; "is it below Gas or below Electric?" is determined *yes* while
  each disjunct is open (`Cascade.Examples.Inference.disjunction_run`);
* **odd cycle against chain**: three descriptions over two bearers with "adjacent ones do not
  co-refer"; closing the cycle leaves no admissible interpretation, the open chain is open
  (`Cascade.Examples.Inference.cycle_run`);
* **annihilation**: with the Vent emptied, the support question (constituency) is still *yes* and
  atom membership still *no* — identical verdicts on the full and the annihilated models — while
  configuration membership separates them; the meaning has annihilation, and the formula language
  has no configuration atom with which to ask about it (`Cascade.Examples.Inference.annihilation_run`).

### Accepting evidence, revising the model, issues and locality

#### Certified locality

A connected component of the ground constraint hypergraph containing the answer variable is found by an unverified, fuel-bounded search; the check `Inquiry.sepOK` then verifies that every ground constraint lies wholly inside or outside it. A separated system has a solution with output *k* iff its inside has one and its outside is satisfiable (`Inquiry.sol_split`), so when the check passes and the family is nonempty the local possible answers are the possible answers (`Inquiry.local_poss_iff`). Nonemptiness is decided by a global guard, the polar question ⟨true, true⟩ on the whole input, which is `noAdmissible` iff the family is empty (`Inquiry.guard_noAdmissible_iff`). Every verdict of guard, check and local solve together is the semantic answer (`Inquiry.local_eq_semanticAnswer`); when the check fails the full calculation is used, and the unbudgeted local-first solver equals `Cascade.Reference.run` (`Inquiry.localSolver_eq`).

**Countermodels.** A self-contradictory record about a remote description leaves the local variables satisfiable; dropping it turns `noAdmissible` into determined *yes* (`Inquiry.Examples.drop_remote_unsound`). Locality is not containment in the organization: a breaker outside the furnace hierarchy, tied to the motor by a supplied law and reported off by a strict source, determines the motor question, while a slice keeping only the furnace side leaves it underdetermined (`Inquiry.Examples.slice_drops_supply_path`).

The component is not claimed minimal, the descriptions it reports form a sufficient view for this question only, and no cache of the guard is claimed. The pattern recurs throughout this book: an unproved optimization is admitted only behind an independent check that prevents a false confident answer.

#### Apparent coupling and the relevance closure

The ground problem of a polar question (`Cascade.Input.constraintsG2`) has three kinds of variable: the reference code of each declared description, the existence bit `ex b` of each candidate bearer, and the attribute bits `val a b`. Two descriptions are **coupled** in it when some ground constraint mentions variables of both. Some couplings are only **apparent**. The existence bit of a bearer occurs in one implication `ref d = b+1 → ex b` for every description with candidate *b*, so all descriptions that share a candidate bearer form one connected constraint system; yet making every such bearer exist satisfies all these implications at once, whatever the references are, unless a constraint or the question reads `exists_ b` with the opposite force. The same holds for an attribute bit that every report, constraint and the question mention with one polarity only. A coupling is **genuine** when its bit occurs with both polarities: a question or constraint that asks whether *b* exists, two reports with conflicting claims about one attribute of a shared bearer.

**The polarity certificate.** A *fixing* σ assigns 0 or 1 to some existence and attribute bits (`Inquiry.Fixing`). The check `Inquiry.monoOK` passes on a ground formula when every occurrence of a fixed bit in it has the polarity of its fixed value. If it passes, moving the fixed bits to their values never falsifies the formula (`Inquiry.monoOK_spec`), and therefore the constraint list and the list with the fixed bits substituted (`Inquiry.fixG`) have the same solutions on every other variable, with the same answer value (`Inquiry.fix_iff`). The certificate, one pass over each constraint, is the proof obligation; the fixing itself is proposed by an unverified pass over the polarities (`Inquiry.polarityFixing`).

**The relevance closure.** After elimination, the connected component of the answer variable in the reduced constraint hypergraph is the question's **relevance closure**. It is found by an unverified search and checked to separate the reduced constraints (`Inquiry.sepCheck`); by the separation lemma above (`Inquiry.sol_split`) the possible answers are those of the *answer block* (the closure and its constraints), provided the *rest* is satisfiable. The rest is decided by its own frontier search for satisfiability alone, its components laid out one after another by an unverified reordering (`Inquiry.groupOrder`) that changes the order of the search, not its result — the **separated guard**. If the rest has no solution the family is empty and the verdict is `noAdmissible`.

**Theorem** (`Inquiry.closureRun_sound`, `Inquiry.closureRun_complete`, `Inquiry.closureRun_cases`). On every input whose organization is acyclic, every verdict of `Inquiry.closureRun` is `Cascade.semanticAnswer I q`; with no state allowance a verdict is always returned; with one, the only other outcome is `exhausted`.

Both checks are needed, as two executed checks show (`#guard`, run by Lean's evaluator, not proved in the kernel). "Does bearer 0 exist?" reads the existence bit of bearer 0 with both polarities; fixing it would answer *yes*, the certificate refuses the fixing, and the answer is `underdetermined`, since bearer 0 may exist without being referred to (`Cascade.Answer.Examples.IexOpen`). A contradiction about a description outside the closure leaves the answer block satisfiable; the answer block alone answers `underdetermined`, and the separated guard finds that the rest has no solution (`Cascade.Answer.Examples.IremoteOpen`, `Cascade.Answer.Examples.answerBlockAlone`).

**What the closure saves, and what it does not.** The procedure is exact on every polar question; no complexity bound is claimed. A coupling removed under the certificate adds no variable to either search, and the first search is confined to the question's relevance closure. In an executed example — ten descriptions sharing twelve candidate bearers, one constraint between descriptions 0 and 1, the question "is description 0 in Gas?" — the closure is those two descriptions and the answer variable (`#guard` in `Cascade.Answer.Examples`, read from the instrumented copy `Inquiry.closureRunStats`). When the reduced hypergraph is connected, the answer block is the whole reduced problem: the procedure is then a frontier search of all of it, in a variable order of its own that may hold more states than the reference evaluator's, and a question whose compiled formula mentions every description (a nested quantifier, for instance) makes the closure that large. The certificate is sufficient, not minimal: a tautology about the existence of a bearer gives its bit both polarities, and the coupling stays although it decides nothing. No complexity bound is claimed. The definitions of `Cascade.Pipeline` read a description's candidate list by its index; the procedure uses one-pass forms of the existence constraints and the domains, proved equal (`Inquiry.constraintsFast_eq`, `Inquiry.fastDom_eq`), so that its cost on many descriptions is not dominated by those look-ups.

Certified locality (above) separates the same kind of component without eliminating apparent couplings, so that on a family with shared bearers its component is usually the whole input, and its guard is a reference search of the whole input. The relevance closure's guard is a satisfiability search of the rest of the input only.
