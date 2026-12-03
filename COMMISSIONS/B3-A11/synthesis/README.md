# B3-A11 · State, inquiry and organization — where we now stand

**Return of the B3-A11 integrative commission. Provisional research; nothing is adopted.** Issued base `11eba4180c9d2d1c4231b75cdbf6bac83b917c4e` on `research/b3-a11-integrative-synthesis`; work branch `research/b3-a11-investigation`. Exact N-r2 is the comparison source throughout and is untouched.

Companion files: [PROPOSALS.md](../PROPOSALS.md) (reasoned changes to Books I and II), [PORTS.md](../PORTS.md) (what was reused, ported, generalized or newly built), [critic/CRITIC.md](critic/CRITIC.md) (independent criticism and its Lean), [VERIFICATION.md](../VERIFICATION.md) (commands and results).

---

## 1. The one-paragraph answer

Will asked what traversal and observation *around* an organized thing can tell us about its unseen conditions and the composed state of the whole. The mathematics gives a sharper answer than either "the interface tells you" or "you can't know":

> **What exterior experimentation can establish about a hidden part is a quotient of the part's port behaviour, and *which* quotient is fixed by three declared things: the class of questions, the contexts the experimenter may impose, and the endpoints the experimenter can reach.** On the bench — any context, probes at the ports — the quotients are exact and strictly ordered: weighted ports for exact-length routes, least weights for bounded routes, Boolean connectivity for reachability. In a whole that stays assembled, the fixed surroundings coarsen the quotient (a bypass can hide whether a part passes at all), and inaccessible ports hide more (behind a closing valve, a dry trap and a wet trap are indistinguishable from sewer, room and outdoors). Concealment is a single-time statement: under a declared loss law, waiting and observing again can recover what one experiment cannot.

The same pattern — *declared consumers determine a canonical quotient* — organizes A09's future information, A10's retention, A08/A10's formation, the exterior experiments, and Book I's existing theory of sameness (§6). After independent criticism, the architectural claim is narrower than the first draft's: **the quotients are derived from an attributed carrier, not a replacement for it** (§7–8).

## 2. Turning Book I's excursion theorem around

N-r2 already contains the right theorem, in Book I §10.2, read at organizations in Book II §7. But it faces the wrong way for Will's question.

```
   N-r2 orientation                          Will's orientation
   (endpoints inside, outside hidden)        (endpoints outside, inside hidden)

        outside ░░░░░░░░░░░░░                      outside   a ●          ● c
          ░ excursion ░                                       │            ▲
     ─────●───────────●─────  interface      ─────────●───────┴──●─────────┴──  interface
          │  inside   │                               ░░ traversal ░░
          a ●───────● c                               ░░  (hidden) ░░
```

**Sealing is symmetric** (`Passage.sealed_dual`): if no step joins inside to outside, the same is true with their roles swapped. So N-r2's own proof applies to the complementary split, and between exterior endpoints a walk exists iff a weighted walk of exterior steps and *interior traversals* exists (`exterior_steps_iff`); two systems with the same exterior steps and the same interior traversals answer every exterior route question alike (`exterior_route_congr` — this *is* N-r2's `route_congr_summary`, reused).

One limitation surfaces immediately. The theorem accepts unit steps and returns weighted walks, so it cannot be applied again to its own output — but a whole with several hidden parts needs exactly that. `Passage.wsteps_iff_summary` proves the theorem for weighted relations (zero weights allowed), and `steps_iff_summary_via_weighted` re-derives N-r2's statement from it. This is a conservative Book I change (proposal I-1).

## 3. Parts, contexts and the composed whole

Book II talks about parts; the excursion theorem talks about splits of one given relation. To speak about a *part* we need its behaviour defined from the part alone. Write a whole as a **context** `C` (everything else, avoiding the part's interior) together with a **part** `P` (passages inside its interior and interface). The part's **port behaviour** `Trav P` is its own nonempty walks between interface vertices, with weights.

> **Plug-in theorem** (`Passage.plug`). Between endpoints outside the interior, walks of `C ∪ P` are exactly walks of `C ∪ Trav P`.
> **Substitution** (`plug_congr`). Parts with equal port behaviour are interchangeable in *every* context.
> **Iteration** (`plug_two`). Two parts can be replaced in turn; neither interior may meet the other part's interface.

This is the compositionality law that "composed state of a whole" needs: the whole's exterior behaviour is computed from the context and the parts' port behaviours, and nothing else about the interiors.

## 4. What exterior experiments can learn — three exact quotients

An experimenter chooses a context and asks a route question between exterior endpoints. Write `MinEq` for "same least weight between every pair of ports" and `BoolEq` for "same port-to-port connectivity".

| Exterior question class | Exactly what is retained | Theorem |
| --- | --- | --- |
| exact-length routes | weighted port relation `Trav P` | `Interfaces.exact_full_abstraction` |
| bounded routes `≤ ℓ` | least-weight port relation | `Interfaces.bounded_full_abstraction` |
| reachability | Boolean port relation | `Interfaces.reach_full_abstraction` |

Each row reads: *for all contexts and all exterior questions of the class, the two parts answer alike* **iff** *their summaries agree.* This is a **bench test**: completeness uses the empty context with probes at the ports. Soundness comes from the plug-in theorem and a domination lemma; completeness uses the empty context, which already separates different summaries. The rows are strictly ordered (`minEq_of_eq`, `boolEq_of_minEq`; strictness by `Example.short_long` and `Example.short_both`):

```
   short:  0 ───────────▶ 1          long:  0 ──▶ 2 ──▶ 1        both:  short ∪ long
           weight 1                         weight 2

   reachability   : short = long = both
   bounded routes : short = both ≠ long        (a bound of 1 separates)
   exact length   : short ≠ both               ("exactly 2?" separates)
```

The bounded-route summary **restates** the canonical record of all bounded experiments (`bounded_restates`). Two consequences follow by Book I's `Resolves`:

- **Concealment** (`concealment`): every question about the hidden configuration that bounded exterior experiments settle is already settled by the least-weight port record.
- **Recoverability** (`port_recoverable`): that record is itself exterior-recoverable.

So for bench tests of this class, "what can be known from outside" has an exact, constructive answer. It is also the abstract counterpart of N-r2's computational `Combined.summary_exact`, whose listed summary keeps exactly least weights through hidden blobs.

**What the hypotheses are doing.** Positive weights (so a nonempty route stays nonempty); interface disjoint from interior; stateless passage (traversal never changes the part); and — consequentially — the experimenter may choose *any* context avoiding the interior, including none, and may use interface vertices as endpoints. The independent critic made both freedoms explicit and proved the general form for an assembled whole:

| Experimenter | What is retained | Theorem |
| --- | --- | --- |
| bench: any context, port access | `Trav P` quotients above | `Interfaces.*_full_abstraction` |
| contexts must contain fixed `C₀`, port access | least weights of `C₀ ∪ P` walks between ports — can be strictly coarser | `Critic.restricted_bounded_full_abstraction` |
| a one-step bypass around the part | not even whether the part passes | `Critic.Bypass.bypass_conceals_passage` |
| drain fixed, only sewer/room/outdoors reachable | not the trap's dry/wet condition behind a closing valve | `Critic.Drain.drain_accessible_conceals_trap` |

The access-relative general statement (contexts × endpoints) is not yet proved; it is the first open question in §10.

## 5. A worked whole: the drain, derived

A05 obtained its criterion `isolates ⇔ (trapSealed ∨ valveCloses) ∧ plugSeated` as a cut-set over a *supplied list of routes*. Here the routes are not listed: the whole condition is reachability — *no gas route from the sewer to the room* — in a directed organization graph with local passage meanings, so no route can be silently omitted. The critic proves the two criteria coincide (`Critic.Drain.isolates_iff_cutset`); the gain is that the route list is computed, not that nothing is supplied.

```
          trap(4)        valve(5)
 sewer 0 ────────▶ 1 ────────────▶ 2 room
    │                                ▲
    ├──── cleanout(6) ───────────────┤
    │                                │ (indoor vent)
    └──── vent(7) ───▶ 3 outdoors ───┘
```

| Result | Theorem |
| --- | --- |
| isolation ⇔ (trap wet ∨ valve closes) ∧ plug seated ∧ vent outdoors | `Whole.isolates_iff` |
| no conjunction of unary part conditions expresses it | `Whole.not_partwise` |
| knowing isolation leaves the trap open | `Whole.isolation_leaves_trap_open` |
| a stuck valve then settles the trap | `Whole.stuck_valve_settles_trap` |
| a correlated family settles isolation; its marginals do not | `Whole.correlated_vs_marginals` |
| replacing the trap's interior by a direct passage with equal Boolean ports changes no reachability answer (endpoints outside the trap, including the junction) | `Whole.trap_substitution` |
| with only sewer, room and outdoors reachable, a closing valve conceals whether the trap is dry | `Critic.Drain.drain_accessible_conceals_trap` |

The series pair contributes a disjunction, the parallel routes a conjunction. The whole condition is not partwise, yet it is *entirely computed* from organization and part behaviour — so the example supports neither irreducibility nor "the whole is the conjunction of its parts". What remains supplied: the graph and edge directions, the passage meanings, reachability (not flow) as the target, and coverage — the A05 review's required coverage correction is untouched here.

**Present versus future** (`Interfaces.Trap.same_exterior_now_different_future`). A trap passes gas only when dry. Depths 1 and 2 have the same port record, hence the same answer to *every* bounded exterior experiment in *every* context. Under a declared loss law (`depth ↦ depth − 1`), A10's future equivalence separates them. The present exterior record is insufficient for the future — A05's review finding (`same_current_whole_different_future_fields`), now explained as a mismatch between two consumer classes. The critic sharpened this in both directions: over all horizons the future quotient is the exact depth (`Critic.TrapTime.trap_fut_iff`), so the "threshold class" of the first draft was a one-step artefact; and the same theorem says repeated observation while waiting *recovers* the depth. Concealment is single-time; waiting is an experiment.

## 6. Retention: one construction that A09, A10 and Book I share

The commission asked whether A09's future-answer map and A10's future equivalence are "the same information". They are — and **Book I already had the construction**.

- N-r2 Book I §6.2 defines a question language, its joint observation view `Cascade.Agreement.view`, and agreement; `respects_iff_descends` says an operation respects agreement iff it descends to the view.
- `Retention.answers` is literally that view.
- A10's `Fut` is agreement on the **word-closed language** "the present answer after each admissible word" (`agree_words_iff_fut`). Every admissible operation respects it (`fut_respects`), so it descends to views (`futMap_descends`): the canonical record updates itself.
- A09's `fut` equals A10's `Fut` with all operations allowed, now a theorem (`a09_fut_eq_iff_a10_fut`), not just a managing observation.
- Nerode (`refines_futMap`): every exact self-updating summary answering the present question refines the canonical one; re-proved from A10's `le_fut` with Book I's `Resolves`.

**Mixtures.** Sufficiency for two operation classes separately is not sufficiency for their interleavings (`Mixed.separate_not_joint`, `Mixed.summary_separate_not_joint`). The exact criterion (`fut_union_iff`) — the meet of the separate equivalences is joint future equivalence iff it is preserved by every operation — is close to definitional, as the critic noted. The informative condition, added in response (`fut_union_of_commute`): **if the second class commutes with the first and acts only through the present answer, retention for the first class alone suffices for every interleaving.** Operations that are passive bookkeeping on what is already answered add nothing to retain; operations that consult hidden distinctions do.

**Scope.** `Retention` treats deterministic operations. With nondeterminism the retained record depends on a further semantic choice: in the classical `a(b+c)` / `ab+ac` pair, a may-question cannot separate the two and a must-question can (`Critic.Branch.may_equiv`, `must_separates`). Linear-time, failures and bisimulation retention differ; A10's `Ladder` already shows their lattice.

What this does *not* buy: a finite representation, an effective minimizer, a feasible experiment, a stable estimator or a physical interpretation of the retained classes. A canonical quotient exists for free; using it is where the work is.

## 7. State: a primitive, or a quotient? The strongest rival

| | Attributed coordinates (A07, Will's bearer proposal) | Consumer-relative quotient (A09/A10, this synthesis) |
| --- | --- | --- |
| What "state" is | a value of degrees of freedom borne by a bearer | what must be retained for a declared class of later questions and operations |
| Supplies | meaning, identity, the operations, provenance of a distinction | a canonical, coarsest record; exact updates |
| Loses | minimality — coordinates can carry more than any consumer needs | which degree of freedom a distinction came from |
| Lean | A07 `Presentations`, `Correspondence` | `Retention`, `Interfaces`, `State` |

`State.parity_not_coordinate`: for the consumer "do the two readings differ?", the retained state is their parity — no single coordinate suffices, and the pair is not coarsest. `State.reset_refines`: adding a "reset" operation forces the whole pair to be retained, with the present question unchanged.

**Synthesis position, revised by criticism.** The first draft presented consumer-relative quotients as the organizing primitive. The critic's argument is decisive against that: recutting, withdrawal and replacement change the consumer class, and the new quotient must be recomputed from a finer carrier that the architecture must keep anyway; correlation (`Whole.correlated_vs_marginals`) lives only in the joint carrier; nondeterminism (`Critic.Branch`) needs the branching structure. So:

> **The carrier is primitive; consumer quotients are derived.** An attributed carrier (A07; Will's bearer with its degrees of freedom) supplies meaning, identity, provenance, correlation and branching. A declared consumer class supplies which distinctions matter now. "State" in Book III is best read as *the quotient of the carrier for a declared consumer*, with sufficiency theorems connecting them case by case.

This still changes Book III's opening: it should introduce **consumers** (present questions, physical continuations, interventions, observations, revisions) and their quotients, rather than a single state carrier. It does not remove the need for A07's richer attributed carrier; it gives that carrier a job. The coalgebraic reading the critic suggests — a behaviour functor fixing the observation and branching type — is a promising way to make the choice of consumer explicit.

## 8. Criticism and what it changed

*(See [critic/CRITIC.md](critic/CRITIC.md) for the full independent report and its Lean. This section records how it changed the work.)*

An independent critic, who had not seen the work being produced, read the modules, the N-r2 sources, the returned A05/A08/A10 modules and the reviews, and wrote `critic/Critic.lean` (compiles; only `propext`, `Classical.choice`, `Quot.sound`) and `critic/CRITIC.md`. Its findings changed the work as follows.

| Finding | Response |
| --- | --- |
| Full abstraction is a bench test: completeness uses only the empty context with probes at the ports (`empty_ctx_suffices`) | Accepted. Headline and §4 relativized to (questions, contexts, endpoints). |
| For contexts containing a fixed `C₀` the exact quotient is `C₀`-relative and can be strictly coarser (`restricted_bounded_full_abstraction`, `bypass_conceals_passage`) | Accepted as the general form; now part of the integrated build (`B3A11.criticism_junction`). |
| In the drain, the trap's port includes an inaccessible junction; with accessible endpoints a closing valve conceals the trap (`drain_accessible_conceals_trap`) | Accepted; `Whole` docstring and §5 corrected. |
| "A05 stipulated its criterion" overclaims; A05 derived it as a cut-set over a supplied route list (`isolates_iff_cutset`) | Accepted; wording now "computes the route list from an organization graph". |
| The trap's "threshold class `≥ 2`" is a one-step artefact; waiting recovers the depth (`trap_fut_iff`) | Accepted; docstrings and §5 corrected. The positive half became a finding. |
| `fut_union_iff` is near-definitional; give an informative condition | Answered with a new theorem, `Retention.fut_union_of_commute`. |
| `Mixed` labels "physical"/"inquiry" are prose only | Accepted; labels removed; a product carrier is posed as next work (§10). |
| `Retention` is deterministic; `Formation` relational; nondeterminism makes retention semantics-dependent (`Branch`) | Accepted; scope stated; §10. |
| `Formation` omits `∃x∀s'` ("I choose, nature responds"): strictly inside `Viab`, incomparable with `Inv` (`quantifier_square`) | Accepted; cited in `Formation` and integrated. |
| Passage is stateless; observations and hidden behaviour are both routes, so non-passage conditions are invisible by construction | Accepted as stated scope. |
| Architecture: quotients must be derived from an attributed carrier, not primitive | Accepted; §7 revised. |
| Confirmed: weighted excursion theorem and N-r2 recovery, `sealed_dual`, `plug*`, `not_partwise`, inquiry table, `correlated_vs_marginals`, question-relative coverage, A09=A10 bridge (modest) | Retained. |

## 9. Formation, admission and response

The returns used "formed" for different constructions; here they are one operator with different targets (`Formation.formedTo K x`: admitted, with a response at `x` into `K`). A08 takes `K = adm` (admitted successor); A10 takes `K = univ` (enabled edge). They coincide exactly when every enabled input of an admitted condition has an admitted response (`a08_eq_a10_iff`), and differ otherwise (`Example.a08_ne_a10`).

**Coverage is question-relative** (`formed_field_eq_iff`): restricting to formed presents preserves one question's field iff every answer value is realized by some non-deadlocked admitted condition. A10's all-questions theorem is the identity-question case (`a10_from_question`). Safety ("every response stays admitted") holds vacuously at a deadlock, so it is not inside viability (`Example.deadlock_safe_not_viable`); adding liveness repairs exactly that (`ainv_live_sub_viab`).

## 10. Questions that became more interesting

1. **Access-relative full abstraction.** The critic proved the fixed-surroundings form for bounded routes. What is the exact quotient relative to *both* a context class and an accessible-endpoint set, for each question class? The drain example shows the answer can hide part conditions that matter to the whole.
2. **Stateful parts.** A trap drained by siphonage, a check valve whose state depends on flow direction: traversal changes the part. Their port behaviour is a transducer, not a relation. What replaces `Trav`, and does a substitution theorem survive?
3. **Physical versus information operations on a product carrier.** Model inquiry acts as acting on an information component and physical change on the subject; prove when mixtures need more retention (`fut_union_of_commute` is the first positive answer).
4. **Quantitative and probabilistic interfaces.** The three quotients are images of one weighted relation under Boolean, tropical and identity semantics. Probability needs path *sums* and an independence account; costs need min-plus; possibility needs max. A common semiring algebra is available, but meanings must not transfer through a shared formula (A09/A10 review).
5. **Correlated hidden configurations.** Per-configuration port records are exact; pooled sets of possible port records are not (`Whole.correlated_vs_marginals`, N-r2 `Excursion.Correlated`). What is the economical richer interface for a *family* — the set of jointly possible port records, a relation between parts' records, or a shared hidden witness (preparation `Records`)?
6. **Intervention as context.** An experimenter's context is a kind of intervention. Treating contexts as operations would place exterior experiments inside the word-closed languages of §6, mixing physical, experimental and inquiry operations in one algebra. Which operations commute?
7. **The attributed carrier and its behaviour functor.** If the carrier is primitive and quotients derived, what is the minimal richer carrier Book I needs, and does a behaviour functor (coalgebra) give the right way to declare consumers, including nondeterministic ones?
8. **From existence to access.** A canonical quotient exists; finite, feasible, stable access to it is a separate theory (A09's finite-horizon and observer results are partial answers).

## 11. Sources read and how they were used

| Source | Use |
| --- | --- |
| N-r2 Book I §6.2–6.4, §10.1–10.4; Book II §7–8 (prose and Lean) | Reused (`Agreement`, `Observation`, `Excursion`, `Field`); generalized (excursion theorem); placement of proposals |
| A10 `Revision`, `Ladder` | Imported unchanged and used |
| A08 `Formation` | Imported unchanged and used |
| A09 critic `fut`, `runU` | Ported verbatim; bridged to A10 |
| A05 return and review | Model reconstructed as a derived criterion; review's future-field finding explained |
| A06, A07 reviews; A07 `Presentations`, `Correspondence` | Rival account of state (§7); not imported |
| A01–A04 returns, preparation prose and Lean | Read as context through the reviews and source guide; the preparation's transport, hidden-witness and `CoupledFormation` constructions are cited as predecessors, not transferred |
| Independent critic (`critic/`) | Rival constructions and counterexamples, imported into the integrated build; changed the headline, the drain and trap claims, `Retention`'s scope and the architecture (§8) |
| Established theory | Contextual equivalence and full abstraction (Milner; Plotkin), Myhill–Nerode, tropical (min-plus) path algebra, viability/invariance kernels (Aubin), safety/liveness (Lamport; Alpern–Schneider) — used as orientation for definitions; no external theorem is imported |

The preparation corpus (531 Lean files on the historical Second Assembly) was not systematically transferred. Its `History/TransportCriterion`, `Records` and `Dynamics18/CoupledFormation` developments are the closest predecessors to §§3, 6 and 9 and should be compared in detail in later work; A10 already transferred the untimed transport criterion.

## 12. Verification in brief

All seven modules (`Passage`, `Retention`, `Interfaces`, `Formation`, `Whole`, `State`, `Synthesis`) and the critic's module (imported by `Synthesis`) elaborate against locked N-r2 through the repository's research runner; see [VERIFICATION.md](../VERIFICATION.md) for the exact base, commands, file scope, axioms and limits.
