# B3-A11 · Reasoned proposals for Books I and II

**Research proposals, not adoption.** Each proposal names the N-r2 section it would change, the Lean that develops it, what it makes possible, what it preserves, what it costs, and which existing claims it touches. Exact N-r2 remains the comparison source; nothing here edits it. The Lean lives in `COMMISSIONS/B3-A11/synthesis/` under research namespaces (`B3A11.*`), elaborated against locked N-r2.

Three kinds of order are kept apart throughout: what a theorem *needs* (mathematical dependency), what its Lean *imports*, and what a reader needs *first*.

## Summary

| # | Proposal | Home | Kind | Lean | Developed |
| --- | --- | --- | --- | --- | --- |
| I-1 | Weighted passage and both orientations of the excursion theorem | Book I §10.2 | Conservative generalization | `Passage` | Proved; N-r2 statement recovered |
| I-2 | Sameness under operations: word-closed question languages | Book I §6.2–6.4 | Conservative extension | `Retention` | Proved; reuses N-r2 `Agreement`, A10 `Revision` |
| I-3 | Question-relative coverage under formation | Book I §9 / Book III opening | Generalization | `Formation` | Proved; A10 theorem recovered |
| II-1 | Parts, contexts and port behaviour | Book II §7 | New organization-level theorem | `Passage.plug*` | Proved |
| II-2 | Exterior question classes and their exact quotients | Book II §7 / §9 | New | `Interfaces`, `critic/Critic` | Proved for bench tests (three classes) and fixed surroundings (bounded); access-relative form open |
| II-3 | Derived whole conditions | Book II §8 (integrated cases) | Worked reconstruction | `Whole` | Proved for one organization |
| R | Carrier primitive, state derived: consumer quotients of an attributed carrier | Book I §3 + §6 (exposition); Book III opening | Architecture (revised after criticism) | `State`, `Retention`, `critic/Critic` | Argued; small Lean |

## I-1 · Weighted passage, and the excursion theorem from both sides (Book I §10.2)

**Change.** State the excursion theorem for a *weighted* step relation `F : ℕ → V → V → Prop` (zero weights allowed). Derive N-r2's unit-step theorem as the specialization. Add the complementary orientation: sealing passes to the split with the outside taken as "inside", so the same theorem summarizes a hidden *interior* for questions with *exterior* endpoints.

**Why it matters.** N-r2's theorem returns a weighted walk but accepts only unit steps, so it cannot be applied a second time to the summary it produces. Hiding one part and then another — the composed state of a whole with several concealed parts — needs exactly that iteration. The orientation matters for Will's question: N-r2 summarizes the *outside* for questions between *inner* endpoints; a person outside a wall asking about what lies behind it needs the reverse. The reverse is free once sealing's symmetry is stated (`Passage.sealed_dual`; the converse needs the interface disjoint from the inside).

**Lean.** `Passage.wsteps_iff_summary` (weighted theorem); `steps_iff_summary_via_weighted` (N-r2's statement re-derived); `exterior_steps_iff`, `exterior_route_congr` (direct reuse of N-r2 proofs at the dual split).

**Preserves.** Every N-r2 §10.2 statement, literally. **Costs.** One more definition (`WRel`) and a weighted walk vocabulary in Book I; exposition must explain zero weights. **Affects.** Book II §7's reading of routes through open holders, which can then cite the iterated form. **Order.** Mathematically needs nothing beyond §10.1's walks; a reader meets it at §10.2.

## I-2 · Sameness under operations (Book I §6.2–6.4)

**Finding first.** Book I already has the construction that A09 and A10 each rediscovered: a question language, its joint observation view and agreement (`Cascade.Agreement.view`, §6.2), and the theorem that an operation respects agreement iff it descends to the view (`respects_iff_descends`). `Retention.answers` is literally that view. The gap is not a missing primitive.

**Change.** Add to §6.2 the **word-closed language**: for a declared operation class `Ω`, the language "the present answer after each admissible word". Its agreement is A10's future equivalence (`Retention.agree_words_iff_fut`), every admissible operation respects it (`fut_respects`) and so descends to the view (`futMap_descends`). Add the Nerode statement (`refines_futMap`), the interleaving criterion (`fut_union_iff`, with `Mixed.separate_not_joint`) and its informative sufficient condition (`fut_union_of_commute`: a class that commutes with another and acts only through the present answer adds nothing to retain). Scope: deterministic operations; the relational case needs a declared may/must/failures/bisimulation semantics (`Critic.Branch`). Place the A09/A10 correspondence as one theorem (`a09_fut_eq_iff_a10_fut`).

**Why it matters.** §6.4 asks whether a view chosen now serves after evidence arrives, for one update. Inquiry and physical change are *sequences* of operations from different classes. The word-closed language makes "what must be retained for these later operations" a Book I notion with a canonical answer, and makes the warning precise that sufficiency for two classes separately is not sufficiency for their mixtures.

**Preserves.** All of §6. **Costs.** A short subsection and a counterexample. **Does not supply.** Finite representation, effective minimization, physical interpretation of retained classes, or probability (see the synthesis §6). **Order.** Needs §6.2 and §6.3 only; a reader can meet it there, though its motivating examples are temporal (Book III).

## I-3 · Question-relative coverage under formation (Book I §9.5 or Book III's opening)

**Change.** Generalize A10's `formed_conservative_iff`: restricting to formed presents preserves *one* question's field iff every answer value is realized by a non-deadlocked admitted condition (`Formation.formed_field_eq_iff`). A10's all-questions result becomes the identity-question case (`a10_from_question`). Record the common operator `formedTo K x` from which A08's (admitted successor) and A10's (enabled edge) constructions are instances, with the exact premise that makes them coincide (`a08_eq_a10_iff`).

**Why it matters.** The commission noted that "question-relative coverage can sometimes preserve a field even when not every admitted case continues". This is that statement, with its exact condition. **Placement is open:** the mathematics needs only Book I's fields and `Supply.Conservative`; its motivation is Book III's formation. A reader probably meets it at Book III's opening, with a forward reference from Book I §9.5.

## II-1 · Parts, contexts and port behaviour (Book II §7)

**Change.** For a whole written as a context `C` and a part `P` whose passages stay within its own interior and interface, every walk between endpoints outside the interior is a walk of context passages and the part's *own* port traversals `Trav P` (`Passage.plug`). Parts with equal port behaviour are interchangeable in every context (`plug_congr`); substitution iterates (`plug_two`).

**Why it matters.** Book II §7 already reads the excursion theorem at organizations, but N-r2's summary is a property of the *split in a given whole*. The port behaviour here is defined from the part alone, so it is a reusable attribute of a component, and the substitution theorem is the compositionality law that "composed state of a whole" needs. **Hypotheses doing work:** the part's passages stay inside `In ∪ Face`; the context avoids `In`; endpoints avoid `In`. The critic's findings (see `synthesis/critic/CRITIC.md`) qualify how these interact with shared interfaces.

## II-2 · Exterior question classes and their exact quotients (Book II §7, §9)

**Change.** Add the theorem that the information exterior traversal can supply about a hidden part depends on the declared question class, with an exact quotient for each of three classes (`Interfaces.exact_full_abstraction`, `bounded_full_abstraction`, `reach_full_abstraction`), strictly ordered (`Example.short_long`, `Example.short_both`). For bounded routes the retained information is the least-weight port relation; it restates the canonical record of all bounded experiments (`bounded_restates`), so every hidden condition such experiments settle factors through it (`concealment`).

**Why it matters.** This answers, for traversal experiments, the commission's question "what does a useful interface retain?" — and shows the answer is a choice of consumer, not a fact about the part. It also explains N-r2's `Combined.summary_exact`, whose least-weight construction is exactly the bounded-route quotient (no formal bridge to that listed implementation is claimed).

**Hypotheses doing work, and the general form.** These are *bench-test* theorems: the experimenter may choose any context avoiding the interior, including none, and may probe at the ports; passage is stateless. The independent critic proved the form Book II should actually state for an assembled whole: when admissible contexts contain a fixed `C₀`, the exact bounded-route quotient is the least-weight relation of `C₀ ∪ P` walks between ports (`Critic.restricted_bounded_full_abstraction`), which can be strictly coarser (`Critic.Bypass.bypass_conceals_passage`); restricting endpoints to accessible vertices conceals more (`Critic.Drain.drain_accessible_conceals_trap`). **Proposal:** state the theorem relative to (question class, context class, accessible endpoints), with the bench case as the free instance. The access-relative statement is not yet proved.

## II-3 · Derived whole conditions (Book II §8)

**Change.** Add a worked integrated case in which a whole condition is defined independently of its parts ("no route from source to target") and its criterion in terms of part conditions is a theorem (`Whole.isolates_iff`), with the non-partwise result, the inquiry table, a correlated-family failure and an application of the substitution theorems (`trap_substitution`).

**Why it matters.** A05 derived its criterion as a cut-set over a *supplied route list*; here the route list is computed from a directed organization graph, so no route can be silently omitted, and the two criteria provably agree (`Critic.Drain.isolates_iff_cutset`). This is the shape of answer Will's "composed state of holes" asks for. **Limits.** The graph, edge directions, passage meanings, reachability as target and coverage are supplied; the model omits A05's depths, charging and detection.

## R · Carrier primitive, state derived (revised after independent criticism)

The first draft proposed the strongest rival to "state is a new primitive carrier": **state is the consumer-relative quotient of an attributed presentation**. `State.parity_not_coordinate` shows the quotient need not be any sub-tuple of the coordinates; `State.reset_refines` shows it moves when an operation class is added with the question unchanged; `Interfaces.Trap.same_exterior_now_different_future` shows a quotient sufficient now can fail later.

The critic showed that this cannot be the *organizing primitive*. Recutting, withdrawal and replacement change the consumer class, so the quotient must be recomputed from a finer carrier the architecture must keep anyway; correlation lives only in the joint carrier (`Whole.correlated_vs_marginals`); nondeterministic operations need their branching structure (`Critic.Branch`). The revised proposal:

> **The attributed carrier is primitive; "state for a consumer" is its derived quotient.** Book I §3 says a presentation's coordinates are not yet "the state"; §6 says sameness relative to a question language closed under declared operations is what Book III calls state for that use. Book III opens with consumers — present questions, physical continuations, interventions, observations, revisions — and their quotients of the carrier.

**What it costs.** It commits Book I to keeping a carrier rich enough to compute every quotient a later consumer needs (A07's question of a richer attributed carrier becomes an obligation with a test: can it recompute quotients after recutting?). **What it leaves open.** The right way to declare consumers that branch — a behaviour functor (coalgebra) is a promising candidate — and the different logical structures of existence, identity and organization in Will's proposal.

## Affected claims to recheck if adopted

- Book I §10.2 prose: "excursions of an outside form its summary" — would gain "and of an inside, for exterior endpoints".
- Book II §7 "Through an open holder": routes "depend … exactly on the outside's excursions" — would gain the substitution and iteration statements.
- Book I §6.4's single-update sufficiency — remains true; I-2 adds sequences.
- Book II's statements about what an interface "retains" would need the (question, context, access) relativization of II-2.
- No N-r2 theorem is weakened or contradicted by any proposal here.
