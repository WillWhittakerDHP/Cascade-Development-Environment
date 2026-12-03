# B3-A11 — Independent mathematical critique of the synthesis modules

**Scope.** I reviewed `synthesis/{Passage,Retention,Interfaces,Formation,Whole,State,Synthesis}.lean` against locked N-r2 (`Cascade/Excursion.lean`, `Observation.lean`), A05 `Drain.lean`/`Redundant.lean`, A08 `Formation.lean`, A10 `Revision.lean`/`Ladder.lean`, and the A05/A09/A10 reviews. The Lean probe is `critic/Critic.lean` (namespace `B3A11.Critic`). It compiles against the staged investigator modules with no `sorry`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The repository copy of `Retention.lean` was edited during the review (§3 docstring, 295 lines). My probe imports the compiled staged version; nothing it uses changed.

Tags: **[error]** wrong as stated · **[overclaim]** prose exceeds the theorem · **[hidden premise]** a premise does work that the prose does not show · **[rival]** an alternative construction · **[confirmed]** survives scrutiny.

---

## A. Interfaces and full abstraction

### 1. [hidden premise] The completeness half of every full-abstraction theorem uses only the empty context, with the experimenter standing on the ports

`exact_full_abstraction`, `bounded_full_abstraction` and `reach_full_abstraction` each prove completeness by instantiating `Context` with `none` and taking endpoints `(· = x)`, `(· = y)` for interface vertices `x`, `y`. Two hypotheses therefore carry the result:

* **Endpoint access.** The endpoint condition is only `¬ In a`, so interface vertices count as "exterior". The experimenter is assumed to be able to inject and detect at every port.
* **Context freedom.** Quantifying over *all* `Context In` includes the empty one. That means the part is detached from the whole and probed alone.

`Critic.empty_ctx_suffices` makes this explicit. Agreement on exact routes in the empty context, with endpoints at the ports, already yields agreement in every context. Within this result, "all contexts" adds no distinguishing power; it only sets how much the experimenter may disassemble.

The theorems are correct. The prose ("what exterior traversal can learn about a hidden part"; "everything exterior bounded-route experimentation can establish … factors through the least-weight port relation") reads as a claim about an experimenter outside a *standing* whole. The theorems are about a bench test of the detached part with probes on its ports.

**Repair.** Rename or restate the result as "bench-test full abstraction (free contexts, port access)". Add the restricted-class statement in Finding 2 as the general form.

### 2. [rival / proved] The correct statement for a fixed surrounding organization is relative, and it can be strictly coarser

Suppose admissible contexts must contain a fixed organization `C₀` (the rest of the house cannot be removed). Then `Critic.restricted_bounded_full_abstraction` holds. Its hypotheses are interface disjoint from interior, both parts `PartOf` and positive, and `C₀` a positive context. Under them, bounded indistinguishability across all contexts `C ⊇ C₀` holds **iff** the two parts mutually dominate in the `C₀`-relative least-weight walk relation on the interface (`RelMinLe C₀ P P' ∧ RelMinLe C₀ P' P`). That relation is over walks of `C₀ ∪ P` between ports, not over `Trav P`. The theorem uses a general domination lemma (`dominateW`, each passage replaced by a walk of no greater weight). The investigator's theorem is the special case `C₀ = none`.

`Critic.Bypass.bypass_conceals_passage` instantiates it with a one-step bypass `0 → 1` around the part:

* The investigator's `long` part (a passage `0 → 2 → 1` through the interior) is indistinguishable from the **empty part** by every bounded route question in every context containing the bypass.
* Yet the two parts' Boolean port relations differ (`¬ BoolEq`).

So under a natural restriction, the stated "exactly what is retained" over-retains. A surrounding organization can conceal not only a length but whether the part passes at all. Physically this is a loose cleanout masking the trap, which is A05's own observation.

**Repair.** Make the retained record a function of the context class: `Trav P` is the record for the free class, and the `C₀`-closure is the record for the class extending `C₀`. The table in the `Interfaces` docstring should gain this row.

### 3. [hidden premise / proved] In the actual drain, the trap's port includes an inaccessible pipe junction

In `Whole`, the trap's `Face` is `{0, 1}`, and vertex `1` is the junction between trap and valve inside the pipework. `Critic.Drain.drain_accessible_conceals_trap` fixes the house and lets the experimenter use only sewer `0`, room `2` and outdoors `3`. With a closing valve, seated plug and outdoor vent, a **dry** and a **wet** trap then have identical walks of every length to every accessible vertex, from any start. Their port behaviours nonetheless differ (`¬ BoolEq (Trav (trap dry)) (Trav (trap wet))`).

`Whole.trap_substitution` is correct. But the claim attached to it ("the trap's interior route length is concealed from every unbounded exterior question, though not from bounded ones") only holds when the experimenter can stand at vertex `1`.

**Repair.** Add an explicit access predicate `Acc` and state every full-abstraction result relative to `(context class, Acc)`.

### 4. [hidden premise] Static, existential passage semantics

`WRel` is a fixed relation and `WSteps` an existential walk. Traversal does not change the part (gas never displaces trap water, and a valve never responds to pressure). Weights add, and passages never interfere or compete. The answer is "a route exists", not a flow or a concentration. Under these semantics, "port behaviour" is a relation-algebraic closure. Full abstraction for such a closure is classical (a Kleene-algebra or tropical-semiring path closure, interface-compositional as in open graphs and the compositional semantics of open networks). That explains why the proofs are short.

The physically interesting cases are excluded by the carrier, not by an obstruction: traversal that alters the part, parts with memory, and response to inputs (A08's `Sys`). These include a trap drained by siphonage and a check valve whose state depends on direction of flow.

**Repair.** State "stateless passage" as the scope in the `Passage`/`Interfaces` headers. Treat stateful parts as the open case. Their port behaviour is a transducer or behaviour (see Finding 13), not a relation.

### 5. [confirmed] `plug`, `plug_congr`, `plug_two`

`plug_two` asks that neither part's interior meets the other part's interior or interface. Interfaces may overlap, and context passages may touch interface vertices; `CtxOf` constrains only the interior. These hypotheses are honest and not unduly strong. Shared interface vertices are handled correctly because `Trav` is face-to-face and the walk is re-entered through context steps.

The real strength sits in `PartOf`/`CtxOf`, which together form a *sealed* decomposition: no context passage enters the interior. That is exactly what the bypass in Finding 2 respects and what a leak would violate. The weighted generalisation `wsteps_iff_summary`, the unit specialisation checked against N-r2's own `steps_iff_summary`, and `sealed_dual` are correct and genuinely reuse N-r2. The iteration argument (weighted output makes the theorem composable) is a real improvement over N-r2's unit-step statement.

### 6. [overclaim] "Present sufficiency is not future sufficiency": the trap example says more and less than claimed

`Interfaces.Trap.same_exterior_now_different_future` is correct. Two parts of the docstring are not:

* **"The future consumer requires the threshold class `depth ≥ 2`."** This is a horizon-one artefact (`two_three_one_step` is restricted to `w.length ≤ 1`). `Critic.TrapTime.trap_fut_iff` proves `Fut evaporate passes univ d d' ↔ d = d'`: the full future quotient is the exact depth, and `two_three_separated` follows.
* **"Which no present exterior experiment can supply."** True for one instant. But the same `trap_fut_iff` shows that *repeated* exterior observation under the declared loss law recovers the depth exactly. Concealment is a single-time statement; time and waiting are an experiment.

**Repair.** State the horizon. Add the observability-over-time corollary, since it is the bridge to A06/A10 that the junction needs.

---

## B. Whole

### 7. [overclaim] "A05 *stipulated* its whole criterion"

A05's `Redundant.lean` defines `isolates org x := org.all (fun r => r.any (fun p => !passes p x))`. That is a cut-set criterion over an enumerated route list with independently stated local passage meanings, and the A05 review already says so (line 9: "Local passage meanings, routes … are supplied explicitly"). `Critic.Drain.isolates_iff_cutset` proves that `Whole.Isolates` coincides with that A05-style criterion on the four parts. The formula `(trapSealed ∨ valveCloses) ∧ plugSeated` was a *theorem* in A05 as well.

What `Whole` actually adds is real but narrower. Routes are *computed* by graph reachability rather than listed, so a forgotten route or a cyclic connection cannot silently drop out.

What is still stipulated:

* the directed edge set, including the unconditional `0 → 7` and the Boolean `outdoor` switch;
* the one-way directionality;
* each part's passage meaning (trap passes iff dry; the A05 vent's own `clear` mode is dropped);
* that reachability rather than flow is the whole condition;
* coverage, which `Whole` does not touch at all, even though the A05 review's required correction concerns it.

**Repair.** Say "derives the route list from an organization graph", not "derives rather than stipulates". Cite the A05 coverage correction as untouched.

### 8. [confirmed] `not_partwise`, `isolation_leaves_trap_open`, `stuck_valve_settles_trap`, `correlated_vs_marginals`

These are correct and correctly scoped ("no irreducibility verdict follows"). `correlated_vs_marginals` is a useful re-statement of N-r2's `pair_field_strict` with a derived whole condition. Note that `Correlated` is supplied, as the docstring honestly marks ("say both were installed by the same faulty procedure"); nothing derives it.

---

## C. Retention and State

### 9. [confirmed, modest] `a09_fut_eq_iff_a10_fut`, `futMap_eq_iff`, `refines_futMap`

These are correct. The bridge is the analytic identification already given in the A09 review (lines 142ff.), now as a Lean theorem: `runU = runOps` up to argument order, plus funext. That is worth having but is not a discovery. `refines_futMap` is a clean Nerode statement in Book I's `Resolves`.

### 10. [confirmed / overclaim] `fut_union_iff` and `Mixed`

`fut_union_iff` is right but is the gfp characterisation the A10 review already derived analytically (A10 review line 46: `Fut` is the greatest post-fixed point, and `le_fut`). The criterion says the meet is itself a post-fixed point. It is exact and therefore close to definitional; it gives no handle on *when* the meet is preserved. The informative statement is the cross-preservation condition (`fut_union_of_cross`). Better still would be a commutation or independence condition on the operation monoid, for example: Ω₁ operations commute with Ω₂ operations and each preserves the other's observation kernel ⇒ joint sufficiency. That has not been proved.

`Mixed` labels `true` "physical" and `false` "inquiry" only in prose. Both act on the same carrier, so the example cannot distinguish physical change from a change of information state.

**Repair.** Either drop the labels or model inquiry as acting on a separate information component. A product `S × I` with physical ops acting on `S` and observation ops refining `I` is the natural test.

### 11. [hidden premise / proved] Retention assumes deterministic total operations; Formation assumes relational ones

`Fut` needs `act : S → Op → S`; `Formation`/A08 `Sys` uses `step : S → X → S → Prop`. Nothing in the synthesis connects them. The A10 review already flags this (line 48). With nondeterministic operations, the "canonical retained record" depends on a semantic choice, as `Critic.Branch` shows:

* `may_equiv`: in the classical `a(b+c)` versus `ab+ac` pair, lifted deterministically to information states, the two are `Fut`-equivalent for the may-question.
* `must_separates`: a must-question ("is `b` enabled in every possibility?") separates them after `a`.

Linear-time, failures and bisimulation retention differ, and "state = the coarsest sufficient quotient" is not unique until that choice is made.

**Repair.** State `Retention` as the deterministic (or determinised) case. Add the relational case as an explicit open junction with Formation.

### 12. [confirmed / overclaim] `State.parity_not_coordinate`, `reset_refines`, `reset_full`

These are correct and pedagogically good. That a quotient need not be a sub-tuple is elementary, and "the pair is not coarsest" is immediate. "Neither reduces to the other" is argued only by these examples. A07's attributed carrier also supplies *identity across recutting and withdrawal*, which no quotient of a fixed carrier records. That is the real loss (Finding 13).

---

## D. Formation

### 13. [hidden premise / proved] The quantifier analysis omits `∃x ∀s'`, controller input against nature's response

`Formation` compares A08's admitted-successor formation with A10's enabled-edge formation. It records `AInv` (`∀x∀s'`) against `Viab` (`∃x∃s'`), and A08's `Inv` (`∀x∃s'`). It leaves out the pattern that matters most for "an intervention I choose, a response the world chooses". `Critic.RViab` defines it, and `rviab_sub_viab` proves `RViab ⊆ Viab`. `Critic.Square.quantifier_square` shows:

* `U` (one input; nature may answer inadmissibly): `true ∈ Viab`, `true ∈ Inv`, but `true ∉ RViab`.
* `W` (one dead-end input, one safe input): `true ∈ RViab` but `true ∉ Inv`.

So robust viability is strictly inside viability and incomparable with A08's `Inv`. A08's `formedAt` and A10's `formed` are both existential in the response (`∃ s'`). Neither expresses "formed whatever nature does".

`a08_eq_a10_iff`, `formed_field_eq_iff` and `a10_from_question` are correct. The question-relative coverage generalisation is a genuine and useful refinement of A10's `formed_conservative_iff`.

**Repair.** Present the four-way quantifier square (input ∃/∀ × response ∃/∀), with liveness as a separate guard. Say which consumer needs which.

---

## E. Architecture

### 14. [rival] What "state = consumer-relative quotient" loses

The proposed organisation has three parts:

* (a) a weighted excursion/substitution theorem in Book II;
* (b) class-relative retention in Book I;
* (c) state as the coarsest sufficient quotient for a declared consumer class.

The strongest rivals, and what (c) loses against each:

1. **Attributed carrier (A07).** A quotient forgets *which* degree of freedom carries a distinction. Under recutting, withdrawal or replacement, the class changes and the quotient must be recomputed from a finer carrier the architecture has to keep anyway. (c) is downstream of a carrier; it cannot be the primitive. The A07 review's chain/triangle example (same grouping, different response to link deletion) is exactly a quotient failing under a changed operation class.
2. **Behaviour/coalgebra.** For stateful parts (Finding 4) and nondeterminism (Finding 11), the canonical "state" is the final-coalgebra or bisimulation class. That *is* a consumer-relative quotient, but the consumer class is fixed by the functor (the type of observation and branching). `Retention` currently fixes the trivial functor (deterministic, one observation). Adopting the coalgebraic view would make the choice of semantics explicit instead of hidden in `act`.
3. **Relational/correlated presentation.** Correlation is supplied by hand in `Whole.Correlated`. A relational state, a joint admissible set of local conditions, keeps correlations that no product of part-quotients does (`correlated_vs_marginals`). A quotient per part, composed by `plug`, cannot represent the correlated family; only a quotient of the *joint* carrier can.

**Does "routes" build the answer into the observation?** Partly. The whole condition (`Isolates`) and the exterior observations (`RouteW`/`Reach`) are the same kind of object: existence of a walk. So concealment theorems compare routes with routes, and any hidden condition that does not affect passage (trap depth among wet traps) is invisible by construction, not by discovery. That is acceptable only if it is stated. The non-route content the commission asks for (tolerances, stored capacity, response under intervention) needs a carrier the passage relation is *computed from*, which is the A08/A07 direction.

### 15. Recommended changes

1. Relativise full abstraction to `(context class, endpoint access)`. Adopt `restricted_bounded_full_abstraction` as the general form and the current theorems as the free/bench case.
2. Replace "derives rather than stipulates" with "computes the route list from an organization graph". Keep A05's coverage correction visible.
3. Fix the trap docstring: state the horizon, and add `trap_fut_iff` (recovery by waiting).
4. Scope `Retention` to deterministic operations. Pose the relational/branching case and the physical-against-inquiry product carrier as the next junctions.
5. Add the `∃x∀s'` pattern to `Formation`.
6. Present (c) as a derived notion over an attributed carrier, not as the organizing primitive. The evidence above (recutting, correlation, nondeterminism) all requires a finer carrier that the quotient is computed from.

---

## Critic.lean declarations (all compile)

`dominateW`, `RelMinLe`, `Extends`, `restricted_sound_dir`, `restricted_bounded_full_abstraction`, `empty_ctx_suffices`; `Bypass.{bypass_ctx, bypass_pos, disjoint, long_part, none_part, face_walk, relMin_any, src_long, tgt_long, src_none, tgt_none, bypass_conceals_passage}`; `Drain.{wet_sub, dead_closed, dry_sub, dead_steps, dry_to_wet, drain_accessible_conceals_trap, isolates_iff_cutset}`; `TrapTime.{run_evap, trap_fut_iff, two_three_separated}`; `Branch.{may_equiv, must_separates}`; `RViabDomain`, `RViab`, `rviab_sub_viab`; `Square.{U_viab, U_inv, U_not_rviab, W_rviab, W_not_inv, quantifier_square}`.

Compile with: `/home/claude/tools/lc.sh B3-A11/synthesis/critic/Critic.lean COMMISSIONS/B3-A11/synthesis/critic/Critic.lean`.
