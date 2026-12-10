# B3-A13 · Independent critique of `state/Change.lean`, `state/Views.lean`, `state/Replacement.lean`

> Carried forward verbatim by RR-15 (10 December 2026) from `research/b3-a13-investigation` @ `bbd3e1b0830878eb378da4943269f5b9a61d593d`, so that branch can be retired. The probe it describes re-elaborates unchanged on Cascade 1.0.1 (build 1.0.1+lean4.36.0); its main theorems are also proved on the modules' own definitions in `state/Bridge.lean`.

Provisional Phase A review. Nothing here is adopted. Probe: [`CriticProbe.lean`](CriticProbe.lean).

## What I checked

I read the commission, the A12 attachment return, A10's `Bitemporal.lean` and its README, the four register records named in the brief, and the three new modules. I also read N-r2's `Cascade.Answer.Field` and `Cascade.Reorganization`. All three modules elaborate against locked N-r2 (foundation `0c26a80f…`, Lean 4.35.0) with no errors and no `sorry`. The probe elaborates in the same way. Each of its main theorems depends only on `propext`, `Classical.choice` and `Quot.sound`; `#print axioms` output is at the end of the file. The probe restates the few definitions it needs with bodies identical to the modules, so it does not import them. I made no case-bank draws. That leaves every interpretive conclusion below provisional under the shared resolution rule.

## Summary

The proofs are correct. Most statements are small, and several are definitional. Each module makes one move that is worth keeping:

- **Change** brings in the Katsuno–Mendelzon example and the post-image form of update.
- **Views** gives a clean criterion for separation ("separation is isolation").
- **Replacement** shows that a role-level summary does not survive role and constituent operations.

The docstrings claim more than the mathematics supports in five places:

1. In `Change`, revision as defined is pointwise too. Revision differs from update here only through the law.
2. The claim that order-dependence is "an artefact of undated grounds" holds only because every ground is an intersection. Conflicting dated grounds remain order-dependent.
3. `Views` does not remove the whole-level organization. Every isolating view of a free product must read every constituent, and isolation has an exponential cost.
4. Generalizing organizations to arbitrary views breaks A12's two-organization gluing. The module's own `Coupled` law breaks it.
5. `Replacement` re-derives Book II's blob/μ/bearer separation (`Cascade.Reorganization`) without citing it. It also calls the role-level observation "the bearer's state".

The probe sharpens each module into an exact statement:

- `present_sufficient_iff`: the present suffices for later revision of the past exactly for backward-deterministic laws.
- `glue_two_iff`: two-view gluing is the weak-pullback condition, which ties A12's `glue_two` to A12's own Beck–Chevalley result.
- `isolating_card`: separation needs at least |S| local values in total.
- `one_step_separates`: under repair and install, the full configuration is the Nerode state.
- `shelf_invisible_under_repairs`: under repairs alone, it is not.

---

## Change.lean

### C1. Which statements carry content

| Declaration | Standing |
|---|---|
| `revise_sub`, `revise_eq_update_id` | Definitional. |
| `revision_explains_iff`, `change_explains_iff` | Witnessed by φ := B. Both say that an explanation exists, with the new attribution itself as the "description". |
| `update_union` | Image distributes over union. |
| `update_eq_present` | A post-image is a projection of a relational composite. This is A10's `Runs.present_field_eq_post` in two-time form. |
| `dated_past_then_present` | Intersections commute (`tauto`). It is A10's `evidence_never_reopens` phenomenon in another dress. |
| `update_eq_revise_iff` | The one small general theorem. |
| `Table.*` | Correct computations on Winslett's book/magazine example, which Katsuno–Mendelzon (1991) also use. |

### C2. "Update is pointwise, revision is not needed to be" is false for the module's own `revise`

`revise A φ = A ∩ φ` satisfies U8 exactly as update does (`CriticProbe.revise_union`). The docstring says revision "uses correlations across the possibilities in A". It does not. Each possibility is kept or discarded on its own.

In the magazine example, the inference comes from two facts:

- a correlation **inside** each possible condition (book ≠ magazine);
- a law, `onlyBook`, that moves conditions under update and leaves them in place under revision.

What the module defines is AGM **expansion**. That is the special case of KM revision where the new ground is consistent with the old attribution (KM's R2). In that case revision and update differ only by the law, which is exactly what `update_eq_revise_iff` says.

The KM distinction proper appears when the ground is inconsistent with A. Revision then selects the φ-worlds closest to A **as a whole**, while update selects them world by world. A revision with any fallback for that case is not pointwise (`CriticProbe.reviseFB_not_pointwise`).

**Repair.** Present the module as "expansion = update under the identity law". Add a revision operator with a faithful ordering or fallback if KM's distinction itself is wanted.

### C3. The "undated order-dependence" claim is misdescribed and does not generalize

`Table.undated_order` compares two things:

- revising with `bookOn` and then updating with ⊤;
- updating with `bookOn`.

These are not one ground applied in two orders. They are two different dated claims: "the book was on the table" and "the book is on the table". The arrival time silently supplied the date. So the result shows that an undated ground is ambiguous about its valid time. It does not show that revision is order-dependent.

The positive claim, "order-dependence of present-state revision is an artefact of undated grounds", holds only because every dated ground is an intersection, and intersections commute whatever their dates.

When two dated grounds about the **same** earlier time conflict, intersection gives ∅ in either order. That outcome commutes, but it tells inquiry nothing. Any revision that must accept the latest ground (A10's recency policy) is then order-dependent, dates notwithstanding (`CriticProbe.dated_conflict_order_dependent`). This is precisely the "we were wrong" case of A10's `Bitemporal`.

So the module's revision is *admission*. It cannot express correction, and the commission's "revision of accepted descriptions" includes correction. A10 already separated these: admission never reopens, while correction can and needs a second index.

**Repair.** Restate the claim as "consistent dated admissions commute". Name conflict resolution as the remaining source of order-dependence, connecting it to A10's `conflict_only_in_wrong` and to iterated revision (Darwiche–Pearl).

### C4. `present_forgets_past` is not A10's `present_forgets_past_answer`, but it has a closer precedent, and an exact form

A10's `AsOf.present_forgets_past_answer` concerns *transaction time*: after a rebase, the present family no longer gives an earlier inquiry stage's answer. A13's lemma concerns *valid time*: two history attributions with one present projection respond differently to a later ground about the earlier condition. They are different phenomena. A13's is closer to A10's `Transfer.latestOnly_not_sufficient` (a latest-only summary loses what an earlier record referred to) and to `Runs.Merge.present_settled_beginning_open`.

Two further issues:

- **It is a single instance.** It shows that a projection is not injective.
- **The rival uses a different law.** `H₂` is built with the identity law and `H₁` with `onlyBook`, so the comparison mixes "the present forgets the past" with "the law is unknown".

The exact statement, with the law held fixed, is `CriticProbe.present_sufficient_iff`. Over history attributions admitted by a law τ, the present projection determines the present effect of **every** ground about the earlier time exactly when τ is **backward-deterministic**, meaning no two earlier conditions lead to one later condition. `onlyBook` is not backward-deterministic (`onlyBook_not_backward`), and that is all `Table.present_forgets_past` exhibits.

This links the module to A10's retention theory, in which `Fut` is the coarsest sufficient summary: the present is a sufficient summary for the consumer "revise the past" exactly under reversibility. That is the classical reconstructibility condition (Kalman).

### C5. Revision and change cannot be distinguished from present attributions, so the module needs to say what can

Under any reflexive law, change explains every narrowing that revision explains (`CriticProbe.change_explains_of_revision`). The hypothesis "the subject changed" is therefore never refuted by present attributions alone. `both_explain` and `only_change_explains` are instances of this asymmetry.

The module stops at "underdetermine". The stronger and more useful conclusion is that the choice is supplied by one of three things:

- a dated ground;
- a second index, as in A10;
- a plausibility ordering over runs.

The last is Friedman and Halpern's account (*Modeling belief in dynamic systems II: revision and update*, JAIR 1999). There, revision and update are both conditioning on a plausibility measure over runs, and they differ only in which runs are plausible. That is the general form of `update_eq_present` and should be cited as the direct precedent. Hunter and Delgrande's work on iterated change under actions and observations treats exactly `present_forgets_past`, where a later observation revises beliefs about the initial state. I give these references from standing knowledge and did not re-read them this session.

---

## Views.lean

### V1. What is established

`separates_iff_isolating` is a correct and useful general criterion. A family of views (questions) determines every admissible possibility set exactly when each admissible condition has its own singleton fibre under some single view.

It generalizes N-r2's `Field.eq_iff_forall` (every question separates families) from "every question" to "these questions", and it explains `Field.fixed_question_blind`. The flat specialization `Flat.isolates_iff_whole` correctly recovers A12's `separates_all_iff`.

Three of the module's results are essentially definitional:

- **`intended_separate`.** The family of indicator questions "is it in condition k?" has `true ∈ Field G (· = k)` iff `k ∈ G`, so its profile is G written out pointwise. Its proof is one line.
- **`Coupled.separates`.** The law makes the projection injective on S.
- **`realizable_iff_canon`.** Restated from A12, with the same trivial proof.

### V2. The whole-level organization is relocated, not removed

The docstring's final paragraph says the content is relocated, and that is right. The headline, "No single view needs to be injective, and no view need be 'the whole'", invites the stronger reading, which the mathematics does not support. Three facts make the relocation precise.

**Isolating views read every constituent.** On a free product, a view that isolates a condition cannot factor through any proper part. This is the module's own `Flat.factors_not_isolating`. So every separating family must contain, for each condition, a view that depends on every constituent at that condition. The "whole" survives as a dependence property of views rather than as a member of the cover. Indicator readings are such views, so in A12's setting, "is the bearer in condition k" is a whole-level question.

**Isolation is exponentially expensive.** Isolation induces an injection from S into the disjoint union of the local vocabularies (`CriticProbe.isolating_injects`). A separating family therefore needs at least |S| local values in total (`isolating_card`). Boolean readings must number at least |S|/2, which is 2^(n−1) for n free Boolean constituents. Merely identifying a *known* condition takes only n coordinates. One whole view, the identity, separates at once. "Intended-condition readings separate everything" is true, but at an exponential cost, and only because the family collectively *is* the whole view.

**What is "whole-level" here belongs to the attribution, not the subject.** On a free product, a known complete condition is determined by its coordinates, and there is no whole-level fact about the condition. What proper views miss is a correlation between possibilities in an uncertain attribution: whether we hold {00, 11} or {01, 10}. A12's README reads separation as "a whole-level fact over and above the constituents is precisely what no proper organization can see". Both A12 and A13 prove something about *possibility sets*, which is inquiry-side. Whether the bearer has whole-level state is a separate question that this mathematics does not reach. Point separation (joint injectivity) and set separation (isolation) should be named as different properties, with the commission's question attached to the right one.

### V3. "Any function W → L is an organization" loses what made A12's organizations organizations

A Book II organization (`Cascade.Org`, `(H, μ)`) has blobs, nesting σ, partitions π, edges E, and bearers placed at atomic blobs by μ. A12 already flattened this to subsets. A13 removes even membership: a view carries no constituents, no overlap and no restriction maps.

The cost is visible in the module. Its gluing section (`realizable_iff_canon`) contains no compatibility notion, because without overlaps there is nothing to agree on. Its general result is only the trivial "the greatest candidate realizes iff anything does".

The generalization also changes the mathematics, not just the words. Give two views an overlap as a common coarsening, `f₁ ∘ v₁ = f₂ ∘ v₂`. Then **every compatible pair of local attributions glues exactly when the square is a weak pullback** (`CriticProbe.glue_two_iff`). A12's `glue_two` is the free-product case, where restrictions always form a weak pullback. A12's `Hiding.bc_iff_weakPullback` is the same condition, so A12's gluing and Beck–Chevalley results are one theorem. For views given only by their kernels, the condition becomes permutability of the two equivalence relations, which is classical (factor congruences).

Two counterexamples follow:

- **Three conditions, two partitions.** On three conditions, the non-permuting partitions {0,1}|{2} and {0}|{1,2} have only the trivial common coarsening. Every pair of nonempty local attributions therefore "agrees on the overlap", yet "in block {2}" and "in block {0}" have no common realization (`three_no_glue`).
- **The module's own `Coupled` law.** On `S = {g | g 0 = g 1}`, the two singleton organizations have empty overlap, so A12's compatibility holds for "0 is true" and "1 is false", but no admissible condition matches them (`coupled_no_glue`). The law that makes `{0}` sufficient for separation is the same law that destroys two-organization gluing.

The section headed "Laws can make proper parts sufficient" should state this trade-off. Laws buy separation by shrinking S, and in doing so they give up the gluing that A12 obtained from the free product.

**Repair.** Treat a view-organization as a view together with declared overlaps (coarsenings or restriction maps): a presheaf on a declared poset of organizations rather than a bare family. Then state gluing and separation relative to that structure. Database view theory is the natural comparison: Bancilhon and Spyratos (1981) on complementary views, and view determinacy (Nash, Segoufin and Vianu) for the point-separation question. A criterion for when a family of views behaves like constituents is permuting kernels whose meet is equality. That would say exactly when the view account reduces to A12's flat one.

---

## Replacement.lean

### R1. What is established

| Declaration | Standing |
|---|---|
| `repair_install_comm` | Holds by `rfl`. The operations edit different fields of a structure. |
| `repair_invisible_iff` | Correct and small. |
| Pump lemmas | Evaluations. |
| `role_state_insufficient`, `reinstall_separates` | Together the real content: `roleState` is not a sufficient summary for the operation class {repair, install}. |

### R2. The split is Book II's, and the module does not say so

N-r2's `Cascade.Reorganization` already separates three things:

- **places** (blobs), corresponding to roles;
- **the placement of bearers at places** (μ), corresponding to occupancy;
- **attribute values that belong to bearers** (`fsem_withOrg`), corresponding to constituent conditions.

It also proves that a place description's reports follow the new bearer after replacement (`location_report_follows_place`), while an anchored description's reports stay with the old one (`anchored_report_stays`, `wall_stud_replaced`, `replace_no_correspondence`).

A10's transferred `Transfer` socket/body and Theseus results (`body_field_open`, `readings_differ_under_replacement`, `Planks.two_claimants`) cover the record side of the same question. `Replacement` should be presented as an operational extension of these.

Its genuinely new element is the operation sequence. Book II states that "how a change happens over time is not the subject of these books". The new element is not the separation of condition from organization.

The model is also cruder than μ. `occ : R → K` is total, so no role can be empty, and `install` does not evict. One pump can come to fill two roles (`CriticProbe.install_double_occupancy`), after which a single repair changes both. `repair_invisible_iff` quantifies over "every role occupied by k" for exactly this reason. A physical occupancy should be an injective partial assignment, or Book II's μ.

### R3. Observation and bearer state are conflated

`roleState` is introduced as "what an observer of the bearer's roles sees", and then used as "the bearer's role-level state". `repair_invisible_iff` concludes that "a constituent occupying no role can change without the bearer changing". The module calls the occupancy-plus-conditions configuration "the relational attachment", and by that configuration the bearer did change. The two readings cannot both be the bearer.

The shelf makes the problem concrete. `cond : K → V` ranges over every constituent, including uninstalled spares, so the configuration describes the system plus its inventory. Whether a spare on the shelf is part of the bearer is a supplied mereological choice, and the module does not state it.

"Same role history" is also relative to an observation that excludes constituent identity. If the observer reads which pump is installed (a tag or serial number), repaired and replaced differ at once, in the present. That is A10's `body_field_open` versus `body_field_dated`.

### R4. "Act on different components and commute" depends on the presentation

Commutation holds because repair is addressed to a **constituent**. Work orders and inspection records usually address a **role**: "repaired the pump". Role-addressed repair, `repair (occ r)`, does not commute with installation (`CriticProbe.repairRole_install_not_comm`). Which operations commute depends on how operations are identified, which is a Book I question of description and reference. It is not a property of "condition versus organization".

### R5. The "relational attachment" claim: stronger in one direction, operation-relative in the other

The module offers no theorem that the configuration is needed or optimal. It only shows that `roleState` is too coarse. The probe supplies both halves.

**Under {repair, install}.** With at least one role and at least two condition values, a single step of role observation separates any two distinct configurations (`CriticProbe.one_step_separates`). A10's future equivalence `Fut` therefore collapses to equality, and the full (occupancy, condition) configuration is the coarsest sufficient summary: the Nerode state. This supports the module's conclusion more strongly than the module does.

**Under repairs alone.** Two configurations that differ only in a shelf spare's condition agree at role level after every repair sequence (`CriticProbe.shelf_invisible_under_repairs`). So the coarsest sufficient summary is occupancy plus the conditions of *occupied* constituents.

The required attachment is fixed by the operation class, as the docstring's last sentence says. The theorems now show it.

"Relational" is still not earned. `Config` is a two-sorted product, not the dependent or Grothendieck construction that A12 named as the third candidate. The identified-constituent assumption A12 flagged is also not lifted: K is fixed, the spare already exists in K, and no constituent is created, merged or split.

---

## Rival accounts and missing tests

- **Change.** Missing are: Friedman–Halpern (plausibility over runs); KM revision with faithful orderings; Darwiche–Pearl iterated revision; Levi's identity (revision = contraction then expansion, already met in A10's critique); and A10's bitemporal indexing as the account of correction. A real test would be a conflict about an earlier time *together with* a law, asking whether change or error is the better explanation under a stated plausibility. The module's tools cannot pose that test.
- **Views.** Missing are: presheaves on a poset of organizations with restriction maps (the natural intermediate between flat subsets and bare views); view determinacy; complementary views; and factor congruences. The relationship to Book II's organizational atoms (`constituent`, `member`, `inComponent`, `reaches`) is not examined. A view generalization should say which of these atoms it can express.
- **Replacement.** Missing are: Book II's `Reorganization`; role theory (roles versus players, as in Steimann 2000); A10's socket/body and Theseus results; and replacement by a *new* constituent outside K.
- **Case draws.** None were made, by the investigator or by me. Revision against change in particular should be tested on original records. Inspection reports commonly record "replaced" versus "repaired" against a role, which is exactly the role-addressed case of R4.

## Probe contents

| Theorem | Shows |
|---|---|
| `revise_union` | The module's `revise` satisfies U8. |
| `reviseFB_not_pointwise` | A fallback revision does not. |
| `change_explains_of_revision` | Under a reflexive law, change explains every revision-explicable narrowing. |
| `dated_conflict_order_dependent` | Dated conflicting grounds remain order-dependent under recency. |
| `present_sufficient_iff` | The present determines every later revision of the past iff the law is backward-deterministic. |
| `onlyBook_not_backward` | `onlyBook` is not backward-deterministic. |
| `isolating_injects`, `isolating_card` | Separation needs at least \|S\| local values. |
| `glue_two_iff` | Two-view gluing ⇔ weak pullback. |
| `three_no_glue`, `coupled_no_glue` | Two-view gluing fails for non-permuting partitions and under the module's own law. |
| `install_double_occupancy` | `install` can place one constituent in two roles. |
| `repairRole_install_not_comm` | Role-addressed repair does not commute with installation. |
| `one_step_separates` | Under {repair, install}, the configuration is the Nerode state. |
| `shelf_invisible_under_repairs` | Under repairs alone, shelf conditions are invisible. |

Verification command, from the N-r2 `NATIVE/LEAN` directory:
`PATH=/root/.cascade/runtime-home/toolchains/lean-4.35.0-linux/bin:$PATH lake env lean <repo>/COMMISSIONS/B3-A13/critic/CriticProbe.lean`.
The run gives no errors. Deprecation warnings come from this toolchain's Mathlib (for example `if_pos` and `Set.mem_setOf_eq`) and do not affect the results.
