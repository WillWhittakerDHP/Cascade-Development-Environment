# B3-A13 · Subject, organization and grounds — a first return

> Carried forward verbatim by RR-15 (10 December 2026) from `research/b3-a13-investigation` @ `bbd3e1b0830878eb378da4943269f5b9a61d593d`, so that branch can be retired. All four modules re-elaborate byte-identically on Cascade 1.0.1 (build 1.0.1+lean4.36.0); see [../VERIFICATION.md](../VERIFICATION.md). RR-15 added [`Bridge.lean`](Bridge.lean), which proves the critic's sharpened theorems on these modules' own definitions. The account below is the historical return; the current account lives in CascadeResearch.

[Commission](../README.md) · [Verification](../VERIFICATION.md) · [Independent critique](../critic/CRITIC.md)

Provisional Phase A work on N-r2. Nothing here is adopted. No conclusion is accepted, because no case-bank draws were made (see [What was not done](#what-was-not-done)). An independent critic reviewed the Lean and the interpretation. Its findings are folded into this account, and its probe adds the sharpest theorems.

## The idea in one picture

The commission asks three things:

- what belongs to the subject's condition, what to its organization, and what to the grounds on which inquiry attributes a condition;
- how revising accepted descriptions differs from a change in the subject;
- what a description adequate for present questions loses.

This return treats subject, organization and grounds as **different components, each acted on by a different kind of operation**. It then asks what a present attribution keeps of each.

```
   subject      — what the subject's history can be (a supplied law over conditions)
   organization — the questions or roles through which the bearer is read (views, occupancy)
   grounds      — the descriptions inquiry currently accepts (dated constraints)

          change of the subject   →  acts on the history
          change of organization  →  acts on the views / occupancy
          revision of grounds     →  acts on the accepted constraints

   present attribution  =  hide the past  ∘  read through the organization  ∘  (law ∩ grounds)
```

Each module exhibits one way this projection conflates two components, together with an ordinary later operation that separates them again. The critique showed that most individual statements are small, and several are definitional. The value lies in the exact conditions under which each conflation occurs. Several of those conditions are the critic's sharpened theorems.

## What became clearer

### 1. Admission and change differ only through the law; the hard case is correction

`Change.lean` writes two operations:

- `revise A φ = A ∩ φ` — the grounds now also include `φ`;
- `update τ A φ = post τ A ∩ φ` — the subject changed under a supplied law `τ`.

The second is Katsuno and Mendelzon's (1991) *update*. The first, as the critique points out, is AGM *expansion*: the case of revision in which the new ground is consistent with what is held. Both operations are pointwise, and they coincide for every attribution exactly when the law admits no change (`update_eq_revise_iff`). **Within admission, "the subject changed" and "we learned more" differ only by the law.**

The book-and-magazine example shows how much the law can carry. Inquiry holds "exactly one of book and magazine is on the table", then accepts "the book is on the table":

- Read as revision, the magazine is absent (`Table.revise_eq`).
- Read as a change in which only the book may move, the magazine is open (`Table.update_eq`).

The inference about the unmentioned part comes from the correlation inside each possible condition (book ≠ magazine), together with a law that moves conditions under update and leaves them in place under revision.

Present attributions rarely decide between the two readings:

- A narrowing is explicable as revision iff `B ⊆ A`, and as change iff `B ⊆ post τ A` (`revision_explains_iff`, `change_explains_iff`).
- Under any reflexive law, change explains every narrowing that revision explains (critique `change_explains_of_revision`).

So "the subject changed" is never refuted by present attributions alone. The choice must be supplied: by a dated ground, by a second index (A10's bitemporal entries), or by a plausibility ordering over runs.

That last option is Friedman and Halpern's (1999) general account, in which revision and update are both conditioning over runs. Their account is the direct precedent for this return's `update_eq_present`.

Katsuno and Mendelzon's distinction proper arises only when the new ground is **inconsistent** with what is held. Revision then selects the closest conditions to the attribution as a whole, which is not pointwise (critique `reviseFB_not_pointwise`). This is also where correction lives. The commission's "revision of accepted descriptions" includes correction, and that case is not modelled here.

### 2. Dating grounds turns change into conditioning on a history

Lift to two-time histories `(before, after)`:

- the law becomes a set of histories;
- a ground becomes a constraint dated at one time;
- the present attribution is the projection that hides `before`.

Then update is conditioning on dated grounds, followed by hiding the past (`update_eq_present`). Consistent dated admissions are intersections and commute (`dated_past_then_present`). An undated ground is ambiguous about its valid time: "the book is on the table" read as about the earlier condition and read as about the later one give different results (`Table.undated_order`). That is not order-dependence of one ground. It is two different dated claims.

Conflicting dated grounds about one earlier time remain order-dependent under a recency policy (critique `dated_conflict_order_dependent`). That is A10's "we were wrong", and dating alone does not dissolve it.

The present projection can forget what a later revision of the past needs (`Table.present_forgets_past`). The exact form, with the law fixed, is the critique's `present_sufficient_iff`: **the present determines the effect of every later ground about the past exactly when the law is backward-deterministic** (no two earlier conditions lead to the same later one). This is the possibilistic reconstructibility condition. It connects to A10's retention theory, in which "revise the past" is one more consumer whose coarsest sufficient summary is the present only under reversibility. It concerns the subject's valid time. A10's `AsOf.present_forgets_past_answer` concerns inquiry stages, which is a different phenomenon. A10's `Transfer.latestOnly_not_sufficient` is the closer precedent.

### 3. Repaired or replaced: an operational extension of Book II's place/placement/value split

A12 fixed its constituents. `Replacement.lean` lets roles `R` be filled by identified constituents `K`, with:

- occupancy `o : R → K`;
- constituent conditions `c : K → V`;
- role-level observation `c ∘ o`.

A failed pump that is repaired and one replaced by a working spare give the same role-level observations, failed and then working (`Pump.same_role_history`). Reinstalling or breaking the original pump separates them (`Pump.reinstall_separates`, `Pump.role_state_insufficient`). A constituent change shows at role level exactly where it is installed with a different condition (`repair_invisible_iff`).

The critique places this correctly. N-r2's `Cascade.Reorganization` already separates three things:

- places;
- the placement of bearers at places (μ);
- values belonging to bearers.

It also proves that place descriptions follow a replacement while anchored descriptions stay. A10's socket/body and Theseus results cover the record side. What this module adds is the **operation sequence**, which Book II explicitly leaves out.

The critic sharpened the module's conclusion in both directions:

- **Under repair and installation together**, one step of role observation separates any two distinct configurations. The full (occupancy, conditions) configuration is therefore the coarsest sufficient summary: the Nerode state (critique `one_step_separates`).
- **Under repairs alone**, a spare on the shelf is invisible, and occupancy plus the conditions of *installed* constituents suffices (`shelf_invisible_under_repairs`).

So which attachment is needed is fixed by the operation class, now as a theorem rather than a remark.

Three qualifications matter:

- **Observation is not the bearer's state.** `roleState` is an observation of roles. Whether a shelf spare belongs to the bearer is a supplied mereological choice.
- **Commutation depends on how operations are addressed.** Repair and installation commute because repair names a constituent. Repair addressed to a role, as work orders usually record it ("repaired the pump"), does not commute with installation (critique `repairRole_install_not_comm`). This is a Book I question of description and reference, not a property of "condition versus organization".
- **The occupancy is cruder than Book II's μ.** It is total and does not evict, so one pump can fill two roles. "Relational attachment" is not yet earned: the configuration is a product, not the dependent construction A12 named.

### 4. Separation is isolation — and "whole-level" there is about the attribution

`Views.lean` treats an organization as a **view**, any map from conditions to a local vocabulary. The organization-level attribution of `G` is then a family of N-r2 answer fields, `Field G (v i)`.

The exact criterion is local. The views determine every admissible attribution iff each admissible condition is **isolated** by some view: some view's fibre through it contains no other admissible condition (`separates_iff_isolating`). This extends N-r2's `Field.eq_iff_forall`, which uses every question, to a declared family of questions. A12's whole-organization theorem is the coordinate case (`Flat.res_isolates_iff`, `Flat.isolates_iff_whole`).

The first draft read this as showing that no whole-level organization is needed. The critique corrected that reading, and the correction is one of the main things this return learned.

- **The whole is relocated, not removed.** On a free product, an isolating view cannot factor through any proper part (`Flat.factors_not_isolating`), so it must read every constituent at the condition it isolates. Intended-condition readings, "is the subject in condition `k`?", separate everything (`intended_separate`) because each one is a whole-level question. The relocation is expensive: separation needs at least `|S|` local values in total (critique `isolating_card`), so at least 2^(n−1) Boolean readings for `n` free Boolean constituents.
- **What proper views miss is a correlation among possibilities.** It is not a fact about a known condition. On a free product, a known complete condition is fixed by its coordinates. Organizations fail to separate `{00, 11}` from `{01, 10}`, and both are inquiry-side possibility sets. A12's and A13's separation results therefore concern what an attribution can express. They **do not show that a bearer has whole-level state**. Point separation (joint injectivity: telling known conditions apart) and set separation (isolation: telling attributions apart) need different names, and the commission's question about the bearer attaches to the first.
- **Laws trade gluing for separation.** A law coupling two constituents lets a single constituent separate every admitted attribution (`Coupled.separates`). The same law breaks A12's two-organization gluing: "0 is true" and "1 is false" agree on the empty overlap, yet nothing realises them (critique `coupled_no_glue`).

Bare views also lose overlaps. With an overlap declared as a common coarsening, **two views glue every compatible pair exactly when their square is a weak pullback** (critique `glue_two_iff`). That makes A12's `glue_two` (free product) and A12's `Hiding.bc_iff_weakPullback` one theorem. Two partitions of three points with only a trivial common coarsening fail to glue (`three_no_glue`).

The natural intermediate between flat subsets and bare views is a presheaf: views with declared restriction maps. The comparisons from database theory are complementary views (Bancilhon–Spyratos) and view determinacy. For views given only by their kernels, permuting kernels whose meet is equality say exactly when the view account reduces to A12's flat one.

## The common pattern

| Conflated | Present summary | What separates them | Exact condition |
| --- | --- | --- | --- |
| change of subject vs admission of grounds | present attribution | a dated ground about the past | present suffices iff the law is backward-deterministic |
| repair vs replacement | role-level observation | reinstalling or breaking the removed constituent | under {repair, install} the full configuration is the Nerode state |
| correlated vs uncorrelated attributions | organization-level fields | a question isolating each condition | separation iff isolation |

This agrees with A10: state needs its consumer named. This return adds a proposal that the operation classes divide by the component they act on: the subject's history, its organization, or the accepted grounds. Each loss in the table is a conflation of two components.

A provisional architecture follows. A state attribution would be a triple: a history attribution under a supplied law, an organization, and dated accepted grounds. The present attribution would be a derived view of that triple. The critique's results temper the proposal in three ways:

- **Separating the components does not make operations commute.** Commutation depends on how operations are addressed (role-addressed repair).
- **Admission and correction are different operations on grounds.** Only admission is built here.
- **What counts as an organization is still supplied.** Bare views are too weak to glue.

A11's carrier-plus-views architecture, A12's organization-indexed family and A10's operational `Fut` account remain live rivals. The triple says which component each of their losses comes from. It does not replace them.

## Assumptions that do real work

- **Possibility sets and admission.** Revision is intersection. Inconsistent grounds, plausibility orders and correction are outside the Lean.
- **A supplied law.** `τ` is given. Its acquisition and revision are not modelled.
- **Two times.** Longer histories and unanchored clocks are not built.
- **Views are arbitrary maps without declared overlaps.** This is too weak for gluing and silent about Book II's organizational atoms.
- **Fixed roles and constituents.** The occupancy is total. No constituent is created, merged or split.

## Questions this opens

- **What makes a view an organization?** The natural candidate is a presheaf on declared organizations with restriction maps, and the comparison is with Book II's `Org` atoms (constituent, member, component, reach). When do its kernels permute, so that it behaves like A12's flat subsets?
- **Point separation versus set separation.** The commission's question whether a bearer has whole-level state concerns telling known conditions apart. A12 and A13 proved results about telling attributions apart. A question about whole-level state of the bearer needs a construction in which a complete condition is *not* determined by its constituents' conditions. Ports, interfaces and Book II's relations are the candidates.
- **Change or error under a law.** The real test of the revision/update distinction is a conflict about an earlier time *together with* a law: is change or error the better explanation, under a stated plausibility over runs (Friedman–Halpern, Darwiche–Pearl, Hunter–Delgrande)? Does the minimal-change choice coincide with A12's diagnoses?
- **Role-addressed operations.** Inspection and work records usually address roles. Which operation algebra do role-addressed and constituent-addressed descriptions generate, and what must a record keep to translate between them?
- **A dependent presentation** of states over changing organizations remains the relational rival. This return builds only a two-sorted product.

## Lean

| Module | Content |
| --- | --- |
| [`state/Change.lean`](Change.lean) | Admission vs update; update as conditioning on dated histories; book and magazine |
| [`state/Views.lean`](Views.lean) | Organizations as views; separation ⇔ isolation; flat case recovering A12; intended readings; coupled law; gluing via the canonical candidate |
| [`state/Replacement.lean`](Replacement.lean) | Occupancy and constituent conditions; repair vs install; the pump |
| [`critic/CriticProbe.lean`](../critic/CriticProbe.lean) | `present_sufficient_iff`, `isolating_card`, `glue_two_iff`, `coupled_no_glue`, `one_step_separates`, `shelf_invisible_under_repairs`, `repairRole_install_not_comm` and others |
| [`state/Bridge.lean`](Bridge.lean) (RR-15) | The probe's main theorems proved on the modules' own definitions |

All four original modules elaborated against locked N-r2 (historical) and re-elaborate on Cascade 1.0.1. `Views.lean` imports `Cascade.Answer.Field`. The others use Mathlib only. The probe restates the definitions it needs rather than importing the modules.

## What was not done

**No case-bank draws were made**, by the investigator or by the critic. Inspection records that distinguish "repaired" from "replaced" against a role, and reports later corrected about an earlier condition, are the natural first families to draw. Until draws and their review have occurred, the conclusions above remain unaccepted under the shared resolution rule.

The historical branch also carried the A12 return's Lean (`COMMISSIONS/B3-A12/attachment/{Attachment,Hiding,Modes}.lean`), byte-identical to A12's own commit `63fcec7a`; it is not part of A13.
