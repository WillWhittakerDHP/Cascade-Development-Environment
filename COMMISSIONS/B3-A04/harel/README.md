# Harel configurations as conditions of one bearer

**Phase A return for [B3-A04](../README.md), on locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md), from the `research/b3-a04-harel-state` handoff at `76358a9`.** Nothing here is adopted, and Books I–II are unchanged. Identification is fixed: every situation concerns one bearer. An [independent critique](CRITIC.md) and its disposition are at the end.

| File | Contents |
|---|---|
| [`Config.lean`](Config.lean) | the fragment, three carriers and their bijections, the failed placement, `β` on both sides, sufficiency in the use, the inquiry consequence |
| [`Generic.lean`](Generic.lean) | the value-level step defined from transition data, compared with the source step for every sibling transition and guard |
| [`Event.lean`](Event.lean) | after critique: a status with event occurrence, where a result question is not a configuration question |
| [`CriticProbe.lean`](CriticProbe.lean) | the critic's own constructions |
| [`check.py`](check.py) | finite enumeration from the hierarchy alone, independent of Lean and the Lab |

## What was found

**Yes, with stated supply.** Harel's configurations can be read as simultaneous conditions of one identified bearer. Existing Cascade mathematics then carries that reading through the guarded `β` step: N-r2's meaning, correspondence, constituency, and Book I's view, field and sufficiency theorems. Four things had to be supplied:

- the **identification of the situation**, which makes the component values conditions of *one* bearer;
- a model in which atoms mean **condition values**: the occurrence-tag model;
- the **transition data** (event, guard, target);
- the **step convention**, together with the value-level step.

The static higraph inherited in N-r2 determines the configurations. It does not determine the operation, and it does not carry the bearer.

**The decisive result is a loss, and it is exact.** The `A`-subsystem description answers every present question about `A`. It fails for the question "where would `A` be after `β`?", because `β`'s guard reads `D`. Book I's own criterion (`image_update_iff`) shows that no function of the retained `A`-image can compute the cases in which `β` fires. A view that also keeps the guard's own condition `in(G)` is sufficient. Every sufficient view must keep the distinction that `in(G)` draws on the cases where it matters.

**The inquiry consequence follows, with a correction from the critic.** Suppose only `A` has been observed (the bearer shows `C`). Then "is the bearer in `C`?" is determined, while "would it be in `B` after `β`?" remains open. Two admitted families that agree on every question about `A` have different possible-result fields. Evidence about the guard settles the result without changing any answer about `A`.

Because `β`'s step is a function of the configuration, that result question *is* a present question in disguise: on this family it is "is the bearer in `G`?". The experiment separates **what the evidence covers** (`A`) from **what the operation reads** (`D`). It does not separate present answers from result answers as such.

A result answer that no present-configuration answer gives needs status the configuration does not fix. When whether `β` occurs is part of the status, take a fully determined configuration `(C, G)`. Every question about the configuration is then determined, but the result is open (`config_determined_result_open`, `result_not_config_question`). Evidence of the event settles it, and the configuration family stays the same (`event_evidence_settles`).

### The source fragment and why it was chosen

Harel 1987, §3, Figs. 19–20, pp. 242–243. In the text:

- `Y` is the orthogonal product of `A` (states `B`, `C`) and `D` (states `E`, `F`, `G`);
- default entry is `(B, F)`;
- `α` at `(B, F)` gives `(C, G)`, moving both components (synchronization);
- `μ` at `(B, F)` gives `(B, E)`, moving `D` alone (independence);
- the `β`-transition from `C` to `B` has the condition "in G". Harel says this makes `A` depend somewhat on `D`;
- Fig. 20 is the six-state AND-free equivalent, with the condition explicit.

`β` was kept as the operation. It is the smallest case where a transition of one component reads another, which is exactly what tests subsystem sufficiency. `α` and `μ` were not needed for the question. Only the transitions named in the text are used. The figure's remaining arrows were not available here: the page images could not be fetched into the workspace, and the extracted text does not carry the arrow labels. Nothing here relies on them.

### Three carriers and the bearer

The construction keeps apart:

- **State-description nodes.** The eight blob symbols of a `Cascade.FinHigraph` presentation `Y19`. It passes N-r2's acyclicity and both orthogonal-disjointness checks.
- **Configuration values.** These come in three forms, each proved to correspond to `Cfg = AMode × DMode`, Fig. 20's six states:
  - Harel–Naamad **legal configurations**, as sets of nodes (`legal_iff`);
  - Cascade's existing **label-ordered meaning** of the root under the *tag model*, where each atomic blob means its own occurrence tag (`means_root_iff`);
  - Harel's own **1988 set-of-entries meaning** under the same model (`setMeans_root_iff`). This follows by direct reuse of N-r2's `setMeans_iff_exists_ordMeans`. Here, flattening loses nothing (`entries_injective`).
- **The bearer.** One bearer. A situation of an inquiry attributes to it one configuration (`cond : W → Cfg`); other degrees of freedom of the situation are unrestricted. `B` and `C` are alternative values of one condition of that bearer, not two bearers. Harel's `in(x)` is a predicate of the condition (`inState`). On the Cascade side it is N-r2's constituency under the tag model (`inState_iff_atomsBelow`).

**The tag model is the syntactic model, and the bearer is not in Harel's semantics.** This is the critic's point C1, and it sharpens the answer to "what must be supplied". Take the model whose domain elements are occurrences of the bearer, (situation, aspect), with `μ(x)` the occurrences in which the bearer is in `x`. It is a genuine Harel model. Its root meaning is the *free* product of the two components' occurrences, which includes a pair `(B, G)` that the bearer is in at no situation (`occ_mixed_value`). The bearer's actual conditions are the same-situation pairs (`occ_diagonal`). Harel's product supplies the space of combinable component values. That two values are simultaneous conditions of **one** bearer is supplied by identifying the situation. Under other disjoint models, a value's configuration is the atoms its entries come from, not the value itself; one atom left empty even loses `(C, G)` (`gap_loses_configs`, `dup_more_values`). The three-carrier bijection is therefore a statement about this presentation **under the tag model**.

**The placement that fails, and why it is not an impossibility.** Suppose the bearer itself, or one situation of it, is placed in `μ` of every atomic blob it is "in". That violates atomic disjointness, so it is not a Harel model at all (`sit_not_disjoint`). Moreover, in every disjoint model a root value pairs two *distinct* domain elements (`root_entries_ne`). Over a one-element domain, where the bearer can be in at most one atom, the root means nothing, both in Cascade's meaning and in Harel's (`one_element_root_empty`, `one_element_setMeans_empty`). Satisfying disjointness takes a separate element per component: either a new "bearer" for each simultaneous mode, which changes the question, or an occurrence or aspect of the one bearer, which works but needs the situation identified. The failure concerns the direct placement only.

### The operation on both sides

`β` is supplied as transition data, `Trans ⟨C, B, in(G)⟩`. Two semantic choices are named, following Harel–Naamad:

- enabledness is read on the configuration at the start of the step;
- a disabled `β` leaves the configuration unchanged.

| Side | Step | Result |
|---|---|---|
| Source | `Trans.fire` on legal configurations | preserves legality (`fire_legal`) |
| Cascade (supplied here; N-r2 has no labelled operation on meaning values) | `opT`, defined from transition data alone: read the guard by constituency, replace the source tag by the target tag in its coordinate | preserves the admissible meanings of the root (`opV_admissible`) |

**Bridge.** For *every* transition between sibling basic states, under every guard `in(g)` or none, and for every configuration, the two steps reach corresponding configurations with the same labelled outcome (`opT_fire`). This includes guards on compound nodes. A guard such as `in(D)` is read through constituency, where the critic's atomic-entry lift fails (`liftV_nonatomic_guard_wrong`). The `β` instance is `fire_commutes` / `opV_commutes` / `opV_eq_opT`. `opV` alone was a transcription for `β`, and checking it was evidence only that the transcription was right. An adverse control is recorded with the commands below: dropping the sibling hypothesis makes the statement false.

**Named choices, and when they matter.** Enabledness read at the start of the step is idle for `β` alone, because `β` does not move `D`. It becomes consequential when a `D`-transition fires in the same step. With a hypothetical `δ : G → F` (not a text-stated arrow), the start-of-step reading and a sequential reading reach different configurations (`start_vs_sequential`). Under the sequential reading, the `A`-view becomes sufficient (`viewA_sufficient_sequential`). The insufficiency result therefore holds under the named start-of-step convention. `stepβ` also presumes that `β` occurs; `Event.lean` drops that premise.

**What the static inheritance does not supply.** The 1988 higraph edge `C → B` carries no event, guard or synchronization. `β` and an unguarded variant sit on the same presentation and edge and disagree at `(C, E)` (`same_higraph_different_operation`). N-r2 already records that `E` has no element-level meaning. Here the operation had to be supplied, and only the transition data and step convention were needed.

### Sufficiency in the use

| View of the condition | Present: "in `B`?" | After `β`: "in `B`?" |
|---|---|---|
| `A`'s mode | sufficient (`viewA_sufficient_now`) | **not sufficient** (`viewA_not_sufficient_after`); no update computes the fired cases (`no_update_from_viewA`, by Book I's `image_update_iff`) |
| `A`'s mode and `in(G)` | sufficient | sufficient (`viewAG_sufficient_after`); recognizes firing (`viewAG_recognizes_fired`) |
| any view | — | if sufficient, it separates `(C, G)` from `(C, E)` and `(C, F)` (`sufficient_view_separates`) |

The repaired view is neither a renamed answer bit nor the full configuration. It separates `(B, E)` from `(B, G)`, which share the answer (`viewAG_not_answer`). It does not separate `E` from `F` (`viewAG_not_injective`). It is the information the source step itself reads, Harel–Naamad's status restricted to this step: no data, no further events, no history.

Where the family already settles the guard context, the `A`-view is sufficient again (`viewA_sufficient_given_G`). For any bearer inquiry, the after-`β` field is computed from the repaired view of the bearer's conditions (`bearer_results_field`, via Book I's `field_view`). The `A`-view fails as soon as the family realizes both `(C, G)` and `(C, E)` (`bearer_viewA_insufficient`).

### The inquiry consequence

The setting keeps configuration, admitted family and evidence distinct:

- `obsC`, "the bearer shows `C`", is **evidence**;
- `ΓA = restrict univ obsC` is the **admitted family**;
- each element of `ΓA` is a **configuration**.

| Family | "in `C`?" (present) | "in `B` after `β`?" (possible results) |
|---|---|---|
| `ΓA`: `A` observed | determined *yes* | **both** (`present_determined_result_open`) |
| `ΓA` with `in(G)` observed | determined *yes* | determined *yes* |
| `ΓA` with not-`in(G)` observed | determined *yes* | determined *no* (`guard_evidence_settles`) |

`ΓA` and its `G`-restriction have the same `A`-image and agree on every question that factors through it, but they have different result fields (`same_present_different_results`). They do not agree on every present question: "in `G`?" differs (`present_G_fields_differ`). The result field is the present field of the *image family* under the step (`results_field_is_image`, by Book I's trace law). Equivalently, it is the field of the composed present question `inB ∘ step`; on `ΓA` that question is "in `G`?" (`afterB_eq_inG_on_ΓA`). From the `A`-image alone, Book I's bounds say `β` may fire in every case or in none (`fired_bracketed`, by `survivors_between`).

| Status family (`Event.lean`) | any question about the configuration | "in `B` after the step?" |
|---|---|---|
| configuration `(C, G)`, occurrence of `β` open | determined | **both** |
| …and `β` observed to occur / not to occur | determined, same configuration family | determined *yes* / *no* |

Here the result answer is not any present-configuration answer (`result_not_config_question`). By `image_update_iff`, no update of the configuration image computes the firing statuses (`no_update_from_config`). This is the sense in which a present-state answer and an answer about the operation's possible results come apart. It happens through status beyond the configuration; the configuration itself is not deficient.

The operation tests one use of state. It does not define state by what it predicts, and nothing here bears on irreducibility. The configuration was fully meaningful before `β` was considered.

### Reuse and supply

| Directly reused from N-r2 | Supplied here |
|---|---|
| `FinHigraph`, `OrdMeans`/`ordMeaning`, `mem_ordMeaning`, `ordMeans_cases`, `means_pairs_eq_prod`, `ordMeansTup_two`, `atomsBelow` (constituency) | the tag model and its reading as condition values |
| `Correspondence.Harel.setMeans_iff_exists_ordMeans`, `toSource`, `toModel` | the legal-configuration check (Harel–Naamad rules on this presentation) |
| `Sufficiency.SuffOn`, `Recognizes`, `image_update_iff`, `lowerS`/`upperS`/`survivors_between` | the transition data, guard and step convention; the Cascade step `opT` |
| `Family.restrict`, `field_view`, `Answer.Field`, `Field.comp`, `Field.Determined` | the identification of one bearer and of the situation across components (`cond`) |

No new primitive was needed. The decisive results are applications of Book I's view, field and sufficiency theorems to an interpretation the higraph material did not previously state.

### Scope and limits

- **Fragment-specific.** The three-carrier correspondence and the step bridge are proved for this presentation, by finite decision where convenient. A general theorem relating tag-model meanings and legal configurations of arbitrary presentations is plausible but not proved. Neither is a correspondence for nested orthogonality, or for steps that exit and enter across levels.
- **Compound transitions are not covered.** That includes `α`'s synchronization, data, history, priorities and conflicting transitions. Event occurrence enters only in `Event.lean`. The 1996 status contains more than the configuration; only the part `β` reads is used. The identification of `Cfg` with Fig. 20's six states follows from the text's count and the product; Fig. 20 itself was not inspected.
- **Source access.** The 1987 text was read through an extracted copy of the article. Arrow labels other than those named in the text were not recovered. Harel–Naamad 1996 pp. 298–300 could not be fetched. Its configuration rules and the start-of-step convention are taken from secondary accounts of that paper. They are standard, but they are not checked against the page here.
- **Fixed identification.** Identity, organization and the general state questions remain open.

## Reproduce

```sh
python3 -I -B scripts/research-lean.py check --base 7ba98200b52706464c19b2a3c6c8f2e243514409
python3 -I -B COMMISSIONS/B3-A04/harel/check.py
```

Adverse control for `opT_fire`: deleting `sibling s t = true →` from its statement makes `decide` report the proposition false.

## Critique and disposition

The [critic](CRITIC.md) worked from a fresh context and compiled its own probes in [`CriticProbe.lean`](CriticProbe.lean). It found **no decisive failed inference**: every declaration proves its statement, the bijections are genuine, and no premise contains its conclusion. It found five places where the prose said more than the theorems. All five were accepted.

| Objection | Disposition |
|---|---|
| **C1** The tag model is syntactic; the bearer enters only through `cond`. The occurrence model's free product contains combinations the bearer is never in. | Accepted as a finding. "What must be supplied" now includes identifying the situation (the diagonal). Prose and docstring changed. |
| **C2** Direct placement fails at disjointness, before the root is empty. | Accepted; wording changed, citing `sit_not_disjoint`. |
| **C3 / M1** The bijections depend on the tag model and on this presentation. | Accepted; scoped everywhere. |
| **O1** `opV` is a transcription, not inherited mathematics. | Accepted. `Generic.opT` is defined from transition data, and `opT_fire` holds uniformly, **including compound-node guards via constituency**, where the critic's `liftV` fails. `opV` is now described as supplied. |
| **O2** Start-of-step reading matters only with concurrent moves, and the event's occurrence was presumed. | Accepted. The insufficiency is stated under the named convention, with the critic's `start_vs_sequential` cited; `Event.lean` makes occurrence part of the status. |
| **O3** "Same present answers" was false, and a deterministic configuration step's result question is a present question. | Accepted; this is the most substantive correction. The theorem docstrings were already right; the module docstring and README were corrected. `Event.lean` supplies the case the original framing needed: a determined configuration with an open result. |

The critic judged `viewAG` a fair repair and not a renamed answer bit, though not the coarsest sufficient view. It judged the sufficiency, image-update and bracket results to say what they claim, and found configuration, family and evidence kept distinct.

## The next question

**What, beyond the configuration, does an operation on state read, and how does an inquiry come to know it?** Here that turned out to be event occurrence and the step convention. Compound and concurrent steps, such as `α`'s synchronization or a concurrent `δ`, are where the start-of-step convention and multi-component reads become consequential. They are the natural next discriminator, together with a general tag-model/legal-configuration theorem for arbitrary presentations.
