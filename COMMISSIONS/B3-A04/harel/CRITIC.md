# B3-A04 — independent critic's judgment

Fresh context. I read `Config.lean`, `check.py`, and the N-r2 sources (`PriorArt/Harel`, `FinHigraph/Meaning`, `Correspondence/Harel`, `Sufficiency`, `Family`, `Answer/Field`). I re-elaborated `Config.lean` against N-r2: it is clean, with only `propext`, `Classical.choice` and `Quot.sound` as axioms. I ran `check.py` and it passes. My own probes are in `CriticProbe.lean`, which elaborates cleanly with no `sorry` and no `native_decide`.

**Verdict.** No theorem is wrong. Every declaration proves what its own statement says. I checked the premises and found no conclusion hidden in them. The bijections are genuine. They are kernel-checked over all 256 masks or obtained by reusing `mem_ordMeaning` and `setMeans_iff_exists_ordMeans`.

I found no decisive failed inference. Three claims in the prose say more than the theorems support, and they bear directly on the commission's question:

1. what the bearer contributes;
2. whether the operation comes from existing Cascade mathematics;
3. whether a "present" answer is distinguished from a "result" answer.

Each needs qualification. Each can be repaired.

## 1. Carrier

**Distinctness (sound, by type).** The three kinds of object are kept apart by type:

- nodes: `Fin 8`;
- configurations: `CSet` (masks) and `Value (Fin 8)`;
- the bearer: `cond : W → Cfg`.

**C1 — the tag model leaves out the bearer (needs qualification; important).** `tag x = [x]` is a legitimate Harel model: `tag_disj` holds. But it is the syntactic model. Its domain elements are the names of the atomic blobs, so its root values are just basic configurations written in node names. The bearer appears nowhere in Harel's semantics. It enters only through the unconstrained map `cond`. The results in §7 (`bearer_results_field`, `bearer_viewA_insufficient`) are transport along `cond`. "The tag construction works where this placement fails" is true only because the tag construction does not place the bearer at all.

My probe takes the bearer seriously. Its domain elements are occurrences (situation, component aspect), and `μ(x)` is the set of occurrences in which the bearer is in `x`. This is a genuine Harel model (`occ_disj`). Its root meaning is the free product of the per-component marginals:

- `occ_mixed_value`: one root value combines the `A`-occurrence of situation 0 (in `B`) with the `D`-occurrence of situation 1 (in `G`). Its configuration is `(B, G)`, which the bearer is in at no situation.
- `occ_diagonal`: the same-situation values are exactly the bearer's conditions, one per situation.

This answers part of "what must be supplied". Harel's static meaning supplies the space of combinable component values. That these values are simultaneous conditions of one bearer comes from identifying the situation (the diagonal), not from the model semantics. I recommend stating this explicitly and adding the occurrence construction as the serious bearer-involving alternative.

**C2 — the "bearer-in-blobs fails" result (correctly scoped; minor wording).** `root_entries_ne` is correct and general: it holds for every disjoint model. `one_element_root_empty` holds only over `Unit` and claims no impossibility beyond that. But the actual obstruction to "put the bearer or its situation into each atom it is in" is disjointness. That placement is not a model at all (`sit_not_disjoint`). It is not a model whose root happens to be empty. The docstring's first sentence says this. The theorem name suggests the empty-root reading. A model over one element is a different thing: it puts the bearer in at most one atom. Neither result rules out occurrence or aspect readings (C1).

**C3 — the bijection depends on the tag model (needs qualification).** `means_root_iff` needs `μ` to hold exactly one element on each atom. Two legal models show what happens otherwise:

- `gap_loses_configs`: with `μ(G) = ∅`, the root has 4 values, and `(C, G)` — the only case in which `β` fires — has none.
- `dup_more_values`: with two elements in `μ(B)`, the root has 9 values for 6 configurations.

In a general model, the configuration is the atom each entry comes from, which disjointness makes recoverable. It is not the meaning value itself. Say so wherever `enc` is called "the configuration as a Cascade meaning value".

## 2. Meaning map

This part is sound.

- `ι` and `enc` are injective.
- `legal_iff` is an exhaustive kernel check.
- `means_root_iff` reuses N-r2's interpreter exactness.
- `setMeans_root_iff` reuses N-r2's general correspondence. This is direct reuse, as claimed.
- I found no conclusion in any premise.

**M1 (needs qualification, partly done).** The agreement of the three carriers is specific to this fragment: one AND of two ORs of atoms, under the tag model. In general they come apart:

- Legal configurations contain non-basic nodes.
- Flattening is not injective in general. N-r2 proves this: `ordered_triples_identified`, `degenerate_pair_collapses`.
- The bijection depends on `μ` (C3).

`entries_injective` says "here". The module docstring's sentence "All three are in bijection with `Cfg`" should say "for this presentation under the tag model".

**Minor points:**

- The identification of `Cfg` with Fig. 20's six states is asserted, not checked, because no Fig. 20 data was available.
- The Harel–Naamad rules come from secondary summaries. This matters for the step semantics (O2), not for `legal`.

## 3. Operational comparison

**O1 — `opV` is a transcription, not inherited Cascade mathematics (needs qualification; the most important item).** N-r2 has no labelled operation on meaning values; I searched for one. `opV` is written by hand with the blob numerals hard-coded (`a = 4 ∧ d = 7 → 3`), and `opV_commutes` checks that transcription. That is evidence that the transcription is right. It is not evidence that existing Cascade mathematics carries the operation. The docstring's phrase "the Cascade step" should become "a value-level step supplied here".

A uniform construction exists. `liftV t` is defined from the transition data alone: replace the source atom by the target if the source and an atomic guard are among the entries.

- It agrees with `opV` (`liftV_β_eq_opV`).
- It commutes with `Trans.fire` for every sibling transition, guarded or unguarded (`liftV_commutes_guarded`, `liftV_commutes_free`).
- It fails for guards `in(x)` on non-basic `x` (`liftV_nonatomic_guard_wrong`: `in(D)` holds everywhere, yet `D` is never an entry). Meaning values carry only basic states. Reading `in(x)` for compound `x` needs the hierarchy, which the legal configuration carries explicitly.

**Repair:** replace `opV` by `liftV` and state the restriction to atomic guards.

**O2 — semantic choices: named, but one is idle here and one is unnamed (needs qualification).**

- "Guard read at step start" makes no difference when `β` is the only transition in the step, because `β` does not move `D`. It becomes consequential once a `D`-transition fires in the same step. With a hypothetical `δ : G → F` (my addition, not a text-stated arrow of Fig. 19), step-start reading takes `(C,G)` to `(B,F)`, while sequential reading takes it to `(C,F)` (`start_vs_sequential`). Under the sequential reading, `viewA` becomes sufficient (`viewA_sufficient_sequential`, `viewA_insufficient_start`). So `viewA_not_sufficient_after` holds under the named choice, not unconditionally.
- Unnamed choice: `stepβ` presumes that event `β` occurs. If the status includes whether the event occurs (Harel–Naamad status ⊋ configuration), the result is not a function of the configuration (`result_not_function_of_cfg`). Name "β occurs" as a premise, or move it into the admitted family.

**O3 — present answer vs result answer (needs qualification).** `present_determined_result_open` is correct, but on `ΓA` the result question is the present question `in(G)` (`afterB_eq_inG_on_ΓA`, `results_field_eq_present_field`). Two prose claims are wrong:

- The module docstring says the families of `same_present_different_results` have "the same present answers". They do not: `in(G)` is open on one family and determined on the other (`present_G_fields_differ`). The theorem's own docstring ("every question factoring through `viewA`") is correct; use that wording.
- `results_field_is_image` says an answer about the operation is "not about the present condition". For a deterministic step that reads only the configuration, every result question is a present-configuration question (`afterB = inB ∘ step`).

What the experiment actually distinguishes is the scope of the evidence (`A`) from the set of things the guard reads (`D`). A result question can differ from every present question only through something the configuration does not fix: the event, data, or a nondeterministic choice (O2).

**Sufficiency results (sound):**

- `viewAG` is a fair repair and not a renamed answer bit (`viewAG_not_answer`). It is not the coarsest sufficient view (it separates `(B,G)` from `(B,E)` needlessly), which is harmless.
- `sufficient_view_separates`, `no_update_from_viewA` (a correct use of `image_update_iff` with `e = fired`), `fired_bracketed` (`lowerS = ∅`, `upperS = {C}`, checked against the definitions), and `viewA_sufficient_given_G` all say what their docstrings say.
- Configuration (`Cfg`), admitted family (`ΓA = restrict univ obsC`) and evidence (`obsC`, `obsG`) stay distinct.
- Nothing defines state by predictive usefulness or claims irreducibility.

## Required qualifications (summary)

1. The tag model is syntactic. Bearer simultaneity is supplied by situation identity (C1, P1).
2. The bijections are fragment- and model-specific (C3, M1).
3. `opV` is supplied, not inherited. Use `liftV`, restricted to atomic guards (O1).
4. Result-insufficiency of `viewA` depends on step-start reading once concurrent moves exist, and on the event being given (O2).
5. Correct "same present answers" and "not about the present condition" (O3).

## Probe index (`CriticProbe.lean`, namespace `Cascade.B3A04.Critic`)

- `occ_disj`, `occ_root`, `occ_mixed_value`, `occ_diagonal` (P1)
- `sit_not_disjoint` (P2)
- `gap_disj`, `gap_loses_configs`, `dup_disj`, `dup_more_values` (P3)
- `liftV_commutes_guarded`, `liftV_commutes_free`, `liftV_β_eq_opV`, `liftV_nonatomic_guard_wrong` (P4)
- `afterB_eq_inG_on_ΓA`, `results_field_eq_present_field`, `present_G_fields_differ` (P5)
- `result_not_function_of_cfg` (P6)
- `start_vs_sequential`, `viewA_sufficient_sequential`, `viewA_insufficient_start` (P7; `δ` is hypothetical)

The definitions in the probe file are copied verbatim from `Config.lean`, because that module is not importable from the foundation project.
