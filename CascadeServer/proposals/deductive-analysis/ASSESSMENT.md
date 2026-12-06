# Instruments for deductive analysis and consolidation: engineering assessment

**Responds to:** *Cascade Engineering Brief: Instruments for Deductive Analysis and Consolidation* (6 December 2026)
**Prepared:** 6 December 2026, engineering session (Claude)
**Basis:** server commit `c39507459f2b`, environment `main` at `16bfc71`, active release 1.0.1 on build `1.0.1+lean4.36.0`. Live probes ran in workspace `eng-deptrace`.
**Status:** proposal for Will's decision. One repair is open as a PR. Nothing has been deployed.

---

## Summary

1. **The dependency defect is real, and wider than reported.** The probe read values with `ConstantInfo.value?`. In Lean, that function's default (`allowOpaque := false`) returns nothing for theorems and opaque constants. So no proof-level reference, and no opaque value, was ever examined. The same probe sits behind `trace_dependencies`, `inspect_definition` and `inspect_experimental`. Both verified builds on the server (1.0.1+lean4.36.0 and 1.0.0+lean4.35.0) are affected. A second gap would remain even after correcting `value?`: Lean moves part of many proofs into generated auxiliaries (`T._f`, `T.match_1`, `T._proof_1`, `T._unary`). A lemma used only inside those auxiliaries was not attributed to `T`. **Repair: [PR #232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/232)** (§2). It needs your approval because it changes what a research tool returns.
2. **Much of the brief's capability already exists, but on the wrong side of a door.** CascadeLab's source-bound directory (`lab` → `dir build`, 61 s for the 22,105 declarations of 1.0.1) already provides correct proof-level `uses` and `used-by`, `same-type`, string `find`, book citations and the compiled module graph. Researchers reach it only through the `lab` CLI, after a build step most of them do not know about. The highest-leverage engineering move is to reuse that index, not to build new retrieval infrastructure (§3).
3. **Four of the brief's items can proceed as bounded improvements.** They are the dependency repair (done, awaiting merge), position annotation, a duplicate report, and a standalone candidate comparison. The real substitution experiment, the new retrieval integrations and the guidance changes need discussion first (§9).
4. **Measured starting points:**
   - Identical-statement duplicates are a small, reviewable set: 17 groups among 11,006 theorems, definitions and opaques.
   - The brief's `Inquiry.lawsBelow` / `Reference.callsBelow` pair is the only pair with its type (`ℕ → Fml → Bool`), so type identity flags it. Across the library, though, 556 groups of non-Prop declarations share a type, so type identity alone is a noisy lead. Comparing values modulo each declaration's own auxiliaries confirms this pair as structurally identical.
   - `exact?` on the server reaches `Set.Icc_add_Icc` in 97 s cold, once the goal is stated in Mathlib's vocabulary.

---

## 1. Current implementation and existing capabilities

| Capability | Where it lives | What it actually does |
|---|---|---|
| `search_theorems`, `find_related_mathlib_results`, `search` | gateway `inspect.py` over `DIRECTORY/<build>/declarations.jsonl` | **Name substrings only** (name, module, kind, package). No statement, docstring or type search. `search` adds source files. A conceptual query ("interval sum Minkowski") returns nothing. |
| `inspect_definition` | gateway, Lean probe per call | Statement, docstring, axioms (correct, via `collectAxioms`), references (defective, §2), source lines. |
| `trace_dependencies` | gateway, Lean probe per call | Direct `uses` / `used_by` within Cascade's own modules. Defective (§2); no transitive mode. |
| `compare_versions` | gateway, pinned archives | **Text** digests and diffs of one module or file across *registered source identities*. No compiled or declaration-level comparison. |
| `inspect_experimental` | gateway, sandbox `inspect-pinned` | Compiles a pinned commission file and reads one declaration with the same probe (so the same defect). |
| `lean_check`, `lean_snippet`, `lean_verify`, Beam | gateway and sandbox | Fresh elaboration against the cached foundation, admission audit, axioms per module, warm sessions. `exact?`, `apply?` and `rw?` work today. |
| Release workspaces: `release_workspace_create`, `release_check` | gateway `release.py` | A Cascade checkout on a `candidate/*` branch. `release_check` incrementally rebuilds and runs `Audit.lean` (route links, route independence, axioms, compiler substitutions). Peak about 5.1 GiB on 1.0.1. |
| `Audit.lean` | Cascade release | Route independence by reachability through types and values (theorem proofs, bodies and opaque values; **correct**), axiom audit, negative controls. |
| `scripts/check_imports.py`, `book_partition.py`, `META/modules.toml` | Cascade release | Layer rules R1–R6 on the compiled import graph; Book I / II / combined partition. |
| **CascadeLab directory** (`cascadelab dir …`) | `CascadeLab/cascadelab/directory/` via `lab` | Per declaration: kind, module, layer, book, `prop`, `typeHash`, pretty type, docstring, **type and value references with auxiliaries expanded (correct)**, `aux` flag, source lines and digest. Also the module graph with imports, layer and role; book citations; freshness binding to source and toolchain. Subcommands: `find`, `show`, `module`, `uses`, `used-by`, `same-type`, `cites`, `passage`. |
| CascadeResearch | `research_*` | Records with concepts, versions and Lean citations. The link from a record to a formal declaration is a free-text citation. |

The gateway and the Lab hold two different reference extractors. The Lab's extractor is the correct one, and the gateway's was the one investigators were using.

## 2. The dependency defect: confirmation, scope and repair

### Confirmed live, before repair

| Query | Gateway result | Correct answer |
|---|---|---|
| `uses Cascade.DescriptionCount.choice_count_interval` | 19 references, all `in_type`; `in_value: false` on every one | also `cntR_mono`, `cntR_congr`, `cntR_succ`, plus 150+ core and Mathlib lemmas in the proof |
| `used_by Cascade.DescriptionCount.cntR_mono` | `[]`, on 1.0.1+lean4.36.0 **and** 1.0.0+lean4.35.0 | `choice_count_interval` |
| `uses Audit.hidden` (opaque) | type references only | `Cascade.Answer.mentioned_agree` |

**Cause.**
- **Theorem proofs and opaque values.** The probe's `ci.value?` returns `none` for both (`value?` gives `false`, and `value? (allowOpaque := true)` gives `true` for the same theorem).
- **Generated auxiliaries.** Even with the value read, `cntR_mono` appears only inside `choice_count_interval._f`, the structural-recursion auxiliary.
- **Definition bodies.** These were *mostly* right, as the brief suspected. They are still incomplete wherever Lean compiles a definition through an auxiliary (well-founded recursion via `_unary`, matchers).

**Which instruments share the extractor.**

| Instrument | Status |
|---|---|
| `trace_dependencies` (both directions), `inspect_definition`, `inspect_experimental` | Affected |
| `Audit.lean` | **Not affected**: it reads values by constructor and has an opaque negative control |
| CascadeLab directory | **Not affected**: `allowOpaque := true`, auxiliaries expanded. Its `dir uses` and `dir used-by` returned the correct answers above |
| `collectAxioms` (all reported axiom lists) | **Not affected** |

**Consequence for past work.** An empty or short `used_by`, `uses` or `value_refs` answer from the gateway tools is not evidence of non-use, including answers given during the two proof-reuse runs. This is recorded in research memory: finding `2026-12-06-trace-dependencies-omitted-every-proof-level-and-opaque`, which supports Run C's earlier note.

### The repair ([PR #232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/232))

- **One helper block for all three probes.** Values are read by matching the constructor (proof term, definition body or opaque value), as `Audit.lean` and DeclTrace already do. References are expanded through generated auxiliaries, with `via` naming the auxiliary.
- **Type and value kept apart.** `in_type` and `in_value` are reported separately. Each reply carries a `value` kind.
- **Transitive mode.** `transitive=true` gives forward and reverse closure within Cascade's own modules, with `distance` and `through` (the declaration on the shortest chain).
- **Explicit incompleteness.** `complete` and `incomplete` reasons cover:
  - a theorem, definition or opaque whose value could not be read;
  - a kind that differs from the build index (for example a theorem presented as an axiom because its value is hidden from importers, which Lean's module system can do);
  - an unfinished expansion.

  None of these can silently produce zero.
- **Private names decoded** (`user_name`, `private_to`).

**Tests.**
- `tests/trace_dependencies_test.py`: 30 offline checks.
- e2e step `deps`, six checks on the real build: a lemma inside `_f`, an opaque value, a private lemma, a proof-level `used_by`, a transitive path through an opaque intermediary (`Audit.opaqueAgree` ← `Audit.hidden` ← `mentioned_agree`), and a forward closure.

Every probe template was elaborated on `1.0.1+lean4.36.0` in `eng-deptrace`. The full-library `used_by` (282 imports, unchanged from before) first runs end-to-end in e2e after deploy.

**Not yet done.** The repair doesn't report external (Mathlib) *reverse* dependencies. Who in Mathlib uses something is rarely the question, and it would mean scanning about 300k constants.

## 3. Proposed architecture: one build-bound index, several instruments

Most of §4.2–4.4 needs the same facts: declaration statements, compiled references, the module graph and the layer and book classification. Today they are computed three times: per query by the gateway probe, once per workspace by the Lab directory, and in CI by `check_imports.py`.

**Proposal.** Build the Lab directory index **once per verified foundation build**, at the same point where `declarations.jsonl` is produced now, and let the gateway read it.
- **What it reuses.** The existing `DeclTrace`, its freshness binding (META digests) and its cross-check against `DeclMap`.
- **What it gives.**
  - `uses` and `used_by` become lookups (milliseconds, not 3–20 s probes), and transitive closure becomes graph traversal.
  - `search_theorems` can match statements and docstrings, not only names.
  - Position annotation and the duplicate report become queries over the same files.
- **Probe.** The repaired per-query probe stays as the fallback for builds without an index, and as the independent cross-check in e2e: the two extractors must agree on the known-answer set.
- **Cost.** About 1 minute of build time per foundation build, and a few tens of MB on disk.
- **Who changes.** No investigator-facing tool changes until each instrument is proposed.

This is the main design decision I'm asking for. It needs the Owner because it changes where research tools get their answers, though not what they return once correct.

## 4. Candidate comparison (§4.2)

**Recommendation: do not extend `compare_versions`.** It compares text across registered source identities. A candidate comparison compares compiled declarations from a workspace. The two have different inputs, different evidence and a different trust story, and merging them would blur exactly the distinction the brief asks us to keep. Build the comparison as an orchestration of existing pieces, first as a **CascadeLab instrument run through `lab`**. That needs no new gateway surface and becomes a gateway tool only if use justifies it.

### Mode A: standalone (bounded; can start now)

Input: the original declaration name and a candidate file in a research workspace. The report:

| Item | Mechanism (existing) | Evidence class |
|---|---|---|
| Identities, build, source digest | workspace metadata, build index | mechanical |
| Statement preserved | candidate's type `==` original's (alpha-equivalence), else an `example : T_orig = T_cand := rfl` / `Iff` attempt at default and `instances` transparency | mechanical (exact, defeq or neither) |
| Elaboration and admission | `lean_check` | mechanical |
| Axioms added or removed | `collectAxioms` on both | mechanical |
| Direct references added or removed | repaired probe, both sides | mechanical |
| Import, circularity and layering effect of the candidate's references | position annotation (§5) of every *new* reference relative to the original's module | mechanical, plus R1–R4 verdicts |
| Independence conditions | does any new reference reach another route's agreement theorem? Same reachability as `Audit.reach`, through the index | mechanical *prediction* |
| Downstream impact | reverse closure of the original (index); for each downstream declaration, whether it **already** depends on each added axiom or reference | **predicted** (stated as such) |
| Definitions vs proofs | if the original is a `def` or `opaque`: refuse "interchangeable" on type equality alone. List the obligations: defeq of bodies, `#eval` agreement on registered examples, `@[csimp]` and `implemented_by` status, and cost lemmas that mention it (found via `used_by`) | obligations listed, not discharged |

### Mode B: real substitution (needs discussion)

The candidate is placed in the original's position on a `candidate/*` branch in a **release workspace**, then `release_check` runs. That rebuilds affected modules, runs `Audit.lean` (independence, axioms) and gives *verified* downstream effects. The per-declaration axiom diff needs one extra probe over the rebuilt environment.

**Questions for Will:**
- `release_check` peaks about 5.1 GiB inside the 8 GiB research slice, so two substitutions at once would contend. Should these runs be serialized?
- Should investigators (not only the migration assistant) create release workspaces for experiments? Today they are release-adjacent tools.
- Mode B branches must never be mistaken for candidates. I propose a `probe/*` branch prefix that `release_publish` refuses.

## 5. Position-annotated retrieval (§4.3)

All five statuses are mechanical from the compiled module graph (Lab `modules.json`) and `META/modules.toml`, relative to the investigator's current module `M` and a hit's module `H`:

| Status | Rule |
|---|---|
| Available | `H ∈ closure(M)` |
| Downstream / Circular | `M ∈ closure(H)`. Circular whenever a direct import would close a cycle (R6). Downstream also covers results above `M` reached only through a separate importer. |
| Importable | neither of the above |
| Boundary crossing | adding the edge `M → H` breaks one of R1–R4 (rerun the existing `check_imports.py` rules on the augmented graph), or moves `M` across the Book I / II / combined partition (`book_partition.py` rule) |

These flags are not exclusive, and results are never suppressed. Architectural judgment stays with the investigator: the instrument reports *which rule* would break, not whether to move the result. Each hit also carries its build, release and status (adopted, Mathlib at the pinned commit, or experimental with its `exp:` identity).

**Scope:** bounded. It is a `--from MODULE` option on the index search, then the same field on `search_theorems`. The rule set has a single owner (Cascade's scripts), so the Lab imports or calls them rather than re-implementing them.

## 6. Structural duplicates and similarity (§4.4)

### Measured on 1.0.1 (read-only, CascadeLab index)

- **Index contents.** 22,105 declarations, of which 9,984 are generated auxiliaries and 11,006 are non-auxiliary theorems, definitions and opaques.
- **Identical statements** (same type hash, Prop, auxiliaries excluded): **17 groups, 37 declarations.** Examples: `Cascade.Alternatives.has_join = Cascade.Poss.has_join`; `Cascade.Reference.run_eq_semanticAnswer = Organization.Supplier.run_eq_semanticAnswer_generic`; `Form.Pres.len_le_foldr_max = Organization.CellGen.le_foldr_max`; `Cascade.Relational.push_comp_eq_of_back = Organization.Correspondence.push_comp_eq_of_back_via_graph`. The `Audit.*` control group is the deliberate negative control and should be excluded by name.
- **Identical types are a lead, not a finding.** Among non-Prop declarations, 556 groups share a type. `Inquiry.lawsBelow` and `Reference.callsBelow` happen to form a group of exactly two, and some unknown share of those groups are coincidences of signature (not yet sampled).
- **Value comparison modulo the declaration's own auxiliaries** (rename `X.match_1`, `X._f`, … to a neutral prefix, then compare by alpha-equivalence) **confirms** `lawsBelow = callsBelow` at the level of their bodies. A raw comparison does not, because each body names its own matcher. Their matchers have equal types but values unequal under plain `==`. Comparing auxiliaries recursively needs metadata stripping and a check of each matcher's own alternatives. That is the first prototype task.
- **Value-reference sets alone are too coarse.** 716 definition groups share both type and reference set, mostly `casesOn`/`recOn` pairs and matchers.

### Proportionate design

A read-only Lab command (`dir duplicates`) with three tiers, never merged in output:
1. **Exact**: alpha-equivalent statement, or alpha-equivalent value modulo own auxiliaries.
2. **Verified equivalence**: an `Iff` or `=` between the two statements, proved by a bounded tactic (`rfl`, `Iff.rfl`, `simp only [defs]` with limited unfolding) in a scratch check.
3. **Heuristic**: equal shape under *controlled* renaming, only of constants the investigator names as corresponding (for example `fsem ↔ fsemA`).

**Safety.** Only a declaration's *own* auxiliaries are renamed by default. Constants in different namespaces are never identified implicitly, so two expressions that "look the same" over different concepts stay apart.

**Evaluation.**
- Positives: the brief's examples (`lawsBelow`/`callsBelow`, `possSem_eq`/`semanticAnswer_eq_ofField`, `fsem`/`fsemA` as a renaming case).
- Negatives: `Audit.*` controls, the `CtorIdx*` controls, and constructed pairs with equal shape over different constants (they must stay in tier 3 or below).
- Investigator review of the 17 identical-statement groups, for example `Field.eq_iff_forall` / `Approximation.settled_all_iff`, which share a statement under different names.
- First output: an initial report over 1.0.1. Precision is judged by a formalizer and the critic, not by counts.

## 7. Retrieval integrations (§5–6 of the brief)

| Candidate | Availability here | Cost and maintenance | Recommendation |
|---|---|---|---|
| `exact?`, `apply?`, `rw?` on isolated goals | **Works now** (Mathlib imported in snippets). `exact?` found `Set.Icc_add_Icc` in 97 s cold. | None new. Warm Beam sessions should cut the cold import; measure in Stage 1. | Use immediately. Document the "isolate the obligation, then `exact?`" pattern in formalizer guidance. |
| Statement and docstring search over the index | Data exists (Lab `find`) | Small | Fold into `search_theorems` once the index is served (§3). |
| Loogle (type patterns) | Not installed. Needs building against the pinned Mathlib, and a rebuild on each toolchain move. | Moderate, recurring with every release move | Evaluate in Stage 1 *before* installing, using `exact?`/`apply?` as the baseline it must beat. |
| Semantic retrieval (LeanSearch, Moogle and similar) | `LeanSearchClient` is a dependency, but the sandbox has no network. External services would need a new egress path. | Network and egress policy; provenance of results | Discuss. The brief's evidence says *recognition* is the bottleneck, which is what semantic retrieval targets, but it is also the hardest to trust and pin. |
| CascadeResearch ↔ declarations | Free-text citations today | Small | Add a structured `lean` link check: research records already carry `lean: [{decl, build}]`, so the index can answer "records citing this declaration". |

Staged evaluation (brief §6) is sound as written. Two engineering notes:
- Stage 1 needs a fixed query sheet written *before* each tool is tried. It records the information an investigator had and the query text, separately from the well-informed ceiling query.
- Stage 2 should be a commission with draws and review, since its conclusions become claims about the instruments.

## 8. Testing and verification strategy

1. **Known-answer fixtures** drawn from the 1.0.1 release itself:
   - proof-level references through `_f`;
   - an opaque intermediary (`Audit.hidden`);
   - a private lemma;
   - the brief's seven example pairs, as positive cases for retrieval and duplicates.
2. **Negative controls**:
   - `Audit.aliasAgree` and `Audit.opaqueAgree` must surface as dependent;
   - `CtorIdx*` controls;
   - same-shape, distinct-meaning pairs.
3. **Two-extractor agreement.** The gateway probe and the Lab DeclTrace must agree on every fixture. A disagreement fails e2e. This is how the `value?` drift would have been caught.
4. **Per-release maintenance.** Fixture names are release-specific. The release move checklist (migration runbook) gains one line: re-confirm or update the `deps` fixtures.
5. **Done means** ENGINEERING.md §6: merged, deployed, e2e green including `deps`, exercised in a real workspace.

## 9. What can proceed, and what needs discussion

**Bounded improvements (can proceed on your approval of each PR):**

| # | Item | State |
|---|---|---|
| B1 | Dependency repair | [PR #232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/232), ready for review; deploy follows merge |
| B2 | Position annotation (`--from MODULE`) in the Lab index search | not started; about a day |
| B3 | Duplicate report (`dir duplicates`, tiers 1–2) plus an initial 1.0.1 report | prototype evidence above; a few days |
| B4 | Candidate comparison, Mode A, as a Lab instrument | not started; depends on B1 and B2 |

**Needs discussion or experiment:**

| # | Item | Why |
|---|---|---|
| D1 | Serve the Lab index per foundation build from the gateway (§3) | changes where research tools get answers; affects foundation provisioning |
| D2 | Mode B real substitution via release workspaces (§4) | memory, release-workspace permissions, branch hygiene |
| D3 | Loogle and semantic retrieval (§7) | recurring maintenance or network egress; settle by Stage 1 first |
| D4 | Specialist and phase guidance changes (below) | "ask first" content |
| D5 | CascadeLab version: B2–B4 change the Lab | Lab releases have their own adoption record (`COMMISSIONS/CascadeLab-1.2.0/ADOPTION.md`). Should these ship as a Lab 1.3.0 with that process, or as engineering changes? |

## 10. Specialist and phase guidance (proposed text, not committed)

**`cascade-formalizer.md`, step 1 (Orient)**: add after "Read their actual definitions…":

> When you suspect an established result, isolate the obligation as a goal and try `exact?` / `apply?` / `rw?` on it; use `trace_dependencies` (`used_by`, `transitive=true`) to see where a lemma is already used. A search that finds nothing records its method and scope, and is not evidence that the result is absent.

**`GUIDANCE/PHASE_B.md`, paragraph "Read the actual Lean declarations…"**: replace the final sentence's tool reference with:

> The inheritance tools, `trace_dependencies` and the duplicate report can locate candidates and show where a lemma is used; a candidate comparison shows what a proposed alternative changes. The mathematical argument establishes the relationship.

**Phase A:** no change. **Adoption:** no new gate. Once B3 exists, its report can be attached to an adoption PR as advisory evidence by whoever finds it useful.

No new specialist is needed, in agreement with the brief.

## 11. Architectural, operational and maintenance implications

- **Memory.** Index build about 1 min per foundation build. `used_by` probes 3–20 s. Transitive closure is cheap once served from the index. Mode B is the only heavy path (about 5 GiB).
- **Toolchain drift is the main maintenance risk.** This defect came from a Lean API whose default silently changed meaning for our purpose. The two-extractor agreement test in e2e is the guard.
- **Fewer surfaces.** B2–B4 add no gateway tools. D1 removes duplication (two extractors become one served index plus one check).
- **Separation from adoption is preserved.** Every instrument is read-only or works in workspaces. Mode B writes only to non-publishable branches.

## 12. Simplifications to the proposal

1. Treat §4.1 and §4.3 of the brief as **one index** with several views, not separate instruments.
2. Build comparison, duplicates and position as **Lab instruments first**. Promote one to a gateway tool only when investigators use it enough to warrant the extra surface.
3. Measure `exact?`/`apply?` before Loogle. The installed baseline may close much of the type-pattern gap.
4. Retire the defective probe path in favor of the served index (D1), keeping the probe as the independent cross-check.

---

*Sources and evidence:*
- [PR #232](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/232)
- Research memory `2026-12-06-trace-dependencies-omitted-every-proof-level-and-opaque`
- Workspace `eng-deptrace`: scripts `scratch/eng/dup_probe.py` and `dup_probe2.py`, and the CascadeLab index `1.0.1-385de38018e0bcf0`
