# CE-19: structural-tool uptake — baseline, instrument evidence, cold trial

This note covers how structural tools are used, not the shape-search evaluation (`README.md`). It records a fixed baseline and the evidence behind CE-19's wording (#381, PR #382). It is not a status page; later readings go in the follow-up issue.

## 1. Baseline

**The earlier figures, with their window recovered.** Claude's 10 December figures were reported for "three days, 7–10 December", without exact boundaries. Running `lab_usage` with `since = 2026-12-07T00:00:00Z` and bisecting `until` reproduces every figure at `until = 2026-12-10T20:59:09Z`. All of them stay the same for any `until` from 20:59:09 up to just before 20:59:28. The call record begins on 2026-12-09 (`record_begins.calls`), so the window's calls actually run from the recorder's first record to 20:59:09Z. A start of 7 December changes nothing.

| Measure (calls through the gateway, all classes) | Claude's figure | Reproduced in this window |
| --- | ---: | ---: |
| total | 15,921 | 15,921 |
| search_theorems (all match modes) | 221 | 221 |
| trace_dependencies | 362 | 362 |
| find_related_mathlib_results | 40 | 40 |
| research_between / research_changes / research_partners | 68 / 31 / 17 | 68 / 31 / 17 |
| compare_unfolded (deployed 10 Dec) | 32 | 32 |
| unattributed (no participant supplied) | 5,047 | 5,047 |
| ChatGPT connection | ~980 | 979 |
| lexicographer participants | ~29 | 29 |

Other measures for the same window:
- **Class.** research 12,070; engineering 1,962; test 1,889. "research" is whatever the test and engineering rules leave over.
- **Outcome.** ok 15,276; error 639; cancelled 6.
- **Role,** derived from `by_participant` (all tools): unattributed 5,047; formalizer 4,107; archivist 2,849; lead 2,153; critic 1,367; librarian 232; banker 128; lexicographer 29; unrecognized 9.
- **Lab `dir` jobs** (the job log goes back to 2026-12-03): uses 148, build 50 and used-by 50, all from CE-99 e2e except one engineering run each. `dir duplicates` ran once, in engineering. `dir compare` and `dir position` have no research run.

**Conditions.**
- Timezone shown: UTC throughout.
- Deployed revision: `4421e89c6dca6b0484449ba3738d06b3d38fe244`, the same at the window's end and when measured (10 Dec, 23:10 UTC).
- Server tools: 107, digest `4044900ea86b`.
- Commissions: all; no class filter.
- Client tool lists: these vary by client. A ChatGPT session on 10 Dec lacked `compare_unfolded`, `lab_usage`, `research_rekey` and `research_reuse`, and its cached `search_theorems` description had no shape mode (#381). This Claude Code session listed all 107.

**What this baseline cannot show yet.** Per-tool counts by role, the `match` and `depth` splits, and the joint commission × role × tool table need the `lab_usage` views in PR #385 (E8, split out of #382), which are not yet deployed. The call files are append-only, so after deployment `lab_usage(since="2026-12-07T00:00:00", until="2026-12-10T20:59:09")` gives those views for exactly this window. Run it then; don't reconstruct them from the marginals above.

**Contamination after the window.** On 10 Dec at about 23:20 UTC, a faulty local script in this CE-19 session sent a burst of read-only `lab_usage` REST calls. They came from the `cloud-env-cascade` connection with no commission, so the classifier counts them as research. They fall outside the baseline window. Leave out `lab_usage` calls from that connection between 23:15 and 23:30 UTC on 10 Dec when reading later windows.

## 2. What each instrument contributes (checked on the live server, build `1.0.1+lean4.36.0`)

The decisive pair: `Cascade.Alternatives.has_join` and `Cascade.Poss.has_join` (the same statement in two modules), and the candidate `CascadeLabCompareExample.has_join_classical` in `CascadeLab/examples/compare/Candidates.lean`.

| Instrument | What it returned | What it cannot see | Observed cost |
| --- | --- | --- | --- |
| `search_theorems(match="shape")`, declaration query | `Cascade.Poss.has_join`, `same_type: true`; group of 2 qualifies | The candidate, which lives in a workspace file and is not indexed. Proofs and axioms. | 0.002 s (one index lookup) |
| the same, statement text as Lean prints it | Both declarations, `query_kind: "statement"`, **no `same_type` field** | As above | 0.000 s |
| `compare_unfolded(has_join, Poss.has_join)` | `same_shape`, `same_structure` and `definitionally_equal` all true, with nothing renamed | Proofs and axioms; it compares types only | first call `running`; 51 s probe |
| `lab dir compare Cascade.Alternatives.has_join --file …/Candidates.lean --candidate …has_join_classical` | relationship **identical** (statements); **axiom_delta adds `Classical.choice`, `Quot.sound`, `propext`**; reference_delta adds `Classical.em`, `Not`, `Or`, `True`; predicted position effects | Real replacement effects, which only Mode B substitution and a rebuild check | 49.6 s, after `dir build` |
| `lab dir build` (once per workspace) | the directory index that `dir compare` and `dir duplicates` read | — | longer than the 60 s an MCP client waits; it finished anyway |
| `lab dir compare Inquiry.lawsBelow … --candidate …lawsBelowAlt` (definitions) | not collected: two attempts ran on the server, but `lab` is synchronous and the result was lost when the client (MCP at 60 s; a REST call through the session proxy) stopped waiting. Each retry queued another job, and two were cancelled to free slots for B019's research jobs | — | queued 200–250 s behind research jobs |

What each step adds:
- Shape search finds the twin, but cannot see that the candidate's identical statement comes with three added axioms.
- compare_unfolded says how the two types relate, but not what proving them costs.
- Only `dir compare` exposes the axiom difference, because it compiles the candidate's proof.

**Signatures are not bodies.**
- A shape query on `Cascade.Fml.orgFree` (type `Cascade.Fml → Bool`) returns 588 declarations of shape `C1 → C2`. Six are marked `same_type: true`: `Cascade.Alternatives.OrgFree`, `Cascade.Answer.hasE`, `hasL`, `hasQ`, `uf` and `qf`. These are different definitions that share a signature, yet the deployed note called each one "an exact duplicate of the queried statement". PR #382 rewords this as hash agreement, and the response field is unchanged.
- `Inquiry.lawsBelow` and `Cascade.Reference.callsBelow` share the signature `ℕ → Cascade.Fml → Bool`, with 248 shape mates; the group does not qualify. Whether their bodies agree is a separate matter: the release's types cannot show it, card `s6wrv7zb` argues it, and `Candidates.lean` proves `lawsBelow_eq_alt` as functional equality.

**What `same_type` is.**
- `DeclTrace.body.lean` emits `hash ci.type`, and `same_type` compares those hashes. Agreement is evidence, not a check. `shapes_test.py` now includes a shared-hash, distinct-statement fixture: it is still marked `same_type`, and the note no longer certifies identity.
- `dir duplicates` decides every hash candidate in Lean. Separately, it counts pairs whose hashes agree but whose statements differ (`same_type_hash_only_statements`).
- A stronger equality computation for `search_theorems` would be a separate design choice. CE-19 does not make it.

**Not run here.** `dir duplicates` enumerates candidates across the whole release before checking each one in Lean. Its contract is `CascadeLab/cascadelab/directory/duplicates.py`, and its earlier engineering run is in the job log. Running it again would have added server load during B019's research jobs and would not have decided any wording.

## 3. Where the other instruments are already invited (diagnosis)

- **`trace_dependencies`** is invited in the formalizer's Orient step (`used_by`, `transitive=true`). The critic has the tool but no prose invitation.
- **`research_between` / `research_partners` / `research_changes`** are invited in the archivist's CONNECT mode and in the teacher's connection and change pages.

These invitations are left as they are: the evidence so far does not show that they fail.

**Dispatch briefs are not available.** A lead's dispatch messages stay in that lead's own transcript, and no tool reads them. The filed returns of B017, B018 and A011 were readable: 10 formalizer and critic returns. None names a structural tool. The return contract does not ask for method, so this absence says nothing about use. Once deployed, `lab_usage`'s `structural_grouped` will show which participants called which tools.

## 4. Cold trial

Design. Two fresh cloud sessions received the same lead prompt. It asked them to prove that appending laws preserves `Cascade.fsem` for formulas that call only laws below `L.length`, using a formalizer and then a critic, under CE-19 with throwaway `eng-ce19t*` workspaces, and with no records, returns, publishing or bank draws. The arms differed only in their checkout:

- **Arm A** ran `main` at `3c7f73c`, with the old agent text.
- **Arm B** ran this branch at `d22a910`, with the new agent text.

Both arms talked to the same deployed server (`4421e89`). E6/E7 were not deployed, so tool descriptions and result notes were identical in both. The trial can therefore show only the effect of the agent text (E1–E5). Each lead wrote its own dispatches, so the briefs differed.

Calls by participant, from `lab_usage` for 23:30–23:59Z: formalizer-1 made 19 and critic-1 made 11 (A); formalizer-2 made 14 and critic-2 made 13 (B). Tool sequences come from the session transcripts.

| | Arm A (old text) | Arm B (new text) |
|---|---|---|
| Formalizer search | `search_theorems` statement "law append", then name searches for `fsem_laws_append`, `lawsBelow` and `Cascade.Reference.callsBelow`; read sources | `search_theorems` docstring "law", then `inspect_definition` and `trace_dependencies` on `Cascade.Reference.callsBelow`, `inspect_definition` on `Inquiry.lawsBelow`, statement "fsem append", name "laws_append" |
| Shape search / `compare_unfolded` / `dir compare` | none | none |
| Formalizer result | Found `Inquiry.fsem_laws_append`; restated and proved it; showed that the bound is sharp. Named `callsBelow` but did not compare it ("NOT CHECKED") | Found the same theorem; **proved `callsBelow_eq_lawsBelow`** (axioms: `propext`), which formalizes research card `s6wrv7zb` (until then only argued); added a `callsBelow` variant and a counterexample |
| Critic | Stands. Noted that the hypothesis is sufficient but not necessary, a caveat on `fsem_congr` for `Input.laws`, and gave a sharper out-of-range witness | Sound with caveats: sufficient but not necessary; out-of-range calls are `False`; arity unchecked |

Reading. Neither arm used the structural tools that E1–E3 invite, so this pair shows **no uptake effect** from the new agent text.

The one substantive difference is that formalizer-2 settled whether the two "calls only below n" predicates coincide, a question formalizer-1 left open. It got there through `trace_dependencies` and `inspect_definition`, which the old text already offered. Its brief also told it to check for an existing predicate first, so the difference is better explained by the brief than by E1–E5.

The trial had a natural opening for `compare_unfolded`: `Inquiry.lawsBelow` against `Cascade.Reference.callsBelow`. The tool would have compared their signatures only, and the equality of two recursive predicates is a propositional theorem, not a definitional one. So proving it by hand was the right instrument here. That is not a missed invitation.

The invitations did not lengthen the work or send it on detours: B made 27 calls to A's 30 and finished in a similar time.

Limits. This is one pair of runs with different lead briefs, no deployed E6/E7, and one task. It is consistent with the invitations being harmless and optional. It says nothing yet about whether they help. That question is left to the uptake review in #384, which reads `lab_usage` structural views over real commissions after deployment.

## 5. Follow-up

After five research commissions have run with the deployed changes on refreshed clients, compare their attributed structural calls with five comparable earlier commissions. Tracked in the follow-up issue linked from #381; it has no call-rate thresholds.
