# The joint branch of `Cascade.ask`: how it is built and what rests on it

CE-22 · structural account · release 1.0.1 (`1.0.1+lean4.36.0-1657eb89fad5eb75`) · 15 Dec 2026 · Depth: full (TRACE, COMPARE, CRITIQUE, APPLY)

Targets: `Cascade.ask_sound_joint`, `Cascade.ask_joint_answers_iff`, `Cascade.ask_joint_repackage`, with everything they rest on and everything that rests on them.

Four readers will use this account: a **teacher**, a **formalizer**, an **archivist** and an **investigator**. Section 8 has directions for each. A reader in a hurry should read §0, the summary, and §6.

---

## 0. How to read this; the schema of `ce22/structure.json`

Every statement here carries one evidence word, as the return contract defines them:

- **proved** means elaborated by `lean_check`, with standard axioms only.
- **computed** means an instrument's output on stated inputs.
- **argued** means prose.
- **supplied** means a release docstring or a card says it, and I did not check it.

An edge is **extracted** when an instrument printed it, and **interpreted** when I am judging it. The two lists are kept separate.

`ce22/structure.json` (schema `ce22-structure/1`) is one JSON object with these fields:

| key | content |
|---|---|
| `provenance` | Release, build id, archive and manifest hashes, reference-index generation time, research-memory head, the workspace and its head commit, and the sha256 of each source file read. |
| `layers` | Six layers: `entry`, `generic`, `joint-setting`, `analysis`, `semantics`, `abstract`. Each declaration belongs to exactly one. |
| `declarations[]` | `{name, kind, module, lines, role, layer}`. `lines` is given only where `inspect_definition` printed it. Otherwise it is `null`, and the declaration is located by reading the source. |
| `upward` | Users of the three targets, plus a note. |
| `chokepoints` | Declarations that every proof path passes through. |
| `closures` | Counts of declaration closures, how they were measured, and the differences between them. |
| `obligations[]` | `{hypothesis, in, discharged_by}`. |
| `lean` | The workspace Lean file, its hash, the `lean_check` result and the theorem list. |
| `calls` | `C1…C21`: the exact tool call behind each key used in `edges.extracted[].call`. |
| `edges.extracted[]` | `{id: "E…", from, to, kind, call}`. `kind` ∈ `statement \| proof \| body \| import`. `call` is a key into `calls`. When that call is `source_read`, the edge was read from proof or definition text and was not compiled. When it is `inspect_definition`, the edge is a compiled reference. |
| `edges.interpreted[]` | `{id: "I…", from, to, relation, evidence, argument, rests_on}`. `relation` is one of the method's words. `argument` names a paragraph of this file. `rests_on` lists E-ids and `lean:` declarations in `ce22/JointAsk.lean`. |

Extracted edges are not exhaustive. They cover the spine and every edge an argument below relies on, not every leaf.

---

## Summary

1. **There is one exact theorem underneath, and the three targets are views of it.**
   - The release already proves `Cascade.ask_joint_reply`: `ask` answers `v` iff `slotAdequacy = adequate v`.
   - Combining it with the analysis' soundness, completeness and gate lemmas gives the pointwise statement `CE22.ask_joint_answered_iff` (**proved**):

     > ask answers `v` ⇔ `NeededSupplied` ∧ `JointAdequate a v`.

   - `ask_sound_joint` is the "⇒" half of that statement with the first conjunct dropped.
   - `ask_joint_answers_iff` is the same statement with the `v` existentially quantified.
   - In Lean the two are one-line corollaries (`CE22.ask_sound_joint'` and `CE22.ask_joint_answers_iff'`).
   - The release proves `ask_sound_joint` by a different route: the generic contract between settings and routes. That route is the right one for soundness across all settings. Within the joint branch, though, it duplicates work (§6, F1).

2. **The large closure is packaging, not mathematics** (**computed**).
   - The declaration closure is 4 813 for `ask_sound_joint`, 4 857 for `ask_joint_answers_iff` and 4 911 for `ask_joint_repackage`.
   - `Cascade.ask` alone reaches 4 772 declarations across 105 modules, because its statement mentions `ask` and `ask` is defined over all thirteen settings.
   - The same mathematics stated at the dispatcher, `Cascade.Answer.jointRoutes_reply` / `_repackage`, reaches 1 089 / 1 148 declarations in 17 modules.

3. **One hypothesis set is stronger than it needs to be, and one definition has a redundant conjunct** (**proved**).
   - The *answer* half of `ask_joint_repackage` does not need its two hypotheses `hwf`, `hns`. Under `ConsEquiv` alone it holds **iff**, whenever the question has an adequate answer, the two inputs agree on `NeededSupplied` (`CE22.ask_joint_repackage_answers_iff`).
   - `hwf` and `hns` imply that condition (`CE22.neededSupplied_iff_of_repackage`).
   - The two hypotheses are needed for the *kind* half.
   - `JointAdequate`'s first conjunct, `JointCorrect`, follows from the other two (`CE22.jointAdequate_iff_relative`).

4. **The slot-free route costs the warrant something** (**computed** and **argued**).
   - The theorems about what the dispatcher answers depend on Book I's slot-free procedure and on the conservativity of the listed standard. This dependency comes through `slotAdequacy_of_progress`.
   - It accounts for 251 extra declarations, including 43 in `Form.Progress` and 76 in `Form.Adequacy`.
   - The statements do not mention the slot-free route. The registered route order requires the dependency.
   - The agreement theorem of the slot-free route repeats the argument that `slotAdequacy_of_progress` already makes (**proved**: `CE22.jointInquiry_agree_via_slotAdequacy`).

---

## 1. Provenance

| item | value |
|---|---|
| release / build | 1.0.1 / `1.0.1+lean4.36.0-1657eb89fad5eb75`, Lean 4.36.0 (commit 611c117b) |
| source archive sha256 | `aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2` |
| native manifest sha256 | `385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6` |
| reference index | `CASCADE-REF-INDEX-1`, generated 2026-12-07T20:33:22Z (served; 23 580 own constants) |
| research memory head | `47702ed5deb126b539227f40681196b93b86426a` (1 538 records) |
| workspace | `ce22-ec8a35`, branch `lab/ce22-ec8a35`, head at creation `597c53f3…`, unpublished |
| files read (sha256) | `LEAN/Cascade/Ask.lean` `3008777c…`; `LEAN/Cascade/Answer/Joint.lean` `f86a86bf…`; `LEAN/Form/JointPotential.lean` `9f9db672…`; `LEAN/Cascade/Answer/Readings.lean` `5663cd9e…` |

## 2. Declarations (the spine; the full list is in `structure.json`)

| layer | declaration | role |
|---|---|---|
| entry | `Cascade.ask` (Ask.lean 247–249) | `askWith AskPolicy.default`; a `match` over 13 settings |
| entry | `Cascade.ask_sound_joint` (382–383) | target: an answer is `JointAdequate` |
| entry | `Cascade.ask_joint_answers_iff` (428–436) | target: answers ⇔ `NeededSupplied ∧ ∃ v, JointAdequate` |
| entry | `Cascade.ask_joint_repackage` (449–461) | target: under `ConsEquiv`, `hwf` and `hns`, the two presentations get the same answers and analyses of the same kind |
| entry | `Cascade.ask_joint_reply` (438–447) | **not a target, but the strongest joint theorem in the release** |
| entry | `Cascade.askWith_sound_joint` (327–329) | the soundness theorem for every policy, from `Setting.askWith_sound` |
| generic | `Cascade.Answer.Setting.askWith_sound` (Setting.lean 137–140), `dispatch` (Contract.lean 123–127), `dispatch_inherits` (153–161), `dispatch_sound` | the contract between routes and the dispatcher |
| joint-setting | `JointAsk`, `JointCorrect`, `JointAdequate`, `validateJoint`, `jointRoutes`, `Setting.joint` | the joint setting value |
| joint-setting | `jointExec` / `jointInquiry_agree` | route `joint/progress`: Book I's slot-free procedure |
| joint-setting | `jointSlotsExec` / `jointCompletionRelative_agree` / `_exact` | route `joint/completion-relative`: the analysis |
| joint-setting | `jointExec_slotAdequacy` | where the two routes' computations meet |
| joint-setting | `jointRoutes_reply` (Joint.lean 264–339), `jointRoutes_answers_iff`, `jointRoutes_repackage` | the same three facts at the dispatcher |
| analysis | `Form.Joint.JInput.slotAdequacy` (JointPotential.lean 1644–1666) | **the computation**: seven gates, a faithfulness test, an exact criterion |
| analysis | `NeededSupplied` (1207–1217) | the gates, as a structure of seven list and Bool equations |
| analysis | `slotAdequacy_supplied`, `_sound` (1733–1759), `_complete`, `_answers_iff` (1832–1840), `_decides` (1842–1846), `_repackage` (2036–2085), `_of_progress` | what licenses relying on the analysis |
| semantics | `crSpace`, `SuppliedRelative`, `CRAdequate`, `CRInvariant`, `ConsEquiv`, `jVerdict_eq`, `jVerdict_of_adequate` (498–501), `exists_adequate_iff` (503–511), `crSpace_agreeOn` | the meaning of "adequate" |
| abstract | `Cascade.Answer.Readings.Space`, `.invariant_iff`, `.invariant_of_verdicts` | a reading space in general, and its exact criterion |

**Upward (computed).** `trace_dependencies(used_by, transitive=true)` returns **0 users** for each of the three targets. The result is complete over 23 580 own constants. The three are leaves of the compiled library: public-facing statements that nothing else in Cascade builds on.

- The direct users of the chokepoint `jointRoutes_reply` are `jointRoutes_answers_iff`, `jointRoutes_repackage` and `ask_joint_reply`.
- `JointAdequate` has 19 direct users. Notably, `ask_joint_repackage` uses it in its proof but not in its statement.

## 3. Reproduce

Every call below passes `commission="CE-22", participant_id="investigator-2"`.

- `inspect_definition(name)` for each declaration in the table above, for statement and proof references (`type_refs` / `value_refs`) and line numbers.
- `source_read(path="LEAN/Cascade/Ask.lean" | "LEAN/Cascade/Answer/Joint.lean" | "LEAN/Form/JointPotential.lean" (1–500, 1640–2036, 2085–2213) | "LEAN/Cascade/Answer/Readings.lean" (1–260))` for proof texts.
- `trace_dependencies(name, direction="used_by", transitive=true)` for the three targets, `jointRoutes_reply` and `JointAdequate`.
- `trace_dependencies(name, direction="uses", transitive=true, limit=1)` for the counts in §5. With `limit=6000` it returns the full lists for `Cascade.ask`, `ask_joint_repackage`, `jointRoutes_reply` and `jointCompletionRelative_agree`. I compared those lists by set difference.
- `lean_check(workspace="ce22-ec8a35", files=["ce22/JointAsk.lean"])` returned check `22524671e4b9425f849bd028f88238e6`: ok, 11 declarations, axioms `propext`, `Classical.choice`, `Quot.sound`.

## 4. Interpretation

**§1 Computation and warrant: two spines and where they meet** (**proved**: every step is a release theorem or an `rfl`).

- **Computation.** The spine is `ask (.joint a)` → `askWith AskPolicy.default` → `AskSetting.joint.ask` → `Setting.joint.askWith ()` → `dispatch validateJoint jointRoutes a`. That this whole chain is definitional is `Cascade.ask_joint`, which is `rfl`.
  - The dispatcher validates `J.wf && J.qOK q`.
  - It then tries `joint/progress`, which runs `jointExec`, i.e. `Form.Joint.JInput.progress`. This applies only when the constraints use no domain slot.
  - It then tries `joint/completion-relative`, which runs `jointSlotsExec`, i.e. `slotAdequacy`, on every question.
  - `slotAdequacy` is a cascade of checks, in order:
    1. Malformed?
    2. Needs from no slot?
    3. A needed meaning missing?
    4. A needed contract missing?
    5. A needed contract unusable?
    6. Needed type content missing?
    7. Unfaithful?
    8. Contested answers?
    9. Otherwise `adequate (Verdict.ofPoss possibleP)`.

    Its cost is an expansion that is exponential in the slot instances read. No allowance applies (**supplied**, module doc; **unmeasured** here).
- **Warrant.** Two different warrants run upward.
  - (a) **Soundness** goes through the generic contract. Each `Route` carries an `agree` field; `jointInquiry_agree` and `jointCompletionRelative_agree` fill those fields. `dispatch_sound` uses them, `Setting.askWith_sound` instantiates it, then `askWith_sound_joint`, then `ask_sound_joint`. Nothing joint-specific happens above the two `agree` fields.
  - (b) **Exactness** (the two `iff` theorems and repackaging) goes through `jointRoutes_reply`. That theorem relates *any* answer of the dispatcher to `slotAdequacy = adequate v`. For answers from `joint/progress` it does so through `jointExec_slotAdequacy`, i.e. `slotAdequacy_of_progress`.
- **Where they meet.** The two spines meet at `jointExec_slotAdequacy` / `slotAdequacy_of_progress`. There the slot-free computation is shown to agree with the analysis. That is the only place where knowing what Book I's procedure *computes* is needed for a claim about the joint branch.

**§2 The meeting point is a theorem about computations, not about meaning** (**proved**, argued reading). `slotAdequacy_of_progress` says that wherever `progress` reaches `v`, `slotAdequacy` reaches `v` too. It is proved semantically: progress's verdict is shown to satisfy `NeededSupplied` (through `neededSupplied_of_supplied ∘ supplied_of_entry`), `SuppliedRelative` and `CRAdequate`; then `slotAdequacy_complete` applies. So the computational agreement is derived from completeness of the analysis plus soundness of progress. It is not derived by comparing the two procedures step by step.

**§3 Obligations, and who discharges them.**

- `ask_sound_joint`: the only hypothesis is that `ask` returned an answer. It is discharged by running the computation (**argued**).
- `ask_joint_answers_iff`: there is nothing to discharge. `NeededSupplied` appears as a *conclusion condition*. It is exactly "the analysis passed its supply gates" (`CE22.neededSupplied_iff_past_gates`, **proved**), and its fields are the gates' own list and Bool tests. Nobody proves it by hand: the computation decides it.
  - Its *semantic* content lies in `mem_neededInsts`, `Needed`, `Essential`. That is, which instances are needed is defined by meaning and decided by the same expansion (**supplied**, module doc and card t72pqxzb).
  - `wf ∧ qOK` is discharged automatically by `validateJoint`.
- `ask_joint_repackage` carries three hypotheses:
  - `ConsEquiv` is a semantic universal over situations and readings, so the caller discharges it by hand. The release demos do it with `simp`/`tauto` after `intro s _ σ`. `consEquiv_of` gives it from the frame-free form.
  - `hwf` and `hns` are decidable Bool and list equations, so evaluation or `decide` discharges them.

**§4 Which hypotheses and dependencies are needed, as opposed to merely used.**

- (a) **`JointCorrect` in `JointAdequate`: not needed** (**proved**, `CE22.jointAdequate_iff_relative`, via `jVerdict_of_adequate`). The module doc remarks that `SuppliedRelative` "is not idle". That remark is about the *second* conjunct and stays true: without it, `CRAdequate` holds vacuously when no reading is relative.
- (b) **`hwf` and `hns` are not needed for the answer half of `ask_joint_repackage`** (**proved**, `CE22.ask_joint_repackage_answers_iff`). Under `ConsEquiv` the exact condition is "∃ adequate v → (NeededSupplied J' ↔ NeededSupplied J)". They are needed for the *kind* half. The release's demos `malformed_written_form`, `membership_written_form` and `role_written_form` witness each one failing (**supplied** in the docstring; `malformed_written_form` and `membership_written_form` read here). That the weakened hypothesis is *strictly* weaker, i.e. that some pair satisfies it but not `hwf`, is **argued** only. Two refusals at different early gates would do (O1).
- (c) **The slot-free route's theory is needed by the exactness theorems as they stand** (**argued**).
  - In `ask_joint_answers_iff (⇒)`, an answer may come from `joint/progress`. To conclude `NeededSupplied` and adequacy one must know that progress's answers have both properties. Any proof must use `progress_suppliedRelative`, `progress_crAdequate` and `neededSupplied_of_supplied ∘ supplied_of_entry`, or equivalents.
  - The (⇐) direction of `jointRoutes_reply` also uses it, through `jointExec_slotAdequacy`. When progress answers first, its answer has to be shown equal to the analysis'.
  - These rest on the listed standard of `Form.JointSlots` (`crAdequate_iff_listed`) and on `Form.Progress`.
  - This is a necessity *of the registry [progress, completion-relative]*, not of the statement. With the completion-relative route registered alone, `dispatch_inherits` leaves only `jointSlotsExec` answers, and `jointSlotsExec_answer_iff` together with `slotAdequacy_supplied` / `_sound` / `_complete` settles both directions (**argued**; not formalized).
- (d) **`NeededSupplied` in `ask_joint_answers_iff`**: I conjecture it is not implied by "∃ v, JointAdequate". The name `missing_meaning_reads_false` suggests that a missing meaning is read as false, so adequacy can hold while the gate fails. No witness was built (O2).

**§5 Packaging** (**computed** counts; **argued** reading).

The counts are own-module declarations reached through types and values, with the external constants after the slash:

| declaration | closure |
|---|---|
| `Cascade.ask` | 4 772 / 1 469 |
| `ask_sound_joint` | 4 813 / 1 469 |
| `ask_joint_answers_iff` | 4 857 / 1 474 |
| `ask_joint_repackage` | 4 911 / 1 475 |
| `jointRoutes_reply` | 1 089 / 596 |
| `jointRoutes_repackage` | 1 148 / 598 |
| `jointInquiry_agree` | 859 |
| `jointCompletionRelative_agree` | 838 |
| `slotAdequacy_decides` | 842 |
| `jointAdequate_repackage` | 316 |

- `ask_joint_repackage` reaches only **139** declarations outside `Cascade.ask`'s closure. `Cascade.ask`'s closure spans 105 modules, including `Combined.Public`, `Ops.Certified`, `Cascade.Reference.*`, `Cascade.Standin.*` and `Prep.*`. `jointRoutes_reply`'s closure spans 17.
- The roughly 3 700 extra declarations of the `ask`-level statements come from their statements' mention of `Cascade.ask`, whose definition ranges over every setting. That is packaging, not mathematical need. The same facts hold of `dispatch validateJoint jointRoutes` (equal to `askIn Setting.joint` by `rfl`), whose closure is about 1 100.
- Of `jointRoutes_reply`'s 1 089, **251** are absent from `jointCompletionRelative_agree`'s closure. By module they are `Form.Adequacy` 76, `Form.Progress` 43, `Form.JointSlots` 27, `Cascade.Verdict` 27, `Cascade.Answer.Contract` 27, `Form.JointPotential` 24, `Cascade.Answer.Joint` 13, `Form.Joint` 12 and `Cascade.Answer.Readings` 2. They are the slot-free route plus the dispatcher (§4c).

These are *declaration* closures. They are not module import closures, which I did not compute. They say nothing about proof-checking or run time.

## 5. Coverage

- Experimental Lean and workspaces are in no reference index, so my `ce22/JointAsk.lean` has no computed closure. Its edges are the proof texts in the file.
- Mathlib internals are leaves (`external_count`).
- Line numbers are given only where `inspect_definition` printed them. Several `inspect_definition` calls timed out ("timed out after 60s"), and I read those declarations with `source_read` instead.
- Extracted edges whose `call` is `source_read` were read from proof text. They are not compiled references, although each names a declaration that the compiled `value_refs` of its user would list.
- `dispatch_sound` and `tryRoutes_inherits` were not opened.
- I did not search the BOOK text or the generated docs exhaustively for citations of the targets. A `search` for `ask_joint_repackage` found only the declaration.
- Timings, i.e. observed performance, were not measured.

## 6. Findings

**F1 (COMPARE): the three targets and `ask_joint_reply` share one argument** (**proved**).

- `CE22.ask_joint_answered_iff`: `(∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v`. It is proved from `ask_joint_reply.1` plus `slotAdequacy_supplied`, `_sound` and `_complete` and `Space.invariant_of_verdicts`. Both targets follow from it in one line each.
- The **first inference that does not transfer** to the release's soundness proof is the use of `ask_joint_reply`. The release instead proves soundness generically, from the routes' `agree` fields, without any exactness.
- What a common formulation gains: one statement per setting that is exact pointwise. What it must keep: the generic soundness route, which is what makes soundness uniform across 13 settings (card `bc8kc7tv` asks for that division). So both routes should stay. The pointwise iff is *added*, not substituted.

**F2 (CRITIQUE): a redundant conjunct.** `JointAdequate a v ↔ SuppliedRelative ∧ CRAdequate v` (**proved**).

- Alternative: keep the definition as it is. Its first conjunct is the reader's anchor: "the answer is the verdict under the supplied meanings". Add the lemma, and say in the docstring that the first conjunct is implied.
- Consequence: nothing would need re-proving. The exposed dependents are the 19 direct users of `JointAdequate`, and all of them are unaffected.
- The distinction that must survive: `JointCorrect` alone is *not* adequacy. Dropping `SuppliedRelative` would make `CRAdequate` vacuous.

**F3 (CRITIQUE): the slot-free route's agreement repeats an argument.**

- `jointInquiry_agree` uses the four `progress_*` facts directly. `slotAdequacy_of_progress` uses the same four and then `slotAdequacy_complete`.
- `CE22.jointInquiry_agree_via_slotAdequacy` (**proved**) obtains the first from the second and `jointCompletionRelative_agree`.
- The gain is one argument instead of two. The declaration closure does not shrink, because the progress facts are needed either way (§4c).
- "No change" is also defensible, since the direct proof keeps the route's agreement independent of the analysis. I recommend at most a docstring cross-reference.

**F4 (CRITIQUE): the hypotheses of `ask_joint_repackage` couple two claims.**

- The theorem states the answer half and the kind half under one hypothesis set.
- **Alternative**: split it.
  - (i) The answer half under `ConsEquiv` and `hsup : NeededSupplied J' ↔ NeededSupplied J`. This is `CE22.ask_joint_repackage_answers`, whose exact form is `_answers_iff`. Its proof runs through the docstring's *semantic* route: `jointAdequate_repackage` plus exactness. It needs none of `slotAdequacy_repackage` / `repackageAgree_of`, the 12-hypothesis congruence lemma.
  - (ii) The kind half as it stands.
- **Consequences**: no dependent is exposed (the targets have 0 users). `hwf ∧ hns → hsup` is **proved** (`CE22.neededSupplied_iff_of_repackage`), so every present use of (i) still applies.
- **The distinction to keep**: card t72pqxzb says `hwf`/`hns` are "necessary and sufficient for responses of the same kind". That remains right for *kinds* and must not be carried over to *answers*.
- **Reversal**: the docstring presents the result as following from `jointAdequate_repackage`. The proof actually goes through the procedure. I now supply a derivation in the semantic direction, so the reversal is grounded.

**F5 (CRITIQUE): "a refusal of the same kind" is a claim about the analysis, not about the reply** (**argued** from the definitions).

- The kind half of `ask_joint_repackage` compares the kinds of `slotAdequacy` outcomes. It does not compare the `Refusal` values.
- `jointSlotsDecline` sends `blocked`, `noContract`, `unusableContract`, `unfaithful` and `unresolvedMeaning` all to `Decline.missingMeaning`. The kind appears only in the message string.
- `ask_joint_reply.2` leaves the decline of `joint/progress` unconstrained (`∃ d`). Two equivalent presentations can therefore get refusal *values* that differ in both entries.
- **Alternative**: a reply-level statement (O3). Until one exists, a reader must compose `ask_joint_reply.2` with `slotAdequacy_repackage` by hand.

**F6 (APPLY): entry points.** These are the smallest found by the search in §5 among the listed alternatives. None is proved minimal.

| objective | entry point | declaration closure | spares |
|---|---|---|---|
| run the joint branch and trust its verdict | `Cascade.Answer.dispatch validateJoint jointRoutes` with `jointRoutes_reply` | 1 089 | the other 12 settings (≈3 700 declarations) |
| decide adequacy only (no dispatcher, no Book I route) | `Form.Joint.JInput.slotAdequacy` with `slotAdequacy_sound` / `_complete` / `_decides` / `_supplied` | ≈840 | `Form.Progress`, most of `Form.Adequacy`, the routes |
| reason about adequacy semantically (no procedure) | `JointAdequate`, `crSpace`, `Readings.Space`, `jointAdequate_repackage`, `exists_adequate_iff` | 316 | the procedure and the expansion |

- **Assumptions to discharge.**
  - Inputs must be supplied: meanings and contracts at the needed instances, and type content. Validation decides `wf`/`qOK`, and the gates decide `NeededSupplied`.
  - For a presentation-invariance claim, `ConsEquiv` must be proved by hand.
- **Computational work.** The expansion is exponential in the slot instances read, and no allowance stops it (**supplied**). Performance is **unmeasured**.

## 7. Openings

- **O1.** Show that `CE22.ask_joint_repackage_answers` applies strictly beyond `ask_joint_repackage`: build `J`, `cs` with `ConsEquiv`, both `NeededSupplied` false, and `J'.wf ≠ J.wf`. A candidate is a list that is already blocked by `nonSlotNeeds`, against the same list plus a malformed conjunct, modelled on `Form.JointPotentialDemo.cMem` and `cMal` over one base input.
- **O2.** Show that `NeededSupplied` is not redundant in `ask_joint_answers_iff`: find `(J,q)` with `¬ J.NeededSupplied q ∧ ∃ v, JointAdequate ⟨J,q⟩ v`. Candidates are `JnoS` with `Form.JointSlotsDemo.qAttr`, which `needed_supply_refused` shows blocked, together with `missing_meaning_reads_false`.
- **O3.** A reply-level repackaging statement: under `ConsEquiv`, `hwf` and `hns`, if both replies are refusals then their `completionRelative` declines are `jointSlotsDecline` of outcomes related by `RepackageAgree`. Alternatively, a function `Refusal JointRoute → Option SlotAdqKind` and a proof that it recovers the kind.
- **O4.** Does the joint branch need `Form.JointSlots`' conservativity (`crAdequate_iff_listed`)? It does so only through `progress_crAdequate`. A direct proof that progress's verdicts are CR-adequate, without the listed standard, would remove `Form.JointSlots` from the warrant of the joint branch. The open question is whether such a proof exists.

## 8. Directions

### Teacher

- **Route.**
  1. Start at the abstract layer, `Readings.Space`. Cover `Relative`, `Invariant`, `Possible`, `Forced` and the exact criterion `invariant_iff`. This idea carries the rest.
  2. Then `crSpace`, the joint instance: stratum `Potential`, `WithinEss` at essential instances, `ConsUnder`, `jAnsS`. Then the three predicates `SuppliedRelative`, `CRAdequate`, `JointAdequate`, and `jVerdict_eq` ("the supplied verdict is one reading's verdict").
  3. Then the computation `slotAdequacy`, drawn as a ladder of gates.
  4. Then its four guarantees: `_supplied`, `_sound`, `_complete`, `_decides`.
  5. Then the dispatcher with two routes, and the meeting point `slotAdequacy_of_progress`.
  6. Last, `ask`, a thin wrapper.
- **Draw two spines.**
  - Computation, in `structure.json`: E4 → E61 → E56/E57 → E53/E55 → E59/E58, then `slotAdequacy`'s body edges E102–E113.
  - Warrant for soundness: E52/E54 (the `agree` fields) → E49/E50 → E10 → E6 → E3.
  - Warrant for exactness: E15 → E20/E21 → E22–E27 → E45, plus E28–E35.
  - All of these arrows are extracted. The arrows "agrees with" (I4) and "generalizes" (I5–I7) are interpreted. Draw the two kinds differently.
- **Examples.**
  - `Form.JointPotentialDemo.supply_needed_not_written`: `cJoined` and `cIdle` are equivalent, both are adequate with *determined yes*, and `T` has no meaning. This shows "needed" is semantic.
  - `Form.JointPotentialDemo.malformed_written_form`: an equivalent list with a malformed conjunct is refused. This shows why repackaging needs a well-formedness hypothesis.
- **Where the picture misleads.**
  - Closure size (§5): `ask`'s 4 800 declarations are packaging.
  - The "kind of refusal" (F5) is a kind of analysis.
  - The word "essential" (objection card `b27te9rw`): single-flip sensitivity is "relevant" in the premises-as-coordinates reading.
  - Which route answers may differ between equivalent presentations. The verdict may not.

### Formalizer

Each item below says what to prove and what counts as done.

1. Promote `CE22.ask_joint_answered_iff` (statement in `ce22/JointAsk.lean`) into `Cascade.Ask`, next to `ask_joint_reply`. Done when the existing proofs of `ask_sound_joint` and `ask_joint_answers_iff` still elaborate unchanged, and the new theorem elaborates.
2. Add `Cascade.Answer.jointAdequate_iff_relative : JointAdequate a v ↔ a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v` (proof in the workspace file).
3. Add `Cascade.ask_joint_repackage_answers` with hypotheses `(h : J.ConsEquiv cs) (hsup : ({J with constraints := cs}).NeededSupplied q ↔ J.NeededSupplied q)`, together with the exact form `_answers_iff`.
4. O1, O2, O3 as stated. O1 and O2 are concrete `decide`-style witnesses in the manner of `Form.JointPotentialDemo`. O3 is a theorem about `Refusal JointRoute`.
5. O4 is a question: prove `progress q = .verdict v → CRAdequate q v` without `crAdequate_iff_listed`, or explain why the listed standard is the natural bridge.

### Archivist (DIGEST)

1. **Relate as instance.** Cards `ksn8c2we` (public entry) and `t72pqxzb` (representation independence and needed supply) should record two things: that `ask_sound_joint` and `ask_joint_answers_iff` are corollaries of `ask_joint_reply` plus `slotAdequacy_{supplied,sound,complete}`; and the pointwise form (F1).
   - Lean evidence: `ce22/JointAsk.lean` in `ce22-ec8a35`, check `22524671…`. **The workspace is unpublished**, so a carry-over needs a published copy or a release theorem.
   - Do not merge the generic soundness route into the joint exactness route. Card `bc8kc7tv` depends on the generic division.
2. **Disambiguate in t72pqxzb.** "Two more hypotheses are necessary and sufficient for responses of the same kind" is right for kinds. For answers the exact condition is F4 / `CE22.ask_joint_repackage_answers_iff`. Record both and keep them separate.
3. **Record the ground of `ask_joint_repackage` as it is proved** (`slotAdequacy_repackage`, through `jointRoutes_repackage`), and the alternative semantic ground (`jointAdequate_repackage` plus exactness) as a second derivation. This is not a replacement.
4. **Do not simplify** `JointAdequate` to "`SuppliedRelative ∧ CRAdequate`" in any card without the note that `JointCorrect` is implied *given* `SuppliedRelative`, and that `SuppliedRelative` is what prevents vacuity.
5. **A note on chokepoints** (optional): `jointRoutes_reply` and `slotAdequacy_of_progress`.

### Lexicographer

- "Kind of refusal" (Ask.lean docstring of `ask_joint_repackage`, module doc lines on joint questions) is read as the kind of the `slotAdequacy` outcome, not as the `Decline` constructor of the reply (F5).
- "Adequate" names two things: `JointAdequate` (three conjuncts) and `CRAdequate` (one).
- "Needed" and "essential" are both at issue (objection `b27te9rw`).

### Critic

Three claims to attack independently:

- (a) "Under `ConsEquiv`, `ask` answers equivalent joint presentations alike iff, whenever an adequate answer exists, they agree on `NeededSupplied`" (`CE22.ask_joint_repackage_answers_iff`).
- (b) "The exactness theorems of the joint branch need the theory of Book I's slot-free route only because of the registered route order" (§4c).
- (c) "`NeededSupplied` is not implied by the existence of an adequate verdict" (O2, a conjecture).

### Investigator

Use F6.

- If your application needs only "is this verdict licensed?", use `slotAdequacy` with `slotAdequacy_eq_adequate_iff` (in the workspace file) or `slotAdequacy_sound` / `_decides`. You carry about 840 declarations, and every check is decided for you except `ConsEquiv`.
- If you want presentation independence, prove `ConsEquiv` yourself and use `jointAdequate_repackage` (316) for the semantic statement. For the procedure's answers, use `CE22.ask_joint_repackage_answers`.
- Budget for exponential work. No allowance applies.

## 9. Lean written (`ce22/JointAsk.lean`)

`lean_check` result: **ok**, check `22524671e4b9425f849bd028f88238e6`, 11 declarations, axioms `Quot.sound`, `Classical.choice`, `propext`. File sha256 `782e3b09…8931`, build `1.0.1+lean4.36.0-1657eb89fad5eb75`.

| # | theorem | content |
|---|---|---|
| 1 | `CE22.jointAdequate_iff_relative` | `JointCorrect` is redundant in `JointAdequate` |
| — | `CE22.slotAdequacy_eq_adequate_iff` | `slotAdequacy = adequate v ↔ NeededSupplied ∧ JointAdequate v` |
| 2 | `CE22.ask_joint_answered_iff` | the pointwise exactness of the joint branch |
| 3 | `CE22.ask_sound_joint'` | `ask_sound_joint` as a corollary of 2 |
| 4 | `CE22.ask_joint_answers_iff'` | `ask_joint_answers_iff` as a corollary of 2 |
| 5 | `CE22.ask_joint_repackage_answers_iff` | the answer half of repackaging, exactly |
| 5′ | `CE22.ask_joint_repackage_answers` | the answer half with the single hypothesis `hsup` |
| 6 | `CE22.jointInquiry_agree_via_slotAdequacy` | the slot-free route's agreement, through the analysis |
| 7 | `CE22.neededSupplied_iff_past_gates` | `NeededSupplied` ⇔ the outcome is `unfaithful`, `unresolvedMeaning` or `adequate` |
| 8 | `CE22.neededSupplied_iff_of_repackage` | `hwf ∧ hns ∧ ConsEquiv → hsup` |

Nothing was published, recorded or filed: no records, no bank draws, no return.
