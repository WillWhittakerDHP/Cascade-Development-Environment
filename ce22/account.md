# The joint branch of `Cascade.ask`: what it rests on, what rests on it

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Workspace `ce22-3527db`, files under `ce22/`.

**Status.** This is an investigator's account. It has not had independent review or case-bank draws, so its findings are provisional in Cascade's sense. Every claim is marked with its warrant:

- **[build]**: read from the compiled build (`inspect_definition` or `trace_dependencies`); not a fresh proof check.
- **[checked]**: proved by me in `ce22/*.lean`; `lean_check` passed.
- **[architect]**: established by the dispatched structural specialist; marked "scratch" where its Lean was not saved.
- **[argued]**: an argument without a proof.

---

## 0. Files and the schema of `structure.json`

| file | content |
|---|---|
| `ce22/account.md` | this account |
| `ce22/structure.json` | machine-readable structure (schema below) |
| `ce22/JointBranch.lean` | proposals P1–P5. `lean_check` ok: 0 errors, 0 warnings, 9 declarations, axioms {propext, Classical.choice, Quot.sound}, check `b58dd53f…` |
| `ce22/JointBranchRepackage.lean` | proposals P6–P10, imports the file above. `lean_check` ok: 0 errors, 0 warnings, 8 declarations, same axioms, check `8effff5d…` |
| `ce22/architect/form_joint_trace.{json,md}` | the architect's trace of the Form layer (an input to this account) |

**Schema `ce22-structure-1`.** The top-level keys are:

- **`nodes[]`**: `{name, layer, kind, loc, role?, statement?, axioms?, used_by?, target?}`.
  - `layer` is one of:
    - `L0_generic`: dispatcher and generic soundness.
    - `L1_entry`: `Cascade.Ask`.
    - `L2_answer`: `Cascade.Answer.Joint`.
    - `L3_form`: `Form.Joint.JInput`.
  - `target: true` marks the three commissioned theorems.
- **`edges[]`**: `{from, to, rel, where?}`, where `rel` is one of:
  - `proof_uses`: the proof term mentions the target.
  - `statement_uses`
  - `defined_by`: definition bodies.
  - `registers`: a route list.
  - `cites_in_doc`: docstring only; no compiled dependency.
  - `proposed_derivation`: CE-22 Lean, not in the release.

  `where` names the conjunct or field when an edge concerns only part of a declaration.
- **`proposals[]`**: the CE-22 declarations, with their files.
- **`lean_check`**: the check results.
- **`claims[]`**: findings F1–F10, each with `status` ∈ {`lean_checked`, `read_from_build`, `lean_checked_by_architect_scratch`, `argued`}.

The claim ids in `structure.json` do not match the finding numbers in this account. F1–F7 cover the same findings in both. Then `structure.json` F8 (`adequate_of_kind`) is the last part of account F5, `structure.json` F9 (demos) is account F8, and `structure.json` F10 (the per-verdict form) is the second half of account F2. Account F9 (docs versus code) appears in `structure.json` only as the `cites_in_doc` edge.

One labelling caveat. I give `ask_sound_joint` `proof_uses` edges to the two route `agree` lemmas. In the compiled term those lemmas are reached through the *definition* `Setting.joint` (its `registry`), not named in the proof. That indirect reach is why the theorem carries `Classical.choice` while the generic `Setting.askWith_sound` carries only `propext`.

---

## 1. The object in one paragraph (for the teacher)

`Cascade.ask` takes a question tagged by its setting. A **joint** question `a : JointAsk` has two parts:

- `J : Form.Joint.JInput`: an open presentation with descriptions, typed accounts, attributed reports, a constraint list, and supplied meanings and contracts for domain words ("slots").
- `q : Form.Joint.JQ`.

The reply is `.joint o`, where `o` is either `answered v r` (a verdict `v` with a route `r`) or `refused rf`. The intended correctness is **`JointAdequate a v`**, which has three parts:

1. `v` is the joint verdict under the supplied meanings.
2. Those meanings stay within their contracts wherever it matters on the potential-admission stratum (`SuppliedRelative`).
3. Every completion-relative reading of the slots gives the same `v` (`CRAdequate`).

The three theorems of the branch say three things about this:

- **`ask_sound_joint`.** If `ask` answers `v`, then `v` is adequate.
- **`ask_joint_answers_iff`.** `ask` answers *some* verdict iff two things hold:
  - The question's **needed supplies** are in place (`NeededSupplied`): well-formedness, the needs that come from no slot (judged as written), and a meaning, a contract and type content at every slot instance that is *essential* on the stratum.
  - Some adequate verdict exists.

  So the only reason an adequate question is refused is a missing needed supply.
- **`ask_joint_repackage`.** Rewriting the constraint list into an equivalent one changes nothing about which verdict is answered, and nothing about the kind of analysis outcome. "Equivalent" means `ConsEquiv`: the two lists hold together under every valuation of the slot instances. The rewrite must keep well-formedness and must keep whether the non-slot needs are empty.

---

## 2. The dependency structure

```
L1  ask_sound_joint ─────────▶ askWith_sound_joint ──▶ Setting.askWith_sound ──▶ dispatch_sound      (L0, generic)
                                         (S := Setting.joint; content = the routes' agree fields)
                                         ├─ jointInquiry_agree ──▶ progress_verdict_iff, progress_reaches,
                                         │                         progress_suppliedRelative, progress_crAdequate   (L3)
                                         └─ jointCompletionRelative_agree ──▶ slotAdequacy_sound                     (L3)

L1  ask_joint_answers_iff ──▶ jointRoutes_answers_iff ─┬─▶ jointCompletionRelative_exact ──▶ slotAdequacy_decides, jVerdict_of_adequate
                                                       └─▶ jointRoutes_reply (HUB)
L1  ask_joint_reply ─────────────────────────────────────▶ jointRoutes_reply
L1  ask_joint_repackage ────▶ jointRoutes_repackage ───┬─▶ jointRoutes_reply (at both inputs)
                                                       └─▶ slotAdequacy_repackage (.adequate, .kind only)

    jointRoutes_reply ──▶ dispatch_inherits (L0), jointExec_slotAdequacy ──▶ slotAdequacy_of_progress,
                          slotAdequacy_supplied (validation passes), jointSlotsExec_decline

    jointAdequate_repackage ──▶ jVerdict_/suppliedRelative_/crAdequate_repackage        (NO USER in the release)
```

### 2.1 What rests on the three theorems

**Nothing [build].** `trace_dependencies used_by`, transitive and served from a complete index, finds no user in Cascade's own modules for any of the three, nor for `jointAdequate_repackage`. They are terminal guarantees of the public entry.

The only places they appear outside compiled code are:

- docstrings and the module doc of `Cascade/Ask.lean`;
- research card `ksn8c2we` (the public entry);
- the cards it relies on, `t72pqxzb` (Book I §14.4–14.5) and `af3k9nqr`.

`askScoped` sends joint questions to `.notOffered (ask q)`, so it uses `ask` but none of these theorems.

### 2.2 Two independent spines

The three theorems do **not** share a single foundation.

- **Soundness** (`ask_sound_joint`) is the generic theorem `Setting.askWith_sound`. That theorem holds for every setting value because every `Route` carries an `agree` proof. The joint-specific content is just those two `agree` fields: the slot-free route agrees by the Form theorems about `progress`, and the completion-relative route agrees by `slotAdequacy_sound`. It does not use `jointRoutes_reply`, `slotAdequacy_decides` or anything about `NeededSupplied`.
- **Exactness** (`ask_joint_answers_iff`) and **invariance** (`ask_joint_repackage`) both pass through the hub **`jointRoutes_reply`**. The hub says that a validated question is answered `v` iff `slotAdequacy = adequate v`, whichever route answers. Proving it needs three things:
  - the dispatcher's inheritance lemma;
  - the bridge `slotAdequacy_of_progress`: wherever the slot-free route answers, the completion-relative analysis answers the same;
  - `slotAdequacy_supplied`, to show validation does not refuse an adequate question.

**Consequence for a critic.** Soundness is robust to almost any change in the Form analysis, because it needs only that each route's answers be adequate. The other two theorems are tied to the exact shape of `slotAdequacy` and to the bridge between the two routes.

### 2.3 The Form layer (from the architect's trace, which I spot-checked)

The architect read `NeededSupplied` from `Form/JointPotential.lean`, lines 1207–1217. It is a structure with seven fields. The first two below combine into one gate test; the other five are one test each, so together they are **exactly the six gate tests of `slotAdequacy`, in order** [build]:

| field | content | invariant under `ConsEquiv`? |
|---|---|---|
| `wf` | the declarations are well formed; this checks `constraints.all fmlOK` | no, read **as written** |
| `qok` | `qOK q`; does not read the constraints | yes, by `rfl` |
| `nonSlot` | `nonSlotNeeds q = []`; read syntactically from the constraint atoms | no, read **as written** |
| `meanings` | `neededMeanings q = []` | yes: filters over `Needed` instances, and `Needed` is invariant by `needed_repackage` |
| `contracts` | `neededUncontracted q = []` | yes, same reason |
| `usable` | `neededUnusable q = []` | yes, same reason |
| `types` | `neededTypeContent q = []` | yes, same reason |

These two written-form fields are exactly why `ask_joint_repackage` carries `hwf` and `hns` beyond `ConsEquiv`. The adequacy semantics needs none of them: `jointAdequate_repackage` assumes only `ConsEquiv`.

**`ConsEquiv`** (lines 201–204) reads:

`∀ s, J.Frame s → ∀ σ, (∀ c ∈ J.constraints, jholdsS s σ c) ↔ (∀ c ∈ cs, jholdsS s σ c)`

Here σ ranges over all slot valuations, **not only those that respect the contracts**. So equivalence is stronger than contract-relative equivalence, which is the conservative choice [architect, build].

---

## 3. Findings (for the critic and the archivist)

**F1. The branch is a set of leaves [build].** No release declaration consumes the three theorems. Changing their form has no downstream cost inside Cascade. The only costs are docs and card `ksn8c2we`, whose text paraphrases them.

**F2. Soundness and exactness have different warrants [build].** See §2.2. A reader who takes `ask_joint_answers_iff` to "contain" soundness is wrong about the proofs: the iff mentions only that *some* adequate `v` exists, and does not tie the answered verdict to it. Tying them takes soundness plus functionality of `JointAdequate`. I proved that combination:

- **P3 `CE22.ask_joint_answers_with_iff` [checked]:** `(∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v`.

This per-verdict form is the statement an application wants, and the release lacks it. The same gap exists one layer down:

- `slotAdequacy_decides` binds two **independent** `v`s.
- The per-verdict form `slotAdequacy q = .adequate v ↔ NeededSupplied ∧ SuppliedRelative ∧ CRAdequate q v` is missing [architect, proved in scratch].

**F3. The joint branch ignores the policy, but the theorems are stated only for the default policy [checked].**

- **P1 `CE22.askWith_joint_policy`:** `askWith p (.joint a) = ask (.joint a)`, by `rfl`. `AskSetting.joint` maps every policy to `()`.
- `askWith_sound_joint` already exists for every `p`, but `ask_joint_answers_iff`, `ask_joint_reply` and `ask_joint_repackage` exist only for `ask`. **P4 `CE22.askWith_joint_answers_iff`** shows the generalization is free.
- I recommend stating P1 in the release, so that a caller using `askWith` knows the joint theorems apply.

**F4. The slot-free route never changes which verdicts are answered [checked].**

- **P5 `CE22.jointRoutes_progress_redundant`:** dispatching through `[joint/progress, joint/completion-relative]` answers `v` iff dispatching through `[joint/completion-relative]` alone does.
- So `joint/progress` affects only the route label in the reply, and presumably cost. The release's docs say "which route answers may differ; the verdict may not", which is consistent.
- But no theorem *states* that the registry could be cut to one route, and no theorem says what the first route buys.
  - The release has only a module-doc remark, which I have **not checked**: that the completion-relative route's expansion is exponential and has no allowance.
  - `progress` is not a cheaper certificate of anything new: `jointExec_slotAdequacy` shows its answers are a subset of the analysis's.
  - The demo `jbq_routes` shows the subset is strict: `progress` refuses (`unresolvedMeaning`) where `slotAdequacy` answers.
- Open: a cost theorem that would justify keeping the first route (card `m8mktjz8`, "The cost of joint adequacy", is the nearest record).

**F5. `ask_joint_repackage` states less than its docstring suggests, and less than it could [build, checked].**

- *What it exports.* Its second conjunct is only `(slotAdequacy' q).kind = (slotAdequacy q).kind`. The docstring adds "with the same culprits, contested answers and latitude as sets". That holds, but only in the cited Form theorem's `RepackageAgree`, whose `culprits` and `latitude` fields the ask-level theorem drops. **P9 `CE22.ask_joint_repackage_full`** restates the full agreement at the entry.
- *It is about the analysis, not the reply.* Saying that a refusal by `ask` carries those culprits needs `ask_joint_reply`'s second conjunct, and that conjunct needs `validateJoint a = none`. A teacher should not say "`ask` refuses for the same reasons" without that link.
- *Its two conjuncts are one fact.* **P10 `CE22.adequate_of_kind`** shows `RepackageAgree.adequate` follows from `.kind`, because the kind of an adequate outcome carries its verdict. So the answer half of `ask_joint_repackage` is kind equality transported through `jointRoutes_reply`.

**F6. The semantic invariance theorem is orphaned. With one missing lemma, the ask-level invariance can be derived from it [checked].**

- `Answer.jointAdequate_repackage` (`ConsEquiv cs → JointAdequate' v ↔ JointAdequate v`) has no compiled user. The release proves the ask-level statement through the *procedure* instead (`slotAdequacy_repackage`).
- The missing link is that the needed-supply gate is itself representation independent. I proved:
  - **P6 `CE22.neededSupplied_iff_pastGate`:** `NeededSupplied q` iff the analysis gets past its supply gate, i.e. its kind is `unfaithful`, `unresolvedMeaning` or `adequate _`. The proof uses `slotAdequacy_supplied` and `slotAdequacy_needs_supply`.
  - **P7 `CE22.neededSupplied_repackage`:** under `ConsEquiv`, `hwf` and `hns`, `NeededSupplied' ↔ NeededSupplied`.
  - **P8 `CE22.ask_joint_repackage_semantic`:** the answer half of `ask_joint_repackage`, as `ask_joint_answers_with_iff` ∘ (`neededSupplied_repackage` ∧ `jointAdequate_repackage`).
- This makes visible what was hidden: **`hwf` and `hns` are needed only for the gate, never for adequacy.**
- Honest limit: P7 still goes through `slotAdequacy_repackage.kind`. A purely semantic proof, from `needed_repackage` and the list definitions, is a task for the formalizer (§5, item 4).
- The architect independently found and proved the same P6/P7 in scratch, so the result is reproduced.

**F7. The needed-supply hypothesis is exactly the gate [build].** `NeededSupplied` has one field per gate test of `slotAdequacy`. So `ask_joint_answers_iff` should be read this way: "on adequate questions, the only refusals are the six supply and form refusals". It is a statement about the procedure's design, not a semantic characterization of answerability. Two inputs with the same meaning can differ in `wf` or `nonSlot`.

**F8. The release demos isolate each written-form hypothesis only together with an unstated side condition [architect, scratch].**

- `malformed_written_form` shows that dropping `hwf` breaks the conclusion. But it does not state that `hns` holds in that example.
- `membership_written_form` shows the same for `hns`, but does not state that `wf` is equal.
- The architect proved both side conditions by `decide` in a scratch snippet that was not saved, so the isolation is real.
- **No Lean witness shows that `ConsEquiv` is needed given `hwf` and `hns`** [argued]: appending the constraint `ff` should give a well-formed list with the same non-slot needs and a different verdict.

**F9. Docs versus code, minor [build].** The module doc of `Cascade/Ask.lean` cites `Answer.jointAdequate_repackage` as the reason equivalent lists are answered alike. The compiled proof of `ask_joint_repackage` does not use it (§F6). The docstrings of `ask_joint_repackage` and `jointRoutes_repackage` cite the correct Form theorem.

---

## 4. For an investigator applying this mathematics

The smallest sound entry has three parts:

1. **To trust an answer:** use `ask_sound_joint`, or `askWith_sound_joint` under any policy. Nothing else is needed; it is the generic dispatcher soundness at `Setting.joint`.
2. **To know when you will get an answer:** use P3 (`ask_joint_answers_with_iff`). You must supply, as values in `J`:
   - well-formed declarations and question;
   - every non-slot need, as written: type content, typing entries and role bindings for the question and the constraints;
   - for each slot instance *needed* (essential at some member of the stratum), a meaning and a contract that instantiate, with type content for the memberships they read.

   Supplies off the needed instances are immaterial (card `t72pqxzb`: `supply_congr`, `slotAdequacy_supply_congr`).
3. **To normalize your constraints freely:** P8 or `ask_joint_repackage`. Any `ConsEquiv` rewrite is safe for answers, provided it introduces no malformed atom (`wf`) and does not change whether some non-slot need is unmet (`hns`). The cheapest way to guarantee both is to keep exactly the same set of atoms.

**Things you must carry yourself:**

- There is **no resource bound**: the completion-relative route expands slot instances exponentially, and no allowance applies (`joint` takes policy `Unit`).
- **Some refusals are conservative.** "Needed" is semantic but not contract-relative (`needed_not_contract_relative`, cited from card `t72pqxzb`; not re-read by me).
- **Route labels are not stable** under rewriting (F4/F5): do not key anything on `r`.

---

## 5. Missing results, specified (for the formalizer)

Items 1–3 are proved in `ce22/`; I propose them for the release.

1. `askWith_joint_policy : askWith p (.joint a) = ask (.joint a)`, and the `askWith` forms of `ask_joint_answers_iff`, `ask_joint_reply` and `ask_joint_repackage` (P1, P4).
2. Per-verdict characterizations:
   - at the entry: `ask_joint_answers_with_iff` (P3);
   - in Form: `slotAdequacy_eq_adequate_iff : slotAdequacy q = .adequate v ↔ NeededSupplied q ∧ SuppliedRelative q ∧ CRAdequate q v` (architect, scratch; **not** in `ce22/`; state and prove).
3. `neededSupplied_iff_pastGate` and `neededSupplied_repackage` (P6, P7); `RepackageAgree.adequate_of_kind` (P10). With P10, `RepackageAgree.adequate` can be dropped as a field and kept as a derived lemma.
4. **Not proved.** A semantic proof of `neededSupplied_repackage` from `needed_repackage` that does not go through `slotAdequacy`. This needs the definitions of `neededMeanings`, `neededUncontracted`, `neededUnusable` and `neededTypeContent` as filters over `neededInsts`.
5. **Not proved.** A demo isolating `ConsEquiv`: two lists with equal `wf` and equal `nonSlotNeeds` emptiness, not `ConsEquiv`, answered differently. The candidate is appending `ff`.
6. **Not proved.** Strengthened demo statements that carry the other hypothesis as a conjunct (F8).
7. **Not proved.** `ConsEquiv.symm`. `Frame` reads no constraints, so it should be immediate.
8. **Optional.** `ask_joint_repackage` with `RepackageAgree` in its conclusion instead of `.kind` (P9 shows this is free).

## 6. For the archivist

- Card `ksn8c2we` paraphrases `ask_joint_repackage` correctly. Card `bc8kc7tv` (generic-plus-ingredient soundness) is *already realized* for the joint branch: `askWith_sound_joint` is literally `Setting.askWith_sound` at `S := Setting.joint`, and the "ingredient" is the two `agree` fields. That is worth relating, if someone records it.
- F2–F8 are candidate findings or opportunities. I recorded nothing (commission rule).
- Related open card: `m8mktjz8` (the cost of joint adequacy) bears on F4.

## 7. What I could not establish

- Whether `joint/progress` is ever cheaper. No cost theorem or measurement was read.
- Necessity of `ConsEquiv` given `hwf` and `hns` (no witness).
- Whether `wf`'s dependence on constraints is only `constraints.all fmlOK`. The architect did not read `namesChecks` or `bindingChecks`.
- Transitive `uses` closure counts: the tool timed out.
- Independent review of this account has not been done.
