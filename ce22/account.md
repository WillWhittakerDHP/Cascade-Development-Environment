# CE-22 — How `Form.JointPotential` and `Form.JointSlots` are organized relative to each other

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Workspace `ce22-0e918e`.
Files: this account; `ce22/structure.json`; Lean `ce22/Factor.lean` and `ce22/Grid.lean` (mine) and
`ce22/architect/StratumCheck.lean` with `ce22/architect/listed-vs-cr.md` (from an independent architect pass).

## Summary

The two modules are **not duplicates, and they are not two theories either.** They are two
instances of **one construction**: the reading space `Cascade.Answer.Readings.Space` at the same
members, readings and answers. The construction has **two parameters**:

- **B, the stratum.** These are the members at which faithfulness is judged.
- **W, the fidelity sites.** At each member, these are the slot instances where a reading must stay inside its contract.

| | stratum B | fidelity sites W | constraints | answer |
|---|---|---|---|---|
| `listedSpace` (JointSlots) | `Base` (the slot-free conditions as listed) | `readInsts` (every instance the question or a constraint reads, as written) | `slotCons` (equal to all constraints on `Base`) | `jAnsS` |
| `crSpace` (JointPotential) | `Potential` (some reading admits the member) | `Essential` (a one-instance flip changes the member's contribution) | `ConsUnder` (all constraints) | `jAnsS` |

Proved in `ce22/Factor.lean`:

- `crSpace = jSpace J q Potential essSites` holds by `rfl` (`crSpace_eq_jSpace`).
- `listedSpace` agrees on its stratum with `jSpace J q Base readSites` (`listedSpace_agreeOn_jSpace`).

The three results that matter most:

1. **The stratum parameter alone does not suffice.** This answers research card `x8bjd7rp`, which asks exactly this question.
   - At the essential sites the stratum is immaterial (release `stratum_insensitive`).
   - The site parameter is material: `stratum_parameter_insufficient` exhibits a release input whose listed space agrees on its stratum with no space whose relative readings are crSpace's.
   - A one-parameter refactor "over the stratum" would therefore erase the difference between the two standards.
2. **Both standards certify the same verdicts and differ only in their gates.**
   - Whenever `listedAdequacy` answers, `slotAdequacy` answers with the same verdict (`slotAdequacy_of_listedAdequacy`, new).
   - Where the written supplies are complete and the supplied meaning is listed-faithful, the two procedures answer on exactly the same inputs (`listed_slot_same_answers`, new).
   - The stratum axis moves only the gate (`adequate_base_iff_potential`, new).
   - So the listed standard is the completion-relative standard with a stricter, wording-dependent fidelity gate (and a stricter supply gate). It refuses more often and never answers differently.
3. **The dependency runs both ways, and the downstream answer route passes through the listed layer.**
   - JointPotential imports JointSlots and uses its stratum, its expansion helpers, its outcome type and its supply gate.
   - Its theorem that Book I's slot-free route is completion-relative adequate (`progress_crAdequate`, `progress_suppliedRelative`) is proved through the listed standard (`progress_listedAdequate` followed by `crAdequate_iff_listed`).
   - Through those two theorems, `Cascade.Answer.Joint` and `Cascade.Ask` depend on `listedSpace` in their compiled proofs: 137 transitive users (index, complete).
   - The listed *procedure* `listedAdequacy` has no user outside JointSlots and the demonstration modules.

## Schema of `structure.json`

`structure.json` is one JSON object with these keys:

- `schema`, `release`, `build`.
- `construction`: the common construction. It records the generic `Space` with its fields, the parameterized `jSpace` with parameters `B` and `W`, and the generic lemmas.
- `instances`: one entry per module. Each entry gives the four fields, the module's names for "supplied relative", "invariant" and "adequate", its procedure, its supply gate, and the Lean statement tying it to `jSpace`.
- `field_comparison`: for each Space field, whether the two coincide, coincide only on the stratum, or differ, with the release lemma that establishes it.
- `declarations`: release declarations with `module`, `kind` and `role`. The roles are `shared-definition`, `listed-only`, `cr-only`, `bridge`, `generic`, `procedure` and `demo-separation`.
- `parallel_pairs`: the listed and completion-relative twins. Each pair records `generic_form` (the generic lemma that would replace both, or null) and `transfers` (whether the same proof works).
- `relations`: typed edges `{from, to, type, evidence}`. The types are `instance_of`, `agree_on_stratum`, `uses_in_proof`, `implies`, `separates`, `imports` and `restates`. `evidence` names a Lean declaration or a tool (`trace_dependencies`, `source_read`).
- `new_lean`: the declarations I wrote, each with file, statement summary and check result.
- `open_obligations`: results I specify for a formalizer but did not prove.
- `memory`: the research cards that bear on this question, with what this account changes for each.

Every claim in the JSON has an evidence field. "proved-release" means a release theorem. "proved-ce22" means my workspace Lean (checked, see below). "computed" means a tool output. "argued" means prose only.

## 1. The common construction (for the teacher)

A *joint question* asks something (`q : JQ`) about a family of joint situations (`JSit`: a reference assignment, a completion and a valuation). Some of its words are **domain slots**: their meaning is supplied (`meaningOf`) and bounded by a **contract** (a lower and an upper formula). Whether the verdict under the supplied meaning (`jVerdict`) is an *answer* depends on what the other meanings the contract allows would say.

`Cascade.Answer.Readings.Space X Sig A` packages this:

- `base`: where a reading is judged;
- `within x σ`: the reading σ respects the contract at member x;
- `cons x σ`: the constraints hold at x under σ;
- `ans x σ`: the answer at x under σ.

From these four fields:

- A *completion-relative* reading picks, at each base member, some σ that is `within`.
- `Invariant` says all relative readings give one answer field.
- `invariant_iff` is the exact criterion: every possible answer is forced at some member.
- A standard is then: the supplied reading must be relative (the **gate**), and every relative reading must give the verdict `v` (**adequacy**).

Both modules build such a space for a joint question. They differ in two choices, and only two.

- **The stratum.**
  - `Base` (JointSlots) is everything admissibility asks except the constraints that mention a slot, *as written*. A slot-free conjunct packaged inside a slot constraint is not part of `Base`.
  - `Potential` (JointPotential) is everything except the constraints, plus "some reading satisfies the constraints here".
  - `Potential ⊆ Base ⊆ Frame` (`potential_base`, and the field structure of `Base`).
- **The fidelity sites.**
  - The listed space demands contract-fidelity at every instance read: `WithinAll` over `readInsts`.
  - The completion-relative space demands it only at **essential** instances: `WithinEss`, where `Essential s q p` means two readings differing only at `p` give `s` a different contribution.
  - Essential instances are read (`essential_mem`). They are exactly the *least* set of sites on which agreement forces the same contribution (`arch_essential_least`, architect, checked). `readInsts` is one such set (`sameOut_of_read`).

The `cons` fields are written differently (`slotCons` against the whole list) but agree on the stratum (`consUnder_iff_slotCons`). The `ans` fields are identical (`jAnsS`).

**Where each axis matters.** Picture a 2×2 grid {Base, Potential} × {read sites, essential sites}:

- **Moving along the stratum axis** never changes a reading's field. Base members outside `Potential` admit nothing (`field_base_potential`).
  - At essential sites it does not change relative readings either (`stratum_insensitive`, restated as `potential_base_grid`). Nothing is essential at a member no reading admits.
  - At read sites it can change whether a reading is relative: an off-stratum member can still demand fidelity. Even so, once a reference reading is relative on the larger stratum, both strata certify the same verdicts (`adequate_base_iff_potential`).
  - So the stratum axis moves the gate and nothing else.
- **Moving along the site axis** changes which readings are relative (`relative_mono`; `stratum_parameter_insufficient` shows it is strict).
  - Fields still agree for every reading (`field_listed`).
  - Once the supplied meaning passes the stricter, read-site gate, every relative reading of the looser space can be repaired into one of the stricter space with the same field (`repairBy`, `field_repair`). So adequate verdicts coincide (`crAdequate_iff_listed`).
  - I abstracted this argument as `Space.adequate_iff_of_repair` and re-derived the release theorem from it (`crAdequate_iff_listed'`).

So both axes leave the certified verdicts alone. What they change is when the supplied meaning is judged unfaithful. The listed gate is stricter for two reasons, both about wording:

- it checks instances that are written but cannot affect the answer;
- it checks members that no reading can admit, which a slot-free conjunct packaged with a slot atom puts into `Base`.

The release demonstrates this:

- `packaging_listed`: two lists that hold together under every reading. The listed procedure refuses one and certifies the other.
- `idle_routes`: an idle slot, which the listed procedure refuses as unfaithful, while `slotAdequacy` answers.
- `two_slots`: the written form `S ∨ (T ∨ ¬T)`.

**Why two standards exist.** JointPotential's docstring names the principle: the standard must not depend on how the constraints are written (`crSpace_repackage`, `crSpace_agreeOn`, `slotAdequacy_repackage`). The listed standard violates that principle and is kept as a restricted standard. Book I's earlier slot-free route was certified against it first (`listedAdequacy_of_progress`, `progress_listedAdequate`), and conservativity carries those certificates over.

## 2. What each module supplies

**`Form.JointSlots`** (imports `Form.Progress`, `Cascade.Answer.Readings`). It supplies two layers.

- **A shared layer**, used by JointPotential:
  - locality of slot reading: `jholdsS_local`, `jholdsS_slotFree`;
  - the split of admissibility: `freeCons`, `slotCons`, `Base`, `AdmUnder`, `JAdm_iff_base`, `base_cons_iff`, `admUnder_repackage`;
  - instances read: `readInsts`, `instsF_sub_read`;
  - the finite expansion: `selLf`, `selσ`, `trF_sel`, `slotConsLf(_iff)`, `ansIs(_iff)`, `baseLf`, `base_iff`, `assignOf`, `assignOf_agree`, `cons_assign`, `ans_assign`;
  - diagnostics: `badLf_list_iff`, `openLf`, `OpenAt`;
  - the outcome type `SlotAdqOut` and its `kind`;
  - the written supply gate `Supplied` and `supplied_of_entry`;
  - rules: `ruleReading`, `ruleReading_factors`;
  - the bridges to Book I: `slotCons_nil`, `readInsts_iff`, `withinAll_iff`, `base_iff_JAdm`, `listed_verdict_eq_jVerdictM`, `progress_listedSupplied`, `progress_listedAdequate`, `listedAdequacy_of_progress`.
- **The listed standard itself:**
  - `WithinAll`, `listedSpace`, `ListedSuppliedRelative`, `ListedInvariant`, `ListedAdequate`;
  - its theorems `jVerdict_eq_listed`, `exists_listedAdequate_iff` and `listed_repackage_*`;
  - the Boolean tests `listedPossibleB`, `listedForcedB`, `listedUnfaithfulB` with exactness proofs;
  - the procedure `listedAdequacy` with `_sound`, `_complete`, `_unfaithful`, `_unresolved`, `_answers_iff` and `_decides`.

**`Form.JointPotential`** (imports `Form.JointSlots`). It supplies:

- **the completion-relative standard:**
  - `ConsUnder`, `Potential`, `Frame`, `SameOut`, `AgreeOff`, `Essential`, `WithinEss`, `crSpace`, `SuppliedRelative`, `CRInvariant`, `CRAdequate`;
  - **representation independence**: `ConsEquiv`, `crSpace_congr`, `crSpace_repackage`, `crSpace_agreeOn` and the `*_repackage` family;
  - `stratum_insensitive`;
- **the bridge to the listed standard**: `repairBy`, `field_repair`, `field_listed`, `relative_of_listed`, `suppliedRelative_of_listed`, `crAdequate_iff_listed`, `listed_conservative`;
- **its own expansion**: `essLf`, `essential_iff_sel`, `WithinK`, `Coherent`, `fillEss`, `possible_at`, `forced_at`, `potLf`, `possibleB`/`forcedB`/`unfaithfulB` and their `_iff` lemmas;
- **needed supplies**: `Needed`, `neededInsts`, `NeededSupplied`, `neededSupplied_of_supplied`, `supply_congr`;
- **the procedure** `slotAdequacy` with the same guarantee family, plus `slotAdequacy_repackage` and `slotAdequacy_supply_congr`;
- `GloballyFaithful`;
- **the slot-free route**: `progress_*`, `slotAdequacy_of_progress`.

JointPotential also places two generic lemmas in the `Space` namespace: `AgreeOn.possible_iff` and `AgreeOn.forced_iff`.

**What connects them in Lean.** These are compiled references, from `trace_dependencies`:

- JointPotential *imports* JointSlots. Its definitions reuse `Base`, `AdmUnder`, `readInsts`, the expansion helpers, `SlotAdqOut`, `badLf`, `openLf` and `listedWhere`'s pattern.
- The *bridge theorems* `crAdequate_iff_listed`, `listed_conservative`, `relative_of_listed` and `suppliedRelative_of_listed` relate the two standards.
- The slot-free-route theorems of JointPotential are *proved through* the listed standard.
  - `progress_suppliedRelative` = `suppliedRelative_of_listed ∘ progress_listedSupplied`.
  - `progress_crAdequate` = `crAdequate_iff_listed ∘ progress_listedAdequate`.
  - `slotAdequacy_of_progress` uses both of them.
  - Downstream, `Cascade.Answer.jointInquiry_agree`, `jointExec_slotAdequacy`, `jointRoutes`, `Cascade.ask*` and `Audit` sit on this chain. `listedSpace` has 137 transitive users (complete per index).
- `listedAdequacy` (the procedure) is used only by JointSlots' own theorems and by the demonstrations: 18 users, complete per index. The answer route `Cascade.Answer.jointSlotsExec` runs `slotAdequacy`, despite its name.

## 3. Duplication: what is literally the same argument

The architect pass and my own reading agree on the twin pairs. They are listed in `structure.json/parallel_pairs`; I compared them by reading side by side, not mechanically.

**Pairs with a generic form** (either already in `Readings`, or proved here):

- `exists_adequate_iff` / `exists_listedAdequate_iff`: both are `Space.exists_adequate_iff_rel` (Factor) / `arch_exists_adequate_iff` (architect), instantiated at `R := slotSem`.
- `jVerdict_of_adequate` / `jVerdict_of_listedAdequate`, given `jVerdict_eq` / `jVerdict_eq_listed`.
- `adequate_noAdmissible` / `listedAdequacy_noAdmissible` and `adequate_determined` / `listedAdequacy_determined`: from `verdict_noAdmissible_iff` and `verdict_determined_iff`.
- `contested_nil_iff` / `listedContested_nil_iff`: from `invariant_iff`, given the membership lemma.
- The contested half of `*_unresolved`: from `Space.contested`.
- `rule_verdict` / `listed_rule_verdict`.

**Pairs that are the same *pipeline* but need different exactness lemmas:**

- `slotAdequacy_X` / `listedAdequacy_X` for X ∈ {supplied, sound, unfaithful, unresolved, complete, answers_iff, decides};
- `possibleP_has`/`_eq` / `listedPossibleP_has`/`_eq`; `mem_contested` / `mem_listedContested`;
- `unfaithfulInsts_nil_iff` / `listedUnfaithfulInsts_nil_iff`; `mem_essWhere` / `mem_listedWhere`.

Given exact Boolean tests, each of these follows by the same `split`/`simp` script. A generic "decided space" lemma would collapse them (see O2).

**Pairs that do not transfer:**

- **Representation independence.** `crSpace_congr`/`crSpace_repackage` (the space is a function of what the constraints mean) fails for `listedSpace`, as `packaging_listed` shows. JointSlots has only `listed_repackage_family`/`listed_repackage_field` (same families and fields) and `repackage_jVerdict`.
- **The exactness of the Boolean tests.**
  - `listedPossibleB_iff` decides `WithinAll` directly with `withinLf`.
  - `possibleB_iff` cannot: fidelity at *essential* sites is not a per-assignment condition. It goes through `WithinK` (fidelity at consistent read contracts), `Coherent` (inconsistent contracts only at inessential instances), `fillEss`, `possible_at` and `forced_at`. Essentiality is itself decided by a nested expansion (`essLf`, `essential_iff_sel`).
  - This is the first inference of the procedure that does not transfer.
- **The supply gates.** `Supplied` (every mentioned slot) against `NeededSupplied` (needed instances only), joined by `neededSupplied_of_supplied`.
- **`listed_pointwise_of_entry`** (listed only).

The architect also counted `base_supply` / `potential_supply` and `listed_field_congr_open` / `field_congr_open` as parallel.

## 4. What a consolidation could and could not achieve (for the archivist and a future refactor)

**Could achieve:**

1. **One generic layer in `Cascade.Answer.Readings`:**
   - `exists_adequate_iff_rel`, `verdict_of_adequate_rel` and the comparison principle `adequate_iff_of_repair` (all proved in Factor);
   - a generic decider theorem (O2).
   - This removes roughly 10–15 twin proofs and makes `crAdequate_iff_listed` a one-line instance (`crAdequate_iff_listed'`).
2. **One parameterized space** `jSpace J q B W`, with `crSpace` as a definitional instance and `listedSpace` as an `AgreeOn` instance. On top of it:
   - monotonicity in `W` (`relative_mono`, `relative_read_to_ess`);
   - the stratum lemmas `field_base_potential` and `adequate_base_iff_potential`;
   - conservativity, as a theorem about two corners of one grid instead of two developments.
3. **Structure sharing.** `Base` and `JAdm` could extend `Frame`, which repeats five fields (card `zykq47n4`). Untested: whether `extends` breaks anonymous-constructor matches.
4. **A clearer dependency direction.** Prove `progress_crAdequate` directly (O1). The downstream answer route would then no longer pass through the listed standard. The listed layer would become an optional comparison standard rather than a proof bridge.

**Could not achieve:**

1. **One standard.** The two are separated in Lean:
   - `stratum_parameter_insufficient` (relative readings differ even at equal strata);
   - `packaging_listed` (the listed gate is not representation-invariant);
   - `idle_routes` and `listed_refuses_where_slot_answers` (the procedures differ in what they refuse).
   - A merge must keep `W` as a parameter. Otherwise it erases the very property the listed standard is kept to exhibit.
2. **One procedure.** The Boolean exactness lemmas genuinely differ (§3), and so does the cost:
   - the listed tests expand `2^k` assignments per reference assignment;
   - the completion-relative tests add a nested essentiality expansion over `2^(k-1)` assignments for each of `k` instances (from the definitions of `essLf`, `coherentLf` and `essWhere`; argued, not measured).
   - Only the pipeline skeleton and the guarantee proofs can be shared. Card `m8mktjz8` (the cost of joint adequacy) is untouched.
3. **Removing JointSlots.** Its shared layer (stratum split, expansion helpers, outcome type, written supply gate, Book I bridges) is load-bearing for JointPotential. Only the listed *standard and procedure* (`listedSpace`…`listedAdequacy_decides`) is removable, and only after O1.

## 5. For the investigator who wants to use this

Use `slotAdequacy` (or the `Cascade.Ask` routes built on it):

- it answers whenever the listed procedure would (`slotAdequacy_of_listedAdequacy`), with the same verdict;
- its response does not depend on how equivalent constraints are written (`slotAdequacy_repackage`, with its two side hypotheses);
- it asks only for supplies the question needs (`NeededSupplied`, `slotAdequacy_needs_supply`).

Use `listedAdequacy` only if you want refusals tied to the written form, for example an audit that every written slot instance is faithful. Even then, `GloballyFaithful` is the question-independent audit.

The guarantees you can rely on: `slotAdequacy_sound`, `_complete`, `_decides`, `_unfaithful` (names exact culprits) and `_unresolved` (contested answers are genuinely contested). Exponential cost in the number of slot instances read is the price.

## 6. Lean written for CE-22, and its check

`ce22/Factor.lean`: `lean_check` passed, `ok: true`, 16 declarations, axioms `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`. There are 3 unused-variable linter warnings, none of them errors. Declarations (namespace `CE22`):

- `Space.exists_adequate_iff_rel`, `Space.verdict_of_adequate_rel`, `Space.adequate_iff_of_repair`: generic reading-space lemmas;
- `jSpace`, `readSites`, `essSites`, `crSpace_eq_jSpace` (rfl), `listedSpace_agreeOn_jSpace`, `potential_base_grid`, `relative_mono`, `relative_read_to_ess`;
- `stratum_parameter_insufficient`, `listed_not_base_ess`: the separation on the release input `JpackT cIdle`, `qAttr`;
- `crAdequate_iff_listed'`: the release theorem re-derived from the generic comparison principle;
- `slotAdequacy_of_listedAdequacy` (new procedure-level conservativity) and `listed_refuses_where_slot_answers`.

`ce22/Grid.lean` (imports `Factor`): `lean_check` passed, `ok: true`, 5 declarations, same three axioms. There are 3 deprecation warnings (`if_true`/`if_false`), none of them errors. Declarations:

- `field_base_potential`, `adequate_base_iff_potential`: the stratum axis moves only the gate;
- `listedInvariant_iff_crInvariant`: under the listed gate;
- `listed_slot_same_answers`: same answers under complete written supplies and listed fidelity.

`ce22/architect/StratumCheck.lean` (architect-12): passes by its report, standard axioms. It contains `arch_base_immaterial`, `arch_listed_agreeOn`, `Space.arch_exists_adequate_iff`, `arch_essential_least` and 3 examples. I read the file. Its results match mine and add `arch_essential_least`, which says essential instances are the least sufficient site set.

These checks are fresh elaboration against the cached foundation. They are not independent review. Under the project's rule, every conclusion here is **provisional** until case-bank draws and a substantive independent review examine it. The architect's pass was independent in procedure (it did not receive my conclusions), but it is not a review of this account.

## 7. Open obligations (for the formalizer)

- **O1. A direct `progress_crAdequate`.**
  - Statement: `J.progress q = .verdict v → J.SuppliedRelative q ∧ J.CRAdequate q v`, proved without `listedSpace`.
  - Suggested route: on slot-free inputs, `Base = JAdm` (`base_iff_JAdm`), `Potential = JAdm` (to prove), and `Essential ⊆ readInsts = insts`. Then `meaning_independent` applies through `WithinEss ⇒ Within` at essential sites.
  - Caution: `WithinEss` is weaker than `Within`, so `meaning_independent` must be applied to a reading filled off the essential sites (as `fillEss` does). Not attempted.
- **O2. A generic decider.**
  - Statement: for a `Space X Sig Ans` with Boolean tests `pB a ↔ Possible a`, `fB a ↔ Forced a` and `uB ↔ ¬ Relative R`, and the procedure skeleton `if uB then unfaithful else if contested ≠ [] then unresolved else adequate (ofPoss pB)`, prove `sound`, `complete`, `answers_iff`, `decides` and `unresolved` once.
  - This collapses the procedure-level twins.
- **O3. A witness that the stratum axis alone moves the gate.**
  - Wanted: an input where the supplied meaning is relative on `jSpace Potential readSites` but not on `listedSpace` (`Base`, read sites), i.e. a violation only at a Base member no reading admits.
  - JointPotential's docstring attributes this case to `packaging_listed`, but no release theorem isolates it, and I did not prove it.
- **O4. Is `idle_routes` a pure site effect?** Check whether the culprit members in `idle_routes` are potentially admitted. My separation theorem holds either way, because it compares at equal stratum `Base`.
- **O5. Unresolved outcomes.** Under complete written supplies and listed fidelity, both procedures return `unresolvedMeaning` together (from `listedInvariant_iff_crInvariant` plus the gates). Whether their contested lists and latitude lists coincide is not established; `Possible`/`Forced` differ across the two spaces in general.

## 8. Research memory (for the archivist)

These are proposals only; nothing was written to memory.

- **`x8bjd7rp`** (opportunity: "one reading-space theory over a stratum parameter"). It asks "do crSpace and listedSpace differ only in their stratum?" The answer is **no, proved**:
  - they differ in `within` (the fidelity sites);
  - on the stratum the `cons` fields agree and the `ans` fields coincide;
  - the stratum difference is immaterial at the essential sites.
  - The opportunity should be restated with two parameters (B, W). One correction to the card: `AgreeOn` is declared in `Cascade.Answer.Readings`, not in Form.JointPotential; JointPotential adds only `AgreeOn.possible_iff`/`forced_iff`.
- **`af3k9nqr`, `cn79gemc`, `t72pqxzb`:** consistent with this account. `af3k9nqr`'s worked examples are the release witnesses of the site effect.
- **`zykq47n4`:** the `Frame`/`Base` field sharing is the first refactor layer, as the card says.
- **`m8mktjz8`** (cost): untouched. Consolidation does not change cost.
- **Candidates for new cards:**
  - (a) "The listed and completion-relative standards certify the same verdicts; they differ only in their fidelity and supply gates" (`slotAdequacy_of_listedAdequacy`, `listed_slot_same_answers`, `adequate_base_iff_potential`);
  - (b) "The downstream joint answer route is warranted through the listed standard" (`trace_dependencies`, with O1 as the obligation).

## What I could not establish

- O1–O5 above.
- No mechanical duplicate comparison (`compare_unfolded`) was run on the twin pairs; "same argument" rests on side-by-side reading.
- No cost measurement.
- No case-bank draws and no independent review, so every conclusion here is provisional.
