# Adversarial critique of CascadeLab 0.1.0

Critic copy: `/home/claude/critic/CascadeLab`. Authority: locked N (`/home/claude/inputs/N/NATIVE/LEAN`).
Environment for every run below:
`export PATH=/home/claude/toolchain/lean-4.35.0-linux/bin:$PATH CASCADELAB_WORK=/home/claude/critic/work CASCADELAB_N=/home/claude/lab/work/N`
(`L=/home/claude/critic/CascadeLab/bin/cascadelab`). Baseline: `verify-n` ok (374), `verify-lab` ok (35),
`selftest --lean` 30/30 passed.

Critic scripts: `OUT/fuzz_book1.py`, `OUT/fuzz_rel.py`, `OUT/offset_cex.py`, `OUT/bank_probe.py`; inputs in `OUT/b1/`, `OUT/rel/`.

---

## BLOCKING

### B1. Bank workflow with a relative working directory: the sampler never runs, but the Lab reports success and records the import
`_run_sampler` passes `str(_sampler(wd))` and the collection path *relative* and sets `cwd=WD/working`, so a relative WD resolves to `WD/working/WD/...`.
```
cd /home/claude/critic && $L bank init work/bankreal          # exit 0
$L bank import-history work/bankreal  -> {"noted": 23, "excluded_families": 80, "sampler": {"exit": 2, ...}}  CLI exit 0
stderr: python3: can't open file '/home/claude/critic/work/bankreal/working/work/bankreal/original/tools/case_bank.py'
bank status -> validate_exit 2; working collection sha 99b12c53… (unchanged: note-use never ran)
```
The LEDGER still gets `imports[0].cases_noted = 23` and 80 exclusions, and `init`'s validate event shows exit 2. START_HERE's own example (`bank init WD`) invites a relative WD. The same thing happens to `select`/`open-batch`/`close-batch` (they fail with exit 2).
**Remedy:** in `_run_sampler`, `wd = Path(wd).resolve()`. Treat a nonzero sampler exit as failure: return a nonzero CLI exit, and do not record imports or exclusions as done.

### B2. `relational`: Lean failure, timeout or missing toolchain gives exit 0, and `--kernel` silently does nothing
`cmd_relational` returns 0 whenever `comparison` is absent, and the comparison is absent whenever no LAB line was printed.
```
OUT/rel/neg.json (dom/const/open contain -1):   n.exec_class=nonzero_exit (synthInstanceFailed), comparison=null, kernel=null, exit=0
$L relational examples/relational_implication.json --kernel --timeout 2:   n.exec_class=timeout, comparison=None, kernel=None, exit=0
CASCADELAB_LEAN_BIN=/nonexistent PATH=/usr/bin:/bin $L relational ... --kernel:   exec_class=env_error, why=null, exit=0
```
In each case the Python enumeration's answer is printed, and nothing in the output marks the run as failed.
**Remedy:** if `n.exec_class != "ok"` or no LAB reply is present, exit nonzero and print `status: execution_failed`. If `--kernel` was asked and was not run, report `kernel.status = "unperformed"`.

### B3. `book1-diff`: failed executions of transformed (and base) documents are silently dropped
`differential()` loops over `tres["replies"]` without checking `tres["exec_class"]`. A base run with no replies is skipped with `continue`.
```
OUT/b1/short.json = {"input":{"nDesc":3,"cands":[[0,null]],...},"queries":[{"name":"a","body":["denotes",0]}]}
$L book1-diff --files short.json --transforms permute_descriptions:1 permute_descriptions:2 permute_descriptions:3
-> summary {"default:agree": 1}, exit 0; report.json transforms: []
   all three short.permute_descriptions.*.exec.json: exec_class nonzero_exit
```
The cause here is that `permute_descriptions` writes `null` into `cands` when `len(cands) < nDesc`, which N rejects at file level. Any timeout or crash of a transformed run disappears the same way.
**Remedy:** bump `transform:exec_<class>` and add an item for every transform run whose exec_class is not ok. Count queries that are missing from the replies (base or transformed) as `missing_reply`. Treat any of these as a failing exit.

---

## IMPORTANT

### I1. Differential pairs N replies to oracle replies (and base to transform) by query *name*, so duplicate or absent names are mispaired
`oracle_replies = {q.get("name",""): …}` and `base = {r.get("name"): r}` both keep only the last query of each name.
```
OUT/b1/noname.json: two unnamed queries, bodies "tt" and "ff"
$L book1-diff --files noname.json --transforms reorder:1
-> default:disagree 1 (N yes vs oracle-of-q2 no), transform:CHANGED 1 (spurious), exit 1
```
The reverse also follows: an N error on one query can be masked when it equals the oracle answer of a same-named sibling. N's CLI accepts any or no names.
**Remedy:** pair by position (query index, which N preserves in order). Alternatively, reject documents whose names are missing or duplicated, before running.

### I2. Relational spec: the Lean adapter coerces every value with `int()`, the Python enumerator does not, and `kernel_checked` is then certified for a family the spec does not denote
```
OUT/rel/strval.json: const {"0": "1"}, known {"0": [[1]]}, question rel 0 (c0)
N: determined yes (Lean term has const 0 ↦ some 1)   Python: determined no ("1" ≠ 1)
comparison: disagree; kernel.status: kernel_checked (axioms propext, Classical.choice, Quot.sound)
```
Floats behave the same way (`int(1.7)=1`), and so do keys that collide after `int()` (`"0"` and `"00"`). The kernel theorem is true of the generated Lean term. It is not true of the JSON the user supplied, and nothing records the coercion.
**Remedy:** validate the spec before either side runs (naturals only, distinct integer keys). Reject anything else instead of coercing. Record the Lean source sha next to the kernel claim.

### I3. `relational`: a Python resource cap is reported as a disagreement
```
OUT/rel/big.json: 21 open tuples, no constraints, polarity-consistent body
python field: {"resource": "2^21 members exceed cap 1048576"}; N: underdetermined via relational/extremal (kernel_checked)
comparison: {"status": "disagree", "python": [null, null]}, exit 1
```
**Remedy:** when the Python field is a resource limit, set `status: not_compared` (as `compare.py` does for `oracle_too_large`).

### I4. Bank ledger is not tamper-evident; `select` uses the ledger's mutable copy of the preregistration
`preregister` records `file_sha256`, but `select` reads `p["rule"]` and `p["seed"]` from LEDGER.json and never re-checks them against the hash.
```
OUT/bank_probe.py (synthetic): preregister P1 seed "seed-A", domains water; edit LEDGER.json -> seed "seed-SHOPPED", domains fire
select P1 -> exit 0, batch seed "seed-SHOPPED", selected SYN-8 (a fire case)
```
Nothing prevents preregistering many seeds either.
**Remedy:** at `select`, store the prereg file bytes under `WD/prereg/` and re-hash them, or hash-chain the ledger events. Refuse when they don't match.

### I5. Ledger lost update under concurrency
`_ledger()` … `_save_ledger()` has no lock. The sampler locks only the collection.
```
bank_probe.py #2: two concurrent selects (PA, PB) -> collection batches ['BB','BA'], ledger select events ['BA']
```
The lost event's families are missing from `exclusions` in later evaluation rules. Once BB is closed, its family is eligible again.
**Remedy:** take an exclusive file lock on `LEDGER.json` (or a lock file in WD) around the whole read, run and write sequence. Also compute exclusions from the collection's batches, not only from Lab events.

### I6. Bank CLI exits 0 when the sampler fails
`cmd_bank` returns an exit code only for `selftest` and `select`.
```
$L bank open-batch WD NO_SUCH_BATCH -> {"exit": 1, "stderr": "HOLD: \n"}  cli exit=0
$L bank close-batch WD NO_SUCH --outcome failed -> sampler exit 1, cli exit=0
```
`init`, `import-history` and `status` behave the same way (see B1).
**Remedy:** propagate the sampler's exit for every action.

### I7. The "exploratory" label lives only in the Lab ledger
The canonical collection records the batch as `kind: "evaluation"` (bank_probe #3: ledger label `exploratory`, collection batch kind `evaluation`, string "exploratory" absent from collection.json). Anyone reading the collection's batch history (the sampler's own record, used for exposures) sees an evaluation draw, which contradicts START_HERE §4's "every draw is exploratory".
**Remedy:** write the exploratory status into the rule (for example `rule["lab_label"]="exploratory"`, which the sampler stores verbatim in the batch). Alternatively, state the limitation explicitly.

### I8. Shared generator and coverage: `book1-diff` on generated families never exercises large parts of the semantics
`scale.py` imports `Model` from the oracle and keeps only the constraints the *oracle's* `fsem` makes true in the planted world, so the generator depends on the instrument under test. Measured over `small_random` seeds 0–299:
- never generated: `tt`, `ff`, `imp`, `exists`, `constituent`, `member`;
- query kinds: `polar` only, no `which`, so the which-map of `permute_descriptions` is never exercised;
- policies: `strict` and `record` only, no `ifDenotes`;
- a single law, so the `L.take i` nesting is never exercised;
- a fixed org with no nested partitioned blobs.

So "N vs oracle on generated families" agreement is silent on exactly the high-risk boundaries.
**Remedy:** add a uniform random generator over the full grammar, independent of the oracle (critic's `OUT/fuzz_book1.py` is a sketch). Document the coverage of `small_random`.

### I9. `ask` drops the effective policy (state allowance and fallback) and timings without a projection note, and keeps no raw record
Raw N line: `"policy":{"fallback":true,"states":100000},"ns_ask":…`. The `ask` output keeps only class/setting/answer/route/file/name and writes no run directory. CAPABILITIES lists "answer+route", but the allowance under which an answer or decline happened is lost.
**Remedy:** keep `policy` in the printed reply (or a `projection` list), and `preserve()` raw stdout/stderr as the differential does.

---

## MINOR

- **M1. `transform.relabel_bearers(offset≠0)` is not a valid invariance.** Bearers named only in `exists`/`refIs` atoms are not remapped and can collide with images. `OUT/offset_cex.py`: cands [[0]], query `["exists",5]`, offset 5 → map {0:5}; base `[no,yes]`, transformed `[yes]`, against the stated expectation "invariant". (The CLI uses offset 0, which is a bijection and therefore valid.) Remedy: include every bearer in the domain of the map, or drop `offset`.
- **M2. `book1-diff --modes reference` reports every query as `disagree`.** `compare()` has no branch for class `reference`. Fixture book1_small: `reference:disagree 5`, exit 1. Remedy: compare through `native.verdict_view`, or mark these not_compared.
- **M3. Transform comparison of refusals uses class/kind only.** A route-resource change (answer to allDeclined) is flagged `CHANGED` as if it were semantic. `reorder`'s docstring claims it reorders policy entries, but the code does not touch policy. Remedy: split CHANGED into semantic and resource; fix the docstring.
- **M4. `import-history` provenance.** `commission` is filled with the batch id. `cases_noted` counts offered entries, not entries added (a second import records 23 again while the sampler added 0). Source `archive_sha256`, seed and algorithm are dropped. Every case gets "purpose: … opened" regardless. Remedy: record the sampler's `usage_notes_added`, and keep the full batch metadata.
- **M5. START_HERE cites documents that do not exist:** `docs/DISPOSITION.md`, `docs/EXTENSION_DOCKET.md`, `INVESTIGATIONS/ (paired runs, economics)`, `docs/CRITIQUE.md`, `docs/BOOK_III_INTEGRATION.md`, `docs/MATH_RETURN.md` (`docs/` is empty and `INVESTIGATIONS/` is absent). Any economics or savings claim is therefore unsupported in this package. Remedy: ship them or remove the references.
- **M6. Capability examples are checked by stdout substring only, with exit codes ignored.** The bank example is `bank status tests/fixtures/NO_SUCH_WD || true` with `expect: ""`, which crashes with FileNotFoundError and still "passes". The book1-diff example passes even with disagreements. Remedy: assert the expected exit status, and give the bank a real synthetic example.
- **M7. The toolchain version is never enforced.** `lean_bin_dir()` accepts any `CASCADELAB_LEAN_BIN` value, even a nonexistent one (env_error then reports `why: null`), and any `lean`/`lake` on PATH. Remedy: check `lean --version` contains 4.35.0 before running.
- **M8. `verify-lab` excludes `__pycache__`/`.pyc` and any path containing `work/`.** Stale or tampered bytecode with a matching header would load undetected. Remedy: fail when `.pyc` files are present in the Lab tree, or run with `-B`.
- **M9. Oracle and transforms lack parser fidelity.** `oracle` answers inputs that N rejects at file level (`OUT/b1/float.json`, cands `[[1.0]]`: oracle "determined yes", N fatal "expected natural number"). `relabel_blobs` raises KeyError on N-valid `comp` entries ≥ n, and `permute_descriptions` raises on `reports.desc ≥ nDesc` (loud crashes, not silent). Remedy: a shared strict pre-parse that mirrors `Json.lean` before the oracle and the transforms.
- **M10. Shared algorithm for `member`.** `Harel.means_atom` is a transcription of N's executable `Org.memAtomF` (fuel n+1), not of the inductive `OrdMeans`. Agreement on `member` is therefore weaker evidence than the provenance note claims.
- **M11. `relational` builds a comparison from a LAB line even when exec_class is not ok** (for example, a timeout after the #eval). The `members` count counts subsets, not distinct interpretations (duplicate open tuples, or open ∩ known).
- **M12. `nchecks`.** Test files only need exit 0, so a test elaborated with `sorry` would pass. Controls pass on any nonzero exit, which is already disclosed.

---

## Checked and found sound

- **Book I oracle transcription** vs `Semantics.fsem`, `Admissible`, `Reference.reportHolds`, `policyOf` (first match), `Tm.eval` (`getD 0`), law via `L.take i`, `allQ`/`someQ` over `x < nDesc`, `ConstituentOf`, `OrdMeans` atom membership, `partitioned` (≥2 deduped labels), `component`, `reaches` (SubStar a→y, directed `Walk`, ≤ℓ), `exists` bits (referents forced true), `checkWF` (`wellFormed` = acyclic ∧ printed σ⁺ `disjointSource` ∧ atomic disjointness, cands length, report desc, constraint/law scope with law i calling < i at depth arity), `checkQ`, `whichOK` at depth 1, malformed-before-outOfScope order, `statusSem` (yes/no only, index order, noAdmissible on an empty family). Read line by line, then fuzzed: `OUT/fuzz_book1.py` 0 400 and 1000 6000 (6,400 random documents over the full grammar, all three policies, nested laws of arity 0–2, which queries, malformed orgs). Result: 15,938 polar answers, 8,666 which answers and 996 invalid refusals agree; **0 disagreements**. Also agreed: nDesc=0, duplicate JSON keys (both take the last).
- **Relational Python `sat`/`well_typed`** vs `Language.sat`, `Formula.wellTyped`, `Listed.family`, `IntervalSpec.family`: `OUT/fuzz_rel.py` over 2,530 random specs in one Lean file gave 449 listed, 358 extremal and 160 enumerated answers agreeing, and 1,533 ill-typed refusals matching Python `well_typed=False`; **0 disagreements**. (The implication route was not hit by the fuzz; the shipped example covers it.)
- **`--kernel` statement:** `labK.q.verdict labK.family.denote = v`, obtained from `decide +kernel` on `AskSetting.relational.ask` and `askWith_sound_relational`. It is exactly `RelationalCorrect` (`Ask.lean:331`, `RelationalQuestion.lean`). Axioms are propext, Classical.choice and Quot.sound. A wrong claimed answer fails elaboration and `sorryAx` is detected (selftest).
- **`native.py` classification:** parser boundary, invalid and allDeclined refusals are never compared as answers; a fatal file error is recorded as nonzero_exit and later files are reported as unprocessed; the order of which-descriptions is checked.
- **Transforms with the CLI defaults** (`relabel_bearers` offset 0, `permute_descriptions`, `relabel_blobs`, `reorder` of constraints, reports and candidates) are bijections or conjunction reorders under N's semantics, so their invariance expectations hold on well-formed inputs.
- **Bank:** selection through the Lab requires a preregistration; discovery is refused without the flag; sampler `select` output is metadata-only; no synthetic narrative text reached LEDGER.json or the open-batch return (bank_probe #4); the original files are read-only and their digests are verified; with an absolute WD, `import-history` notes 23 cases and excludes 80 families as claimed.
- **N bytes:** `verify-n` 374/374. `selftest --lean`: 30 tests passed.

Not examined in depth: `finite/history.py`, `finite/relations.py`, `legacy-convert`.

---

## Disposition of findings in CascadeLab 0.1.1 (builder's record)

The critique above was written by an independent agent against the frozen 0.1.0 snapshot; it is
reproduced unchanged. Every finding was reproduced or accepted; each repair has a regression test in
`tests/run_tests.py` (`CritiqueRegressions` unless noted).

| Finding | Disposition | Test |
|---|---|---|
| B1 relative WD / sampler never ran | repaired (absolute paths; failures raise) | `test_B1_I6_relative_wd_and_exit_propagation` |
| B2 relational exit 0 on failure | repaired (exit 2, `execution_failed`, kernel `unperformed`) | `test_B2_relational_failure_exits_nonzero` |
| B3 failed transforms dropped | repaired (counted; command fails) | `test_B3_M2_failed_transforms_and_reference_mode` |
| I1 name pairing | repaired (position) | `test_I1_pairing_by_position` |
| I2 int() coercion → kernel claim about a different family | repaired (strict validation, exit 4; source SHA recorded) | `test_I2_spec_coercion_rejected` |
| I3 cap as disagreement | repaired (`not_compared`) | `test_I3_python_cap_not_a_disagreement` |
| I4 ledger tampering | repaired (stored prereg bytes re-hashed at select) | `test_I4_preregistration_tamper_refused` |
| I5 lost update | repaired (lock; exclusions from collection batches) | `test_I5_concurrent_selects_both_recorded` |
| I6 exit codes | repaired | `test_B1_I6_…` |
| I7 label only in ledger | repaired (`rule.lab_label` stored by the sampler) | `test_I7_label_in_collection` |
| I8 generator coupled to oracle; narrow coverage | repaired: adopted critic's full-grammar generator (`book1/fuzz.py`); release run of 300 documents in `docs/logs/fuzz_release.json` | registry example `--fuzz` |
| I9 `ask` drops policy, no raw record | repaired | `test_relational_entry_ask_and_cli_provenance` (cmd/cwd) |
| M1 offset relabeling | repaired (offset removed; bijection on all named bearers) | `test_M1_bijection_on_all_named_bearers` |
| M2 reference mode | repaired | `test_B3_M2_…` |
| M3 resource change as CHANGED; docstring | repaired | — |
| M4 import provenance | repaired | (bank tests) |
| M5 missing docs | repaired (docs/ and INVESTIGATIONS/ shipped) | — |
| M6 examples by substring only | repaired (exit 0 required; real synthetic bank example) | `test_registry_examples_run` |
| M7 Lean version not enforced | repaired (exactly 4.35.0) | — |
| M8 bytecode | repaired (`.pyc` fails verify-lab; entry points do not write bytecode) | — |
| M9 parser fidelity of oracle/transforms | partly: transforms refuse invalid structure loudly; the oracle still evaluates inputs N would reject at parse time (floats etc.) — use `ask` for parse authority | `test_M9_transform_inapplicable_is_loud` |
| M10 `member` shares N's executable algorithm | accepted; documented in oracle docstring and here | — |
| M11 comparison after partial failure; duplicate members | repaired (comparison only on exec ok; distinct interpretations counted; duplicate open tuples rejected) | — |
| M12 nchecks ignores `sorry` | repaired | — |
| Not examined by critic: `history.py`, `relations.py`, `legacy-convert` | remains a review gap (history methods cross-checked exhaustively on all 32,768 3-state systems and by the T3 arms) | `History.*` |
