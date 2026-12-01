# CRITIQUE CL-02 — CascadeLab 0.2.0 (candidate) and CascadeRuntime 1.0.0

Independent adverse review. I did not write either package and I did not modify them. Everything
below marked **ran** was reproduced on this machine. Anything marked **read** comes from reading the
source and was not executed. No finding concerns a mathematical answer given by N. Every one is
about execution, parsing, provenance or policy.

Environment for every command (`/home/claude/critic/OUT/env.sh`):
```
export CASCADELAB_WORK=/home/claude/critic/work CASCADELAB_N=/home/claude/rt/work/N CASCADE_RUNTIME_HOME=/home/claude/rthome
export CASCADELAB_LEAN_BIN=/home/claude/rthome/toolchains/lean-4.35.0-linux/bin PATH=$CASCADELAB_LEAN_BIN:$PATH
L=/home/claude/critic/CascadeLab/bin/cascadelab ; R=/home/claude/critic/CascadeRuntime/bin/cascade-runtime
```
Baseline (ran): `$L verify-lab` → `ok: true`, 86 files. `$L selftest --lean` → `Ran 54 tests in 71.8s OK`,
exit 0 (`OUT/selftest.txt`).

Test inputs are in `OUT/m9/`, `OUT/hist/`, `OUT/legacy/`, `OUT/relspec/`, `OUT/bank/`, `OUT/ncopy/`
(a copy of N without `.lake`) and `OUT/fakebundle/`.

---

## BLOCKING

None found.

---

## IMPORTANT

### I1. The "exact N" check accepts extra files, and a planted `lakefile.lean` takes over the build (Lab `verify-n` and runtime `check_project`), ran
Both checks hash only the 374 files listed in the manifest. They never check for files that are not
listed. Lake prefers `lakefile.lean` to `lakefile.toml` when both are present.
```
C=/home/claude/critic/OUT/ncopy      # tar copy of /home/claude/rt/work/N without NATIVE/LEAN/.lake
printf 'import Lake\nopen Lake DSL\n#eval IO.println "PLANTED lakefile.lean LOADED"\npackage evil\n' > $C/NATIVE/LEAN/lakefile.lean
cd $C/NATIVE/LEAN && unshare -rn lake env true
  → info: [root]: lakefile.lean and lakefile.toml are both present; using lakefile.lean
  → info: .../lakefile.lean:3:0: PLANTED lakefile.lean LOADED
$L verify-n --root $C                → "ok": true, "checked": 374
python3 -I -B -c "import sys;sys.argv=['x'];sys.path.insert(0,'/home/claude/critic/CascadeRuntime/runtime');import cascade_runtime as c;print(c.check_project('$C/NATIVE/LEAN'))"
  → {... "n_files_checked": 374, "pins": "equal to lock"}   (no refusal)
```
**Why it matters:** `provision`, `verify`, `lake env lean` (the relational kernel route) and `lake build`
would all run under arbitrary Lake configuration and code, while both instruments certify the source
as byte-exact N. The same applies to any other unlisted file that Lake or Lean resolves, for example a
planted module that shadows an import path.
**Smallest remedy:** in `verify_n` and `check_project`, list every file under `NATIVE/` except
`NATIVE/LEAN/.lake/` and refuse any file that is not in the manifest. At minimum, refuse
`lakefile.lean` and anything at the `NATIVE/LEAN` root.

### I2. Runtime bundle artifacts other than Lean are authenticated only by the unauthenticated `BUNDLE.json`, ran (at function level)
`RUNTIME_LOCK.json` pins a digest only for the Lean archive. For `deps-src`, `mathlib-cache`,
`deps-native`, `closure` and `n-build`, `assemble()` compares the artifact against the digest that
`BUNDLE.json` itself declares. `find_artifact` checks `runtime_lock_sha256` only when that field is
present (`if b.get("runtime_lock_sha256") and …`).
```
# OUT/fakebundle: BUNDLE.json copied from /home/claude/bundles, n-build replaced by a 1-file tar.gz
# containing build/lib/lean/Cascade.olean = "FORGED OLEAN", sha256 updated, key left unchanged
python3 -I -B -c "import sys,types;sys.argv=['x'];sys.path.insert(0,'/home/claude/critic/CascadeRuntime/runtime');import cascade_runtime as c;from pathlib import Path;print(c.restore_n_cache(types.SimpleNamespace(bundle=['/home/claude/critic/OUT/fakebundle'],network=False),Path('/home/claude/critic/OUT/fproj/NATIVE/LEAN'),{'target':'x86_64-unknown-linux-gnu'}))"
  → {'key': 'b599a8ba…', 'action': 'restored from bundle /home/claude/critic/OUT/fakebundle'}
  → the forged .olean is extracted and the n-cache stamp is written with the correct key
```
**Why it matters:** `n-build` contains the compiled `cascade` executable. The Lab uses that executable
as the parse authority and as the answerer for `ask`, `oracle` and `book1-diff`. After a cached
restore, `verify` checks only the stamp key and `lake build --no-build`. The runtime does say
"proofs were NOT re-checked", but it does not say that the artifact bytes themselves are vouched for
only by the bundle index. The T3 test covers accidental corruption (a part that differs from
`BUNDLE.json`). It does not cover a consistent substitution. I did not run a full provisioning, so I
have not shown that `lake build` accepts forged oleans end to end. What I showed is that the
restore-and-stamp step accepts them.
**Smallest remedy:** record each artifact's sha256 in `RUNTIME_LOCK.json`, or in a digest list whose
own sha256 is in the lock, and check against that. Treat a missing `runtime_lock_sha256` as a refusal.
`n-build` and `deps-native` should name the `verify --replay` / `--fresh` route in the provisioning
report.

### I3. `book1-diff --files` tests Python's re-serialization of the file, not the user's bytes. An N-accepted file is reported as `file_rejected`, ran
`cmd_book1_diff` runs `json.loads` on the file and `differential()` writes it back with `json.dumps`.
N, the authority and the recorded `file_sha256` all see the rewritten document. N accepts
exponent-form naturals, and Python rewrites them as floats, which N rejects:
```
cd /home/claude/critic/OUT/m9            # num_3e0.json = dup_body.json with "cands": [[2, 3e0]]
$L ask num_3e0.json      → exec ok, answer {'answer': 'yes', 'outcome': 'determined'}
$L oracle num_3e0.json   → "native_authority": "accepted", exit 0
$L book1-diff --files num_3e0.json
  → "failing": ["authority:file_rejected", "default:exec_nonzero_exit", "default:missing_reply"], exit 1
  report: file_sha256 a7db40b1… (user's file is 07db8913…); docs/num_3e0.json contains "cands": [[2, 3.0]];
  fatal: "expected natural number: Natural number expected in 3"
```
(`0.3e1` behaves the same way. N accepts `3e0`, `3E0`, `0.3e1` and `-0`, and rejects `3.0`, `30e-1` and `3.00`.)
**Why it matters:** the M9 repair says "N's parser is the authority". In `book1-diff --files`, the
authority rules on a document the user never wrote, and the record names a hash that is not the
user's file. The opposite case is also possible: an input that N would reject could be normalized
into one it accepts.
**Smallest remedy:** for `--files`, copy the original bytes into `run_dir/docs/` and run N and the
authority on that copy. Keep `json.loads` only for the oracle and transforms, and record both digests
if a transform re-serializes.

### I4. New per-file `file_status` names the wrong file as fatal, ran
`native.file_status` matches files by basename, and it treats "no reply line" as "this is the file
that stopped N".
```
cd /home/claude/critic/OUT/m9   # a/x.json valid, b/x.json invalid (3.0), c.json valid, noq.json valid with "queries": []
$L ask a/x.json b/x.json c.json
  → a/x.json processed · b/x.json processed · c.json fatal     (exit 2)
    fatal_file_error: ".../b/x.json: expected natural number…"   ← N itself names b/x.json
$L ask noq.json num_3.0.json num_3.json
  → noq.json fatal · num_3.0.json unprocessed · num_3.json unprocessed
```
**Why it matters:** this field is new in 0.2.0, and its only job is to say which file stopped N's
batch. In both cases it names a valid file as fatal and calls the actually fatal file `processed`
or `unprocessed`. The overall exit code (2) is still correct.
**Smallest remedy:** match on resolved paths only. Take the fatal file from the path prefix of N's
stderr message (`<path>: …`). Treat a file with no reply lines before the fatal file as `processed
(no queries)`.

### I5. Bank: emptying `unresolved` in the mutable ledger turns an obligatory exploratory draw into an `evaluation` draw, and nothing detects it, ran
`select` computes `label = "exploratory" if L["unresolved"] else p["kind"]` from `LEDGER.json`, a
plain JSON file that is never authenticated. `status` does not compare the ledger with anything.
```
B=/home/claude/critic/OUT/bank; $L bank init-synthetic $B/wd; $L bank prereg $B/wd $B/P1.json
python3 -c "import json;p='$B/wd/LEDGER.json';L=json.load(open(p));L['unresolved']=[];json.dump(L,open(p,'w'))"
$L bank select $B/wd P1         → exit 0; working/rule_B1.json "lab_label": "evaluation"; ledger event label "evaluation"
$L bank status $B/wd            → original_unchanged true, validate_exit 0, unresolved [], exit 0
```
**Why it matters:** START_HERE §4 says every draw is exploratory while D1/D2/D3 and the Mac ledger
are unresolved. A one-field edit removes that label from the sampler's own collection record, and
the result can no longer be told apart from a legitimate evaluation draw. The CL-01 I4 repair
protects only the stored preregistration bytes. The ledger's `exclusions.families` list has the same
exposure (I read this and did not run it; the synthetic bank has 0 exclusions). Collection batch
families are still excluded, because select recomputes them from the collection.
**Smallest remedy:** take the unresolved items from the code constant (the list at the top of
`bank/workflow.py`) or from the read-only `original/`, not from the ledger. Hash-chain ledger events
and have `status` verify the chain.

### I6. `history`: exit 0 whatever happens, a truncation reported as a cross-method disagreement, and malformed systems evaluated as different systems, ran
```
cd /home/claude/critic/OUT/hist
$L history --system twochains.json --obs trace          # 14 states, 10 labels; only (0,7) share a key
  → pairs [False, word [0,0,0,0,0,0,0]] · words [True] · word_bound 4 · word_bound_complete false
    "agree": false        → EXIT 0
$L history --system neg.json --obs trace,bogus          # moves [[1,-1]] (target -1); unknown obs
  → both results "agree": true, EXIT 0  (state -1 is Python index -1 = state 1; "bogus" is treated as "trace")
$L history --system oob.json  → IndexError traceback, EXIT 1;  flt.json (1.0) → TypeError traceback, EXIT 1
```
**Why it matters:** (a) `cmd_history` returns `None`, so a real disagreement between the word and
pair methods would also exit 0. That contradicts the exit-code table (1 = disagreement). (b)
`agree: false` is reported when the only difference is the word enumeration cap. This is the CL-01 I3
pattern ("cap reported as a disagreement") in a module that review did not cover. (c) There is no
validation. A negative target silently aliases to another state, so the result is for a different
system. This is the CL-01 I2 pattern. A crash exits 1, the "disagreement" code.
**Smallest remedy:** validate the system: `n_states`, rectangular `moves`, targets in `0..n-1` or
`null`, `len(keys)==n`, and integers only. On a validation error exit 4, and refuse unknown `obs`.
Set `agree` only when both methods are complete, otherwise report `not_compared` (truncated). Return
1 on a disagreement, 2 on an exception, and 0 otherwise.

---

## MINOR

- **m1 (ran) Oracle reads N-accepted numbers differently from N** (the remaining part of M9). For
  N-accepted `"n": 11e0` or `"nDesc": 1e0`, `$L oracle t.json` gives `oracle_error` "TypeError: 'float'
  object cannot be interpreted as an integer", exit 2. For `"cands": [[2e0, 3]]` it gives an answer
  with witness `"ref": [2.0]`. The failure is loud (exit 2). I found no silent wrong answer.
  Remedy: parse with `json.loads(..., parse_float=…)` and turn integral exponent forms into `int` the
  way Lean's `getNat?` does, or reject them as an input error that names N's acceptance.
- **m2 (ran) legacy-convert silently loses values and overwrites `allowance`.** With two queries of the
  same name (`OUT/legacy/A_dupnames.json`), the log lists both `expect` and `note` entries, but the
  sidecar keeps only the last of each, so the first expectation is gone. With `--budget-as-allowance`
  on a file that already has `"allowance": 1000` (`C_allowance_and_budget.json`), the output has
  `allowance 2` and no log entry records the discarded 1000. Remedy: key the sidecar by query index
  and refuse, or log, an existing `allowance`.
- **m3 (ran) legacy-convert exits 0 on output N rejects.** A single legacy `"query"` is not cleaned
  (`B_single_query.json` → N `parserBoundary: unknown field 'expect'`). Unknown nested fields in
  `input` and `org` are neither moved nor logged (`D_nested_unknown.json` → N fatal `unknown field
  'comment'`). N catches both loudly. Remedy: handle `query`, run `precheck()` on the output, and exit
  nonzero if it reports problems.
- **m4 (ran) `relational --kernel` exits 0 when N refuses.** In `OUT/relspec/{c,d,e,f,g,i}_*.json`, N
  refuses `invalid/malformed`. The result is `comparison not_compared`, `kernel unperformed`, exit 0.
  The Python enumeration still prints an answer `field`, next to `well_typed: false`. N's
  malformed/well-typed verdict and Python's `well_typed` are never compared (they agreed on all 6
  cases). Remedy: compare `well_typed` with `invalid/malformed`, and exit nonzero when `--kernel` was
  requested and not performed, or state that exception in the CLI docstring.
- **m5 (ran) `bank select` passes the sampler's raw exit code through.** A sampler HOLD ("insufficient
  eligible distinct families") exits **1** (documented as disagreement) instead of 3. Seen in
  `OUT/bank/s5.out`. Concurrency itself was sound (see below).
- **m6 (ran) `preserve()` overwrites input copies with the same basename.**
  `$L ask a/x.json b/x.json c.json` records two `x.json` inputs with different hashes, but `inputs/`
  holds only b's bytes (`20261201T145709Z_ask_e48672`). Remedy: store inputs as `inputs/<index>_<name>`.
- **m7 (ran) Negative checks in `nchecks` pass when the tool crashes.** `expect_fail` accepts any
  nonzero exit. In `OUT/ncopy`, with `LEAN/.lake/DECLS.jsonl` missing,
  `python3 -I -B -X pycache_prefix=… tools/check_order.py --no-lean --plant-book-i …` exits 1 with a
  `FileNotFoundError` traceback, which counts as "control failed as expected". This is partly covered
  by the stated caveat. Remedy: count a planted control only if its positive twin passed in the same
  run and the output is not a traceback.
- **m8 (read/ran) Messages and checks for the Lean pin.** With a fake `lean` whose `--githash` is wrong,
  `status` reports `"no Lean 4.35.0 found"` rather than "commit mismatch" (ran, `OUT/fakelean`). The
  refusal is correct, and `relational --kernel` gives exit 2. The Lab never checks `lake`'s identity,
  only its existence (read). The runtime does check it.
- **m9 (ran) `finite/relations.py` does not check its domain.** `refl_trans_closure_bits({(-1,0)},3)`
  returns `(2,0)` (negative-index aliasing). A target outside the carrier is dropped silently, while
  `_sets` keeps it. It is a library helper with no CLI, so the effect is limited.
- **m10 (ran) Documentation drift.** `VERSION` = "CascadeLab 0.1.1", the `START_HERE.md` title is 0.1.1
  ("44+ tests"), and the shipped `CAPABILITIES.md` is the 0.1.1 output. `$L capabilities` now differs by
  25 lines, including the new `up` entry. `CHANGES.md` is already known to be stale.

---

## Checked and found sound

- **Baseline** (ran): verify-lab ok; selftest --lean 54/54 OK.
- **M9 authority for the oracle and the differential** (ran, `OUT/m9`): duplicate keys in a query body
  and duplicate top-level `queries` are resolved last-wins by both Lean and Python, and the answers
  agree. `"queries": []` plus `"query"` gives N no reply, and the oracle reports `not_evaluated
  missing_reply` with exit 4. All-parser-boundary files are not evaluated.
- **Lean pin** (ran): a wrong-commit `lean` is refused by `lean_bin_dir()`, and `relational --kernel`
  then exits 2 with `kernel unperformed`.
- **nchecks isolation** (ran, private copy `OUT/ncopy`): with `-I -B -X pycache_prefix=<empty>`,
  `check_order` passes, both planted variants fail for their stated reasons (4 and 1 problems), and the
  shipped `tools/__pycache__/*.pyc` keep their mtimes. N's tools add their own directory to `sys.path`,
  so `-I` does not break their imports.
- **`up`** (ran, offline, fresh work and runtime home, no bundle): the N archive was extracted and
  verified, the runtime refused with an actionable `why`, exit 3, and nothing was written outside the
  fresh directories.
- **Relational kernel binding** (ran): the example gives `agree` and `kernel_checked` (axioms propext,
  choice, Quot.sound). For an open tuple of the wrong arity, an open element outside the domain, and
  known∩open, N and Python agree and the kernel check passes. For undeclared relations, constants with
  no sort, free variables, quantification over sorts with no domain, and mis-sorted constants, both
  sides reject.
- **book1-diff regression** (ran): `--fuzz 900:25 --small-seeds 1 2` with relabel_bearers,
  permute_descriptions, reorder and relabel_blobs gave 108 agree and 432 invariant, with nothing failing.
- **history methods** (ran): on complete bounds, the pair, word and descent methods agree on my cases.
  `key_update_exists` is equivalent to `key_classes_agree` under `final_key` (reasoned, consistent with
  the runs).
- **relations closure** (ran, `OUT/relations_check.py`): sets, bits and an independent DFS agree on all
  relations over carriers 0–3 and on 2000 random relations up to n=8 (2531 cases, 0 mismatches).
  `all_relations` counts, reflexive/irreflexive filtering and `determined_by` are correct.
- **Bank** (ran): 6 concurrent `prereg` and 7 concurrent `select` runs all serialized. 8 preregistrations
  were recorded, every select event was in the ledger, families were distinct across batches, and the
  ledger matched the collection. The CL-01 I4 tamper test is covered by the passing selftest.
- **Runtime refusal paths**: the builder's results show T3, T4, T5a–c, T9, T10, T1/T2/T7/T8 and
  T11/T12 passing (read from `OUT/runtime_adverse_*.json`). I did not re-run them.

## Not examined

- A full or `--minimal` runtime provisioning (skipped because of disk: 6.3 GB free), and so whether
  Lake accepts a forged `n-build` end to end (I2 is shown only up to the restore and stamp). T13
  (network fallback) has no result file from the builder either.
- Runtime `pack`, `smoke` and `verify --replay`; the vendored zstandard path.
- `which`-setting specifics of the oracle and of `compare`, beyond the fuzz run.
- A real Gen 9 bank (`bank init` with the companion and `import-history`). I used only the synthetic bank.
- `nchecks.run_all` against the shared N. I did not run it, because `lake env` in the shared tree is
  off-limits for writing. I ran only its Python checks, in a copy.

---

## Disposition of findings in CascadeLab 0.2.0 / CascadeRuntime 1.0.0 (builder's record)

The critique above was written by an independent agent against the pre-critic 0.2.0 snapshot
(`CascadeLab_0.2.0_precritic_snapshot.zip`, SHA-256 `683cac7d…`). It is reproduced unchanged. Each
repair is small and isolated and has a regression test: `tests/run_tests.py` classes `CL02Critique` and
`CL02CritiqueLean` for the Lab, and runtime `tests/adverse_tests.py` T14/T15.

| Finding | Disposition | Test |
|---|---|---|
| I1 unlisted files accepted (planted `lakefile.lean`) | repaired in both: `verify-n` and runtime `check_project` refuse any file under `NATIVE/` not in the manifest (build dirs `LEAN/.lake`, `BENCH/.lake` excluded) | `test_I1_unlisted_file_fails_verify_n`; runtime T15 |
| I2 non-Lean artifacts authenticated only by `BUNDLE.json` | repaired: every artifact digest (and the n-build key) is pinned in `RUNTIME_LOCK.json`; an unpinned artifact is refused unless `CASCADE_RUNTIME_ALLOW_UNPINNED=1`; `pin` command; provisioning report states that the cached `cascade` executable comes from the pinned artifact | runtime T14 (consistent forgery refused), T3 |
| I3 `book1-diff --files` re-serialized the user's file | repaired: the user's exact bytes go to N, the authority and the record; the oracle reads integral exponent forms as N does | `test_I3_book1_diff_tests_the_users_bytes` |
| I4 `file_status` by basename / wrong fatal file | repaired: full-path matching; fatal file taken from N's own message; files before it with no replies are `processed (no queries)` | `test_I4_file_status_names_the_fatal_file` |
| I5 emptying ledger `unresolved` made an evaluation draw | repaired: unresolved items come from code (`UNRESOLVED_DEFAULT`, or the fixed synthetic list), not the ledger; `bank status` exits 1 on drift. Hash-chaining the ledger: not done (docket X-10) | `test_I5_emptied_ledger_cannot_make_an_evaluation_draw` |
| I6 `history`: exit 0 always; cap as disagreement; no validation | repaired: system/key/obs validation (exit 4); truncated word method → `agree: null`, `not_compared`; disagreement → exit 1; crash → exit 2 | `test_I6_history_validation_and_exit_codes` |
| m1 oracle vs N on exponent naturals | repaired (authority-mode JSON loading via `Decimal`; only on N-accepted documents) | `test_m1_oracle_reads_exponent_naturals_as_n_does` |
| m2 legacy: duplicate names lose values; allowance overwritten silently | repaired (sidecar keyed `index:name`; overwrite logged) | `test_m2_m3_legacy_converter` |
| m3 legacy: exit 0 on output N rejects; single `query` not cleaned | repaired (`query` → `queries`; `precheck` of the output; exit 4 on problems). Unknown nested fields are now reported, not moved | `test_m2_m3_legacy_converter` |
| m4 `relational --kernel` exit 0 on refusal; validity never compared | repaired (exit 2 when the requested kernel check is unperformed; `validation` field compares N `invalid/malformed` with Python `well_typed`, disagreement → exit 1) | `test_m4_kernel_unperformed_on_refusal_exits_2_and_validation_compared` |
| m5 sampler HOLD exits 1 | repaired (any sampler failure in select/open/close → exit 3) | — (needs a real HOLD; covered by code path) |
| m6 same-basename inputs overwritten | repaired (`inputs/NN_name`, source path recorded) | `test_m6_inputs_with_same_basename_both_kept` |
| m7 crashed control counted as expected failure | repaired (a Python traceback fails the control row) | — (no N copy with missing build in the suite) |
| m8 Lean-pin message; Lake identity unchecked in the Lab | repaired (message names version+commit+Lake; Lake's `--version` must name Lean 4.35.0) | `test_wrong_commit_toolchain_refused` |
| m9 `relations` negative-index aliasing | repaired (domain checked, `ValueError`) | `test_m9_relations_domain_checked` |
| m10 version/docs drift | repaired (VERSION, START_HERE, CAPABILITIES regenerated, CHANGES) | registry examples run |
| Not examined by this critic: full/minimal runtime provisioning end to end, `pack`, `smoke`, `verify --replay`, vendored zstd path | covered by the builder's runtime tests (T1/T1s/T1v/T2/T8/T11/T11x/T12/T13), not by an independent critic — stated as such | — |
