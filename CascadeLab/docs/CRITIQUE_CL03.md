# CL-03 independent critique: portable case-bank ledger and source-bound directory

Candidate: `/home/claude/agents/critic/CascadeLab` (frozen; not edited). Every draw was made on `bank init-synthetic` WDs. The real bank got only `init`, `import-history`, `export` and `validate-snapshot`. Reproducers are under `out/repro/` and each has a `.out` transcript. Helpers are in `out/h.py`. Run with `python3 out/repro/<file>.py`. Lean fixtures are in `out/fix/` (two later assemblies, `CriticSorry` and `CriticClash`, compiled with `lean -o` outside N) and `out/traces/`.

## Blocking

**B1. An out-of-band change to the working collection is laundered by the next command. An opening can vanish from the authoritative collection.**
Reproducer: `repro/e1_oob_collection_edit.py`. Draw and open B1, then replace `working/collection.json` with a sampler-valid copy that has no batches. This stands in for a file-sync rollback, a stale copy, or another writer. `status` correctly reports `ok:false` and `working_matches_last_event:false`. Then any mutating command (here a `prereg`) proceeds without objection. Afterwards `status` is `ok:true`, `export` succeeds, and `validate-snapshot` is `ok:true` with B1 `state: None`.
Expected: mutation refused until the divergence is reconciled or explained. Consequence: this is last-writer-wins on the authoritative collection. The sampler's exposure counts and reservations lose the opening, which matters for discovery ordering and for `history-from-collection`. The Lab's own `select` event still excludes the family, but nothing marks the loss.
Repair: in `_session`, after `_recover`, refuse unless `sha(working) == events[-1].collection_sha256`. Also check `collection_before_sha256 == previous collection_sha256` in `verify_chain`/`status`.

**B2. The snapshot's `base` is not bound to the chained ledger. Editing it hides reconcile conflicts or drops a branch outright, even with `--trust`.**
Reproducers: `repro/e11_snapshot_base_forgery.py` and `repro/e11b_snapshot_base_drop.py`. Main and an isolated branch draw the same family after the cut. Honest reconcile reports `duplicate_family_reservation`. Next, set the snapshot's `base` to main's current head and recompute only `content_sha256`. Do not rehash the ledger, and pass `--trust <branch head>`. Reconcile now reports `conflicts: []`. In e11b, the branch had opened a batch. Reconcile answers "stale or empty: nothing new" and nothing reaches main, neither the batch nor the exclusion.
Expected: refused. This is not the accepted "rehashed forgery" limit: the chain and the anchor are intact. `S.seq` and `S.branch` are unchecked in the same way (`repro/e15_delta_edits.py`, last line).
Repair: in `load_snapshot`, recompute `base`, `seq`, `branch` and `unresolved` from `S.ledger` (`_base(L)`, `len-1`, …) and refuse on any difference. Better still, have `reconcile` use only the ledger-derived values.

**B3. A crash during `reconcile` loses the exclusion for a collided branch batch, and `status` is ok.**
Reproducer: `repro/e5_crash_mid_reconcile.py`. The branch opens batch `BX`, whose ID collides with main's `BX`. Reconcile runs with `CASCADELAB_TEST_CRASH_AFTER_SAMPLER=reconcile`. Recovery records a generic `recovered_interrupted` with `new_batches: []`, so the branch-opened family `syn-family-2` is not in `state().excluded`. The head is not marked reconciled. No conflicts are recorded and `status` is `ok:true`. A later evaluation draw in main selected `syn-family-2`. Only a manual re-run of reconcile flags it afterwards.
Expected: interrupted mutations never silently lose exposures. Repair: write the snapshot path or digest into the journal. In `_recover`, when `op == "reconcile"`, refuse further mutations until the same snapshot is reconciled again, or complete it there. At minimum, have `state()` exclude every family of the journalled branch.

**B4. `trace validate` grants `checked_theorem` on evidence unrelated to the later claim, or on `sorry`.**
Reproducers: `repro/t_traces.py` (transcript `t_traces.out`) and `repro/t1a_cli.out` (CLI). All of the following come back `valid=True` as `checked_theorem` against the real N index:
- (a) The evidence is the prior declaration itself. `prior ⊆ refs ∪ {name}`, and the output asserts "…compiled term references every prior declaration".
- (b) The evidence is a later-assembly theorem proved by `sorry` (`CriticFix.bogus_relation`). `sorryAx` is in its `value_refs` but is never checked.
- (c) A `lean_file` containing only `theorem CriticTrivial.t : True`. No linkage to the prior is required.
- (d) A `lean_file` whose named theorem is `sorry`, plus `#eval IO.println "'X' does not depend on any axioms"`. `NO_AXIOMS_RE` overwrites the real `[sorryAx]` report, and `exec_class` is `ok`.

For (c) and (d), the Lab's own `client.run_lean` parsing was used. Only the process launch was redirected to `lean` with the same LEAN_PATH, to avoid running inside N.
Repair:
- Require the evidence declaration to be in the later assembly (or named by `later.identifiers`) and distinct from every prior.
- Reject `sorryAx` (and non-standard axioms) found in `type_refs`/`value_refs`.
- For `lean_file`, require that the named declarations' axioms come from Lean's own `#print axioms` output. Taking the last match and keeping `sorryAx` sticky would do it, or better, query axioms through a generated `LAB {json}` wrapper. The named declarations should also reference every prior.

## Important

**I1. Branch preregistrations: ID collisions are not flagged, and the bytes are dropped and not portable.**
Reproducer: `repro/e4_two_branches_same_prereg.py`. Two branches named `agent` register `P-shared` with different bytes. Neither reconcile flags `prereg_id_collision`, because only main's preregistrations are compared. The second branch's file is skipped because of `if not p.exists()`. After relocating main, `prereg/branch-*` is gone: `prereg_files` and `protected` cover only main's `preregister` events.
Repair: compare against preregistrations in earlier `reconcile` events too. Store branch preregistrations under the branch head digest. Include them in `prereg_files`.

**I2. Header fields `NOTICE` and `branch` are outside the genesis hash.**
Reproducer: `repro/e2_unhashed_header.py`. A branch relabels itself `main` and puts narrative text into `NOTICE`. `status --trust`, `export` and `validate-snapshot` all pass and display both. New events are stamped `branch: main`. A SYNTHETIC ledger can drop its NOTICE entirely.
This lets a narrative leak into status and snapshots. The SYNTHETIC/real marker shown to users can be faked, though `kind` itself is hashed.
Repair: hash every header key, or derive `branch` from the last `branch_from` event and the NOTICE from `kind`.

**I3. Authority is a label, not a designation.**
Reproducers: `repro/e8_restore_killed.py` and `repro/h_held.py` H7. If `bank branch` is killed after `_save_ledger` but before `restored`/`branch_from`, the result is a complete WD that calls itself `main`, has no branch marker, shows `status ok` and can draw. The `rmtree` cleanup does not run on a kill. After a relocation, the old WD also stays a fully writable `main`.
Reconcile can still merge these copies by common prefix, so nothing is lost. But the stated requirement "one designated authoritative writable ledger" is not enforced or even visible.
Repair: build restores in a temporary sibling and append `restored`/`branch_from` before an atomic `rename` into place. Mark every restored copy as non-authoritative unless explicitly designated, for example with a `designate_authoritative` event that names the superseded head.

**I4. `history-evidence` drops conflicting families, and retirement is not source-bound.**
Reproducer: `repro/e3_history_evidence.py`.
(a) Evidence says SYN-5 was opened but carries a wrong original hash. It is reported as a conflict, but its family is not excluded, whereas `import_history` keeps such families excluded. The next evaluation draw selected it.
(b) A hand-written evidence file with `uses: []`, followed by a "review" from a second self-declared participant ID, retires the item. Labels then drop "exploratory". Nothing ties the evidence to a source file, its `source_sha256` is never verified, empty evidence is accepted, and any item can be retired by any evidence.
Repair: add `c["family"]` for known-case conflicts. Require evidence produced by `history-from-collection`, with the source file's digest re-verified. Refuse empty evidence for an item.

**I5. A directory index's `META.json` is self-certifying.**
Reproducers: `repro/t_traces.py` T4 and `repro/d_directory.py` D2/D3.
- Inject a `value_ref` into an unrelated N theorem and recompute META's own `files` digests. `dir check` is then `fresh`, and B4-style linkage gives `checked_theorem`.
- Edits to META alone are undetected because META is not in `files`: a changed archive ID, `index_md_check.agrees`, the coverage notes, or a provisional assembly relabelled `canonical` (its hits then lose the "(provisional)" tag).

Repair: make `index_sha256` cover META minus itself. Have `check()` compare it with an anchor kept outside the index directory (the registry, or a recorded checkpoint). For `checked_*` statuses, `trace validate` should re-derive the evidence declarations' references from the compiled environment.

**I6. Same-name declarations are merged by `uses` and `used-by`.**
Reproducer: `repro/d_directory.py` D4, using the fixture `CriticClash`, which re-declares `Cascade.Sufficiency.SuffOn : Nat` and uses it. `show` reports the CONFLICT. But `uses` silently answers for whichever index comes first, with no flag. `used-by` lists N's users and `CriticFix.clash_user` together as users of one name, again with no flag.
Repair: have `uses`/`used-by` refuse or split by assembly whenever `_conflicts` is non-empty. `used-by` should only count references from assemblies that were compiled against the target's assembly.

## Minor

- **m1.** Branch names are used unsanitised in paths. `--branch x/../../../../../tmp/…` makes reconcile write prereg bytes outside the WD (`repro/e12_branch_name_path.py`; I deleted the stray file).
- **m2.** Suppose a branch opens a batch that was reserved before the cut. Reconcile's `families_exposed` is then `[]` (the batch is only "advanced" in the collection), and main has no `open_batch` event, so `reader-packet` in main is refused (`repro/e6_e7_…py`).
- **m3.** Selections recovered after a crash (`recovered_interrupted`) are second-class. They are missing from `status.batches` (no label or role shown), `bank record` refuses them, so record-first can never be satisfied, and a re-`select` only gets the sampler's HOLD (`repro/h_held.py`).
- **m4.** A branch cut from a branch cannot be reconciled into main, even after its parent has been. This is a safe refusal and the workaround works (restore the parent, reconcile into it, re-export), but the error message says "untrusted parent".
- **m5.** An unpinned prior `typeHash` is only a warning, even for `checked_theorem` (T3). It should be an error for `checked_*` statuses.
- **m6.** Reader packets carry real case IDs (e.g. `CP05-…`), which appear to encode a population or cluster code. Consider packet-local opaque IDs. The questions are not checked for neutrality, by design.
- **m7.** Reconciling an older snapshot of an already-reconciled branch appends a second reconcile event. It is harmless but noisy.

## Tested and held

- **Bank, sampler path:**
  - Discovery draws are refused without the flag; unregistered or second selects are refused or held.
  - The journal recovers crashes after `select`/`open_batch`, and the exclusion is kept.
  - 8 concurrent selects, reconcile, export and status on one WD gave a valid chain and no lost events.
  - Collision and duplicate-open conflicts are flagged on honest reconcile, and `mutual_exclusion` is always "NOT certified".
- **Snapshots:**
  - Edits to the delta that rewrite a frozen field, drop a usage note or batch, insert a narrative into `selected`, empty `unresolved`, or change identities are all refused.
  - Cross-kind or cross-lineage reconcile is refused. A synthetic snapshot relabelled `real` is refused.
  - Restore and reconcile into a relocated main work.
- **Real bank:** metadata-only path. No original-text prefix appears in LEDGER, snapshot or status, and 3 unresolved items keep draws exploratory.
- **Reader packet:** contains only id, original and original_sha256, plus the questions.
- **Directory:**
  - A changed N source byte or an unlisted file is refused (exit 3), as are a tampered index file (without META recomputation) and a changed later-assembly source.
  - Search misses carry the "not evidence of absence" note, ambiguous last components are reported (12 candidates), and `show` reports same-name conflicts.

Not tested: `trace validate --run` through the CLI, because it runs `lake env lean` with cwd inside N, which is read-only for me. The same parsing was exercised via a redirected runner. I also did not test kill points inside `atomic_write` itself.

---

## Disposition (builder, CL-03): every finding repaired or explicitly qualified

Regression tests live in `tests/run_tests.py`: `CL03Ledger.test_B*/I*/minor*`, `CL03Directory`, `CL03Traces`. The
critic's reproducers are kept in `docs/critic_scripts/cl03/`; they carry absolute paths from the review sandbox.

| # | disposition | test |
|---|---|---|
| B1 | **Repaired.** A mutation is refused unless the working collection equals the ledger's last recorded state (after journal recovery). `status` shows the divergence. | `test_B1_out_of_band_collection_change_refused` |
| B2 | **Repaired.** `base`, `seq`, `branch` and `unresolved` are derived from the chained ledger on every load; any difference is refused. | `test_B2_snapshot_derived_fields_bound_to_ledger` |
| B3 | **Repaired.** The journal carries the families of the mutation (reconcile passes every branch family). Recovery also records the families of changed cases and changed batches, and keeps them all excluded. | `test_B3_crash_mid_reconcile_keeps_branch_exposure` |
| B4 | **Repaired** (also found independently by the investigator). Self-evidence is refused, and so is `sorryAx` in an evidence declaration's references. Checked statuses need `later.identifiers`. A `lean_file` is compiled as a module, and its axioms are printed by a **separate Lab-generated importer** between random sentinels, so the file's own output is never used. Its declarations must reference the priors. Linkage resolves by (assembly, name, type), not by name. A later assembly's evidence needs a run file. The same forged-output defect in `bin/cascadelab lean` dates from 0.2.x: it now verifies axioms by default. | `CL03Traces.*` (all 17 adverse traces refused) |
| I1 | **Repaired.** Preregistration IDs are compared against main and every earlier reconciled branch. Branch preregistrations are stored under `prereg/branch-<name>-<head12>/`, recorded in the event, exported and verified on restore. | `test_I1_branch_prereg_collision_flagged_and_portable` |
| I2 | **Repaired.** `branch` must equal the last chained `branch_from`; `NOTICE` must equal the code text derived from the hashed `kind`. | `test_I2_header_branch_and_notice_bound` |
| I3 | **Repaired.** Restores are built in a hidden sibling and renamed into place when complete. `export --handoff` *designates*: it chains a `handoff` event, after which the old WD refuses mutation, and `status` shows `authority`. | `test_I3_killed_restore_leaves_nothing_and_handoff_designates` |
| I4 | **Repaired.** Evidence is derived inside the Lab from the maintained collection file, which the original sampler validates and whose digest is recorded; hand-written evidence is no longer accepted. Empty evidence is refused. Conflicting entries keep their family excluded. Review needs a different participant and a stated rationale. Labels stay `exploratory` even after retirement. *Qualified:* participant IDs are declarations, not authentication. | `test_I4_history_evidence_conflicts_stay_excluded`, `test_unresolved_history_retirement_…` |
| I5 | **Repaired / qualified.** `META.json` now carries a digest over all its fields, which `dir check` verifies. `dir check --deep` regenerates N's index from the verified source and compares every file: the only check that catches a consistently re-hashed forgery (same boundary as the ledger chain). | `test_stale_or_tampered_index_refused` |
| I6 | **Repaired.** `used-by` excludes assemblies where the name denotes a different declaration and reports the conflict. `uses` flags references whose name exists with another type elsewhere. | `test_later_assembly_extension_and_conflict` |
| m1 | **Repaired.** Branch names are restricted to `[A-Za-z0-9._-]`, at most 64 characters, and may not be `main`. | in `test_I3_…` |
| m2 | **Repaired** (exposure): families of a pre-cut batch opened in the branch are read from the branch's batch record. *Workaround* (packet): run `bank open-batch` in main on that batch; it is already opened, so no new exposure, and the opening is recorded for packets. | `test_minor_duplicate_reconcile_and_precut_opening` |
| m3 | **Repaired.** Recovered batches appear in `status` and accept records. | — |
| m4 | **Qualified.** Reconcile into the parent first; the message names the cause. | — |
| m5 | **Repaired.** A missing type pin is an error for checked statuses. Pins are `typeHash` (Lean's 32-bit hash, a drift pin) and `typeSha256` (pretty-printed type, binders included). | `CL03Traces` |
| m6 | **Kept by protocol.** The standing draw protocol requires original record identifiers in what the reader sees. | — |
| m7 | **Repaired.** Already-imported branch events are skipped, so an older snapshot of a reconciled branch is a no-op. | `test_minor_duplicate_reconcile_and_precut_opening` |

**Also found and repaired while repairing** (not reported by either reviewer): `nchecks` matched only the quoted
form of Lean's sorry warning. Lean 4.35 prints backticks, so the `uses_sorry` check never fired under the pinned
toolchain. It now matches both (`test_sorry_warning_detected_in_both_forms`).

## Re-check disposition (critic re-check: `docs/RECHECK_CL03.md`)

The critic re-ran its attacks against the repaired Lab. It confirmed B1–B3, I1, I2, I4, I5 and the minor items
closed, and found B4, I3 and I6 only partly closed. Repairs:

| Finding | Disposition | Test |
|---|---|---|
| B4 (new hole) | **Repaired.** A checked status now needs `later.assembly` to be a loaded index, every `later.identifiers` entry to be a declaration of that index, and no later identifier to be a prior: a trace can no longer claim an N declaration (or a prior) as its later result. | `test_recheck_B4_I6_…` |
| I3 | **Repaired / qualified.** Only a snapshot exported with `--handoff` restores as writable main. Any other restore of main becomes a read-only reference copy (`reference_copy` event; mutation refused; a re-export grants nothing). Restoring the *same* handoff twice cannot be prevented by a file format; `reconcile` reports it as `duplicate_authority` and keeps every exposure. | `test_recheck_I3_…` |
| I6 | **Repaired.** `uses` on a name declared with different types in two assemblies returns `CONFLICT_same_name_different_type` with a separate answer per assembly, never one silently. | `test_recheck_B4_I6_…` |
