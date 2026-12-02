# CL-03 recheck of `CascadeLab_final` (critic)

Setup: the reproducers were adapted under `out/r2/repro/`, each with an `.out` transcript, using `CASCADELAB_WORK=work2` and a fresh N index rebuilt at `out/r2/Nindex`. All draws were on synthetic banks.

| # | verdict | evidence |
|---|---|---|
| B1 | repaired | `e1`: after the out-of-band edit, `prereg` is refused with "working collection differs from the ledger's last recorded state". |
| B2 | repaired | `e11`/`e11b`: a forged `base` is refused with "snapshot fields ['base'] disagree with its chained ledger". An honest reconcile still flags the duplicate. |
| B3 | repaired | `e5`: after the crash, `syn-family-2` is in the exclusion set (`families_of_changed_cases`), and the 4-slot evaluation draw now HOLDs instead of selecting it. |
| B4 | **partially repaired** | Self-evidence, sorry evidence and unpinned priors are refused (`r_traces`, `r_dir`). **New hole R1:** `later.identifiers` is not required to belong to `later.assembly`. Prior = `SuffOn`, identifiers = `[Cascade.Sufficiency.suffOn_mono]`, evidence = that N lemma gives `valid=True checked_theorem` for an unrelated "Book III" claim (`r2/R1_N_lemma_named_as_later_identifier.json`, CLI exit 0). Repair: resolve each identifier in `later.assembly`'s index and refuse identifiers from prior assemblies. |
| I1 | repaired | The second branch's `prereg_id_collision` is flagged. Both files are kept (`branch-agent-<head12>/`), exported in `prereg_files`, and restored after relocation (`i1_check.out`). |
| I2 | repaired | A relabelled branch or a free-text NOTICE breaks `status`/`export`: "header branch 'main' differs from the chained branch_from…; NOTICE does not match the ledger kind". |
| I3 | **partially repaired** | Fixed: a killed restore leaves the target absent. The hidden `.restoring-*` sibling is complete but labelled a branch (`e8b.out`). A handed-off WD refuses mutation and refuses to be a reconcile target. **Not fixed:** designation is not exclusive. Restoring the same `--handoff` snapshot twice, a pre-handoff snapshot, or a later plain export of the handed-off WD yields three or more copies that all say `authority: writable main`, and each drew the same family (`r_handoff.out`). Repair: let restore claim authority only from a handoff snapshot, and only once (record the handoff nonce, and make later restores of it or of older heads non-authoritative branches). Plain exports of a handed-off WD should restore read-only. |
| I4 | repaired (qualified) | A conflicting entry keeps its family excluded (`syn-family-1`). Hand-written evidence is gone. A fabricated but sampler-valid collection plus a second declared ID still retires the item, but labels stay `exploratory` (`r_i4.out`). |
| I5 | repaired (qualified) | A META-only edit is caught ("META.json was edited"). A consistently rehashed forgery is only caught by `--deep` (not run, for time). |
| I6 | **partially repaired** | `used-by` excludes the clashing assembly and reports the CONFLICT. `uses Cascade.Sufficiency.SuffOn` with CriticClash listed first still answers silently for CriticClash, with no conflict flag. |
| m1/m3/m7 | repaired | Branch path refused by the name rule. Recovered batch shows in `status` and accepts `record`. An older snapshot of an already-reconciled branch is a no-op. |
| m2 | repaired / workaround | The pre-cut batch's family now appears in `families_exposed`. `reader-packet` in main is still refused until `open-batch` is re-run in main. |

Held again: concurrency (8 processes), the crash after select/open, discovery refusal, reader-packet fields, and a nested branch reconciling through a parent copy.

Not tested: lean_file evidence with `--run` (the verifier runs `lake env` with cwd inside N), `dir check --deep`, and snapshot delta edits (my script used the old `history-evidence` interface).
