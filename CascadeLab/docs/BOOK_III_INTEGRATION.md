# Using CascadeLab from Book III (Phase A)

**Lab version:** CascadeLab 1.1.0 (manifest `MANIFEST.sha256`); 1.0.0 adopted by the Owner 2026-12-01. Previous: 0.2.1 (the CL-02 return,
recoverable from `CascadeLab_CL02_Return.zip`; 0.2.0 and 0.1.1 in its `PREVIOUS/`).
**Cascade:** the foundation selected by `VERSIONS.json` (adopted: N-r2; original N with `--foundation N`), Lean 4.35.0 (commit `eb6cafb7…`), Mathlib `56a00585…`. Below, "N" names the selected native source.
**Execution resources:** CascadeRuntime 1.1.0 (sibling kit, separately versioned; never imported by mathematics).

## Import direction (never reversed)

Book III mathematics → may cite Lab *results* as evidence. Lab → reads N (scratch build) and calls
N's Lean entries from files kept outside N. **N and Book III Lean sources never import Lab code.**
A Book III Lean development that wants a Lab-found witness copies the witness *as a Lean term* into its
own file and proves the statement there; the Lab's generated Lean files are scratch, not library.

## Minimal invocations for Phase A work

```sh
export CASCADELAB_WORK=$PWD/work; bin/cascadelab up --bundle RUNTIME_BUNDLE_DIR   # or --network
bin/cascadelab selftest --lean
# A family of candidate states/histories → is the queried state determined? (kernel-checked verdict)
bin/cascadelab relational my_family.json --kernel
# Rival observation notions on a finite update system (enumeration vs product vs descent)
bin/cascadelab history --system my_system.json --obs trace,final_key,each_key
```
```python
from cascadelab.finite import history as h          # System, key_classes_agree(group=…), coarsest_partition
from cascadelab.finite import relational as fr      # independent enumeration of a relational family
from cascadelab.lean import relational as lr, client # ask_term / lean_source / kernel_snippet; ask_relational
```
The relational spec format is in `cascadelab/lean/relational.py`. To encode "histories compatible
with a log", choose the encoding your claim needs and state its equivalence hypothesis:
`history.listed_spec_from_runs` makes **one table per run**; for claims about distinct current
states build one table per state with `lean.relational.ask_term` (as the T3 Lab arm did).

## Runtime and foundation changes

*Implemented in CascadeLab/CascadeRuntime 1.1.0 for N-r2; the operational steps for any later foundation are in
`GUIDANCE/ENVIRONMENT.md` ("Adopting a future foundation"). The plan written for CascadeLab/CascadeRuntime 1.0.0 follows as its record.*

- **Cache invalidation by source identity, never silent substitution.**
  - The compiled-N cache is keyed by SHA-256 over (N manifest digest, Lean commit and target, every package pin).
  - Every artifact digest is pinned in `RUNTIME_LOCK.json`.
  - A repaired N gets a new archive and a new manifest digest, so it gets a new key. Provisioning it with the
    current kit refuses the N-specific parts: `check_project` refuses a manifest that is not N's, and the n-build
    key differs.
  - Nothing compiled for N is reused for the repaired version. Mathlib and the toolchain are reused only if the
    pins are unchanged.
- **To adopt a repaired N:**
  1. Add its archive and manifest digests and file count to `RUNTIME_LOCK.json` as a new `n` entry (a new
     runtime minor version).
  2. Build it once: `provision --fresh` (a fresh kernel check).
  3. `pack --kinds n-build`, then `pin`.
  4. Keep the N entry of 1.0.0 for reproducing work done against N.
- **If the repair drops `tools/__pycache__/` (F1 remedy b),** nothing in the runtime depends on those files.
  - The Lab's `verify-n` will check the new manifest exactly.
  - Unlisted files are refused in both tools, so a leftover `__pycache__` from an old checkout is reported, not
    accepted.
- The Lab pins N in `cascadelab/__init__.py`, and a repaired N is a Lab update too: new digests, the same
  instruments, and the selftest rerun against it.

## Boundaries Book III should keep in view

- A `kernel_checked` relational verdict is a theorem about the **declared finite family**; that the
  family faithfully represents a record, log or observation is a separate claim the commission must
  justify (and, for inspection records, test under the standing independent-draw procedure).
- Book I answers have **no kernel route** through `ask` (MATH_RETURN O-2): cite compiled evaluation
  as such, or prove from definitions.
- Generic finite instruments (`history`, `relations`) adopt **no** state, history or recorder
  semantics; recovered Book III probes are retained as challengers/evidence only.
- **Case bank:** one authoritative writable ledger per active commission, handed over as a portable
  snapshot (`docs/PORTABLE_LEDGER.md`). Until D1/D2 IDs, the D3 registration/reservations and the maintained
  Mac history are reconciled, every draw is exploratory; do not open a potentially reserved D3 narrative or
  call a new challenge D3.
- Lab changes made during a Book III commission follow `PROCEDURE.md` and return as a small,
  separately versioned Lab update (the T3 arm's 0.1.1 history patch is the worked example).
- Native authority: `oracle` and `book1-diff` evaluate only what N's parser accepted. `oracle --unvalidated`
  output is exploration, not evidence about N.
- `history` returns `agree: null` / `not_compared` when the word enumeration was truncated. Only `agree: true`
  with `word_bound_complete: true` is a complete bounded comparison.
- Carried forward unchanged (source registers not modified):
  - From the N closeout: **C1–C5, D1, F1**, for the separate N repair.
  - Mathematical opportunities: **O-2** (Book I instance certification through a kernel-reducible checker) and
    **O-3** (observations, evidence only).
  - Every `LIVE_MATHEMATICS.md` and `OBLIGATIONS.md` item, byte-identical in the closeout's `BOOK_III_CARRY_FORWARD/`.

## CL-03 additions: what a commissioner actually has

**Independent draws (entitlement, not quota).** The lead investigator, a distinct mathematical subagent, a critic
and a substantive independent reviewer may each register and draw their own families when the mathematical
purpose warrants it (`prereg` carries `role`, `participant_id`, `purpose`, optional `repair_of` and
`regressions`). Default 4–5 distinct families spanning domains per substantive batch (`bank rule WD --families 5`
builds a metadata-only stratified rule); 12–15 families across lead/critic/reviewer is a reasonable total for a
major investigation, not a target. A technical-only critic may need no draw. Reviewing the lead's cases tests the
treatment; a fresh draw tests problem choice and assumptions — both are legitimate. A blinded reader of the same
cases gets `bank reader-packet` (originals + neutral questions only), not a fresh draw. After a repair: keep the
case as a regression, preregister the new claim with `repair_of`, and draw distinct families (earlier draws are
excluded automatically). Freeze readings with `bank record --kind reading` before any `--kind formalization`;
`status` reports the order per batch.

**Isolated agents.** Coordinator draws (or reserves) centrally in the authoritative WD, then hands out reader
packets. If an agent must draw in isolation: `bank export WD base.json` → agent `bank branch base.json WD2 --branch
critic-1` → … → `bank export WD2 critic.json` → coordinator `bank reconcile WD critic.json`. Duplicate families,
batch-ID and preregistration collisions are flagged; affected independence claims are treated conservatively.

**Earlier mathematics.** `bin/cascadelab dir find|show|module|uses|used-by|cites` over a source-bound index
(`dir build` once per N; refused when stale). `bin/cascadelab trace validate` for optional inheritance traces.
See `docs/INHERITANCE_REVIEWER.md`. A directory hit is a lead; only a Lean proof establishes an inheritance.

**After the authorized N repair.** Do not substitute: when the Owner names the adopted repaired baseline, (1)
extract it and verify its own manifest, (2) runtime: new `n` entry + `provision --fresh` + `pack --kinds n-build`
(Lean/Mathlib reused only if pins equal), (3) `bin/cascadelab dir build` (the old index is refused automatically:
it is bound to the old manifest digest), (4) re-validate any inheritance traces — prior `typeHash`es that changed
show up as STALE citations, (5) pin the new digests in a Lab update and rerun `selftest --lean`.

**Shared environment and CI.** The private repository `WillWhittakerDHP/cascade-development-environment` carries
the selected N archive, this Lab and the runtime kit; runtime artifacts are private release assets. See its
README for cloud sessions, `scripts/session-check.sh`, and the two verification tiers (routine cached integration;
manual independent canonical verification).
