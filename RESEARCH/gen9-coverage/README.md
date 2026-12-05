# Gen 9 coverage follow-up

Follow-up to the Gen 9 recovery, under `COMMISSIONS/GEN9-COVERAGE/COMMISSION.md`. Research material: nothing here is
adopted, and Version N is not modified.

- `COVERAGE.md` — what the newly read sources add or change, the Lean established, the mathematics still open, and an
  account of every planning passage and archive.
- `lean/` — nine research modules over locked Version N.
- `LEAN_BUILD_AND_AUDIT.log` — result of the build and axiom audit.
- Register edits are in `RESEARCH/records/` (12 new records dated 20261202; 31 amended).

Reproduce:

    . scripts/env.sh && scripts/provision-session.sh --full
    RESEARCH/gen9-coverage/lean/build.sh --axioms
    python3 scripts/research-register.py check
    python3 -I -B RESEARCH/tests/register_selftest.py
