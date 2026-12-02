# Repository visibility: public (Owner decision, 2026-12-01)

**Decision:** the Owner made the repository public on 2026-12-01 (17:57 UTC; GitHub `PublicEvent`) and then directed
that the deployment rules be changed: "change the deployment rules. it will stay public for now."

**What this amends:** the CL-03 deployment addendum's rule never to make the repository public, and the README's
"keep this repository … private". The commission text is left as written; this record and the README's *Access,
rights and safety* section now govern.

**What still holds:**
- Visible is not licensed: no open-source or other license to Owner material is granted.
- Never commit or attach to a release: case narratives, the bank archive, prior-draw metadata, blinded case
  assignments, ledger snapshots, exposure records, or any secret. When the repository was made public, no such
  material was in any branch or commit; on 2026-12-01 this was checked across all of them.
- No credentials in chat, logs, repository files or environment variables.

**What was public as of this decision:** the canonical Version N archive (`sources/N/`), CascadeLab 1.0.0,
CascadeRuntime 1.0.0, the guidance and commission documents, CI logs, and the runtime release assets (Lean, Mathlib
and dependency builds, with their licenses).

**Consequences:**
- New Claude Code sessions start ready because the environment setup fetches the release over the public download
  URL. If the repository is made private again, that route closes and sessions provision themselves (≈3 min).
- `CascadeLab/docs/BOOK_III_INTEGRATION.md` and `CascadeLab/INPUTS/bank_sampler/README.md` inside the adopted Lab 1.0.0
  still describe the repository as private. They are corrected in the next Lab version, not edited in place.

Reversing this is an Owner decision. Record it here and update the README section.
