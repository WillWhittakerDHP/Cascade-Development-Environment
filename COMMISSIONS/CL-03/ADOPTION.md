# Adoption: CascadeLab 1.0.0 and CascadeRuntime 1.0.0

**Decision (Owner, 2026-12-01):** "I formally and officially accept Cascade lab and Cascade runtime. Please set both
version numbers to 1.0.0."

| component | version | identity | what changed at adoption |
|---|---|---|---|
| CascadeLab | **1.0.0** (was the CL-03 candidate 0.3.0) | `CascadeLab/MANIFEST.sha256`, SHA-256 `4789a058c003b0b25800a80c757ba1cb0e19423c6b90daa74e0a850d7df35795` (191 files) | version strings and adoption labels only (`VERSION`, `cascadelab/__init__.py`, `START_HERE.md`, `CHANGES.md`, `CAPABILITIES.md`, `docs/BOOK_III_INTEGRATION.md`, manifest). Base: commit `125602a`; 101/101 `selftest --lean` there |
| CascadeRuntime | **1.0.0** (already its version; was the CL-02 candidate) | lock `RUNTIME_LOCK.json` `f677f22b5b865fbe43a6ff95c20af0a84edfda6f29b541489b88f36083f15a1e`; `MANIFEST.sha256` `25ebccf0e54795393ab5797e5d2fcf3a7810254261dfef996eb10286d89dd85e`; private release `cascade-runtime-1.0.0`, `BUNDLE.json` `b11d7e14…` | nothing: byte-identical; status in `VERSIONS.json` only |

**Unchanged by this decision:**
- Version N stays locked; its bounded repair is still pending separately.
- The Book III hold (B3-A01) stays in effect.
- PR #2 (`cl03/deployment`) is not merged by this record. `main` carries the adopted tools once the Owner merges it.
- No tag was created. Claude sessions cannot push tags; the Owner may tag the merged commit, e.g. `cascadelab-1.0.0`.
- Deployment status stays as `GUIDANCE/ENVIRONMENT.md` records it (partially verified until the two cloud-session
  acceptance runs are done).

**Later changes** follow `CascadeLab/PROCEDURE.md` §3 and the README's versioning: a change to the Lab is a new
version (1.0.1, 1.1.0, …); a runtime change is a new lock entry and release tag. Neither 1.0.0 is edited in place.
