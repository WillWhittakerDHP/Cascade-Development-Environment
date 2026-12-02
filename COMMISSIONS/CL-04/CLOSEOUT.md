# CL-04 closeout — shared Cascade development environment (2026-12-01)

Executed by Claude (Opus 5.5) in a Claude Code cloud session from the CL-04 packet (checksums verified). One
integrated review target: PR `cl04/environment` → `main` (it contains all of PR #2 at `e704ede`). Separate,
undecided: branch `cl04/source-import` (import-only). Nothing merged, tagged or adopted.

## 1. Starting state, rechecked

| item | observed | consequence |
|---|---|---|
| visibility | **private** (`private: true`) at 22:2x UTC | privacy gate clear; pushes allowed |
| exposure | events show `PublicEvent` 17:57:34Z; release `cascade-runtime-1.0.0` published 19:25:38Z while public; private again by the CL-04 check. Asset downloads 26–28 each (mathlib-cache 2); traffic API reports 0 views/clones (may lag) | **see §8** |
| `main` | `feb0bc7` (unchanged) | — |
| PR #2 `cl03/deployment` | head `e704ede` (moved past the packet's `61f3214`: 4 commits on setup-script fetch; another session active at 22:23Z) | CL-04 built on `e704ede`; no force-push, #2 untouched |
| adoption | `COMMISSIONS/CL-03/ADOPTION.md`: Lab 1.0.0, Runtime 1.0.0 (Owner, 2026-12-01) | credited; not repeated. `verify-lab`: 191 files ok, unchanged |
| acceptance | `acceptance/2026-12-01-1` (at `61f3214`) and `-2` (at `62cca74`): two separate cloud sessions, every step exit as expected, corrupt artifact refused (exit 1), synthetic snapshot validated | **done**; reused, not repeated |
| N repair / Book III | no repair commission, return or adoption in the repository or packet; `VERSIONS.json` unchanged | N locked; B3-A01 held; nothing integrated |

## 2. Changed (commit on `cl04/environment`)

Guidance installed (README, `GUIDANCE/PHASE_A.md`, `PHASE_B.md`, `GUIDANCE/README.md`, `CLAUDE.md`, `AGENTS.md`) from
ChatGPT's drafts, whose base blobs were unchanged at `e704ede`. Reconciled: verified quickstart commands restored;
`gen small` needs an output file (fixed); tags/releases are Owner actions; pointer to the source-tree proposal.
`GUIDANCE/POST_CL03_HANDOFF.md` → `COMMISSIONS/CL-03/` (historical). `GUIDANCE/ENVIRONMENT.md` and
`ledger/README.md` statuses corrected (§4, §5). Research Register installed (§3). `lean-smoke` frees runner disk;
routine CI runs the register check. No change to N, Lab, Runtime or `VERSIONS.json`.

## 3. Research Register

- Installed: `RESEARCH/README.md`, 35 records, `scripts/research-register.py` (adds alias lookup and alias/ID
  collision check), `RESEARCH/tests/register_selftest.py`. Receipt: `RESEARCH/MIGRATION.md`.
- **Coverage is partial.** N's `LIVE_MATHEMATICS.md`/`OBLIGATIONS.md` and Book III's `OPPORTUNITIES_AND_OBLIGATIONS.md`
  were not available anywhere CL-04 could look (repository, packet, Drive, the Mac's Downloads/Documents). Records
  come from N's native §9.3–9.4, the closeout findings, MATH_RETURN O-1…O-4, T2-brief citations and the
  gen9-recovery branch; five records carry partial (one-line) sources. Every cited Lean declaration was resolved in
  N's directory (16/16 names; two expression-form references corrected).
- **Structural tests:** `check` → 35 valid; selftest 19/19 PASS (add; change kind/targets; defer needs disposition;
  reopen; resolve leaves live view but stays retrievable; merge duplicates via qualified alias; old ID resolves;
  dangling link, invalid status, duplicate alias, alias shadowing an ID all rejected; removing an unreferenced draft
  is clean; removing a referenced record is caught; `check` disclaims mathematical authority; concurrent dispositions
  on two branches produce a git merge conflict, not last-writer-wins).
- **Discovery without the history:** `python3 scripts/research-register.py list --target 'Book III'` → 10 live
  records (STATE/TIME/PERSIST/OBS, distinct bearers, per-report retraction, inquiry progress, blob bearers, rival log
  semantics, C1's downstream consequence); `show N:OBLIGATIONS:STATE` resolves the old ID to its record.

### Three review perspectives, demonstrated on CL-01/02 T2 (Book II lifts) and N as candidate

Existing evidence only; no new mathematics; not a substitute for independent review of future work.
1. **Prospective (Phase A)**, from the frozen T2 question and the register: proposes (a) `n-oq-edge-element-meaning`
   — T2's five supplied readings are exactly rival element-level readings, a discriminator for which N's lift theorems
   already characterize; (b) `correlated-supply-without-listing` (S2) — variant VK is a bounded instance; judges
   `distinct-bearers` not relevant. Verified that `Organization.Lift.ex_compVia_iff`,
   `UnmetWitnesses.witnesses_do_not_meet`, `MatchingComposition.matching_cov_not_matching` exist in N.
   Caveat: the register as of T2's start cannot be reconstructed; the current one was used.
2. **Retrospective (Phase A)**, against the T2 return (MATH_RETURN O-3): both arms *independently re-derived* N's
   non-entailments — agreement, not reuse (`dir used-by ex_compVia_iff`: 0 direct users in N; no trace shows reuse).
   Newly exposed: the first-order `Matching` encoding is exact only for two-member regions →
   `matching-encoding-hypothesis`. `ORG-EDGE`/§9.4.3: examined, **not** discharged → record stays open with T2 as
   evidence; identity of ORG-EDGE with §9.4.3 left unasserted.
3. **Adversarial (Phase B)**, against N's Book II and the register's dispositions: challenges C1's `deferred`
   status as understated — the false §3.3 remedy would be inherited by any Book III work supplying partially decided
   records; record retargeted to Book III with the safe alternative. Challenges `gen9-recovery-over-n`: the branch
   *claims* results follow from N's laws; kept `open` (not resolved) until built, axiom-audited and
   inheritance-reviewed.

## 4. Deployment and acceptance

- Runtime release: 9 assets present, names/sizes as pinned; private authenticated retrieval re-verified in this
  session (`provision-session.sh` exit 0, ready 150 s; Lean `eb6cafb7290e`, build key `b599a8bacccffdd4`).
  Nothing republished.
- Acceptance block, this session (exit codes): `session-check` 0; `ask book1_small` 0 (3× determined yes);
  `relational … --kernel` 0 (`kernel_checked`, validation agree); `dir show … --source-lines 3` 0; `verify-n` 0
  (374 checked); `cascade-runtime status` 0. Corrupt-artifact refusal and synthetic portability: reused from the two
  acceptance sessions (§1), not repeated. This session is a third separate session; CL-04 does not claim it as one
  of the required two.
- **Setup-script caching** is not available while private (setup phase has no credentials); documented as such,
  in-session provisioning is the path. Not a blocker.
- CI: `lean-smoke` failures 46752060268 and 46759260492 were runner disk exhaustion (log: "No space left on device"),
  fixed by a cleanup step. Routine runs at `a2c91a7` (46755960533, 46755972528) succeeded. CL-04's own PR runs are
  listed in the PR body.

## 5. Protected ledger

- Store created: Owner's Drive folder "Cascade Protected Ledger Store (restricted)" — owner-only (permissions
  checked), inherited permissions disabled — with `CURRENT_HEAD.txt` (head `1b2a495d…`, writer none, snapshot **not
  yet placed**). No bank content, narrative or exposure metadata was read or written.
- Synthetic two-context test (separate scratch homes; Lab 1.0.0): handoff export 0; wrong `--trust` refused (exit 3,
  "trusted checkpoint is not in this history"); edited snapshot refused (exit 3, "does not match its content_sha256")
  by both `restore` and `validate-snapshot`; correct restore 0; handed-off copy refuses `prereg` (exit 3); second
  restore of the same handoff succeeds (the tool cannot prevent it) and `reconcile` reports `duplicate_authority` +
  `duplicate_family_reservation`; return export + validate 0. The delivered demo (`examples/ledger_demo/run_demo.sh`)
  reran clean (planted collision flagged, `NOT certified`).
- Not demonstrated: real snapshot retrieval from the store (not placed yet). D1/D2, D3, Mac history: unchanged gaps.

## 6. Source tree

`cl04/source-import` = `cl04/environment` + one import-only commit (`CASCADE/`, 374 files, and
`sources/N/NATIVE_MANIFEST.sha256`). `scripts/import-native-source.sh verify-commit` from a clean `git archive`:
374/374 match `554151c1…`, count exact; one-byte negative control fails (exit 1, content mismatch). Proposal and the
remaining switch-over steps: `SOURCE_TREE.md`. Source selection unchanged.

## 7. New-investigator readiness (this session)

README → Phase A guide → `VERSIONS.json` (N `023f045e…`) → `session-check` (fresh directory bound to N) →
existing Lean-backed question: `relational …relational_implication.json --kernel` (`kernel_checked` — a theorem about
the declared family, not about encoding adequacy) → source lookup: `dir show Organization.Correspondence.cback_graph_iff`
→ independent bounded discriminator: Lab `oracle` (8-world enumeration) vs N `ask` on `tests/fixtures/book1_small.json`:
**5/5 agree** (3 determined yes, 2 underdetermined {yes,no}). Both admit inputs through N's parser, so a shared
parsing error would go undetected → register lookup `list --target 'Book III'`.

## 8. Exposure (Owner attention)

**Update (after CL-04):** the Owner has made the repository public by choice. The note below records the earlier
window only; the material described is now public in any case. The boundary still in force: no case-bank or
ledger material and no credentials in Git.


The repository was public for a window on 2026-12-01 beginning 17:57:34Z; during it the N archive, CascadeLab, the
runtime kit and (from 19:25Z) the release assets — including the compiled N build and closure — were downloadable.
No credentials, bank archive, ledger snapshot or narratives were ever committed (checked: `.gitignore` rules, tree
listing, ledger README). Download counts (~27 per asset) are consistent with the ~20 CI runs and 3 sessions after
publication, but GitHub does not attribute them, so outside access cannot be excluded. No history rewrite or asset
deletion was done: making material private again does not unsee it, and deletion would destroy evidence.
