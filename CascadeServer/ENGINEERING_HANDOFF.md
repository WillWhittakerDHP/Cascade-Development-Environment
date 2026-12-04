# Engineering handoff (lead engineer)

Read this first if you're the next lead engineer. Updated **4 December 2026, 05:10 UTC**, by the session that took over the server on 3 December. Working notes for the Owner are in [NOTES_DESIGN_PRESSURE.md](NOTES_DESIGN_PRESSURE.md). The approved design in flight is [DESIGN_COMMISSIONS.md](DESIGN_COMMISSIONS.md) (PR #79; the Owner merges it).

## Live state
- **Deployed:** `main` via `apply.sh`. `apply.sh --log` shows every deploy: who, commit, steps and result.
  - The guard refuses concurrent deploys, unmerged commits and deploys that would drop the live commit.
  - Three agents deploy (lead engineer, CascadeLibrary, sometimes the register migration). All go through the guard.
- **Run e2e after every deploy:** `sudo bash /opt/cascade/src/CascadeServer/tests/e2e.sh`. The `bank` step skips itself on the real bank.
  - 1.1.1 broke Lean checks for about 10 minutes because e2e wasn't run after step 60 (#82 fixed it).
- **CascadeLab 1.2.0 adopted and live** (sealed claims, reference shelf; `COMMISSIONS/CascadeLab-1.2.0/ADOPTION.md`); post-deploy: same head, 11 events, 81 excluded families.
- **Bank:** real Gen 9, ledger head `88396552…`, 11 events. Test batch `b3a01-bankertest-002` closed (`withdrawn`). Never draw genuine families for testing: use `CascadeServer/tests/bank_close_test.py` and `protected_text_test.py` (synthetic, in-process).
- **Research memory:** private repository `WillWhittakerDHP/Cascade-Research-Memory`, branch `research-memory`. Its key is only there; `Cascade` (public) has no deploy keys.
- **CascadeLab 1.1.1:** every tool resolves its foundation from `VERSIONS.json` `cascade.active_release` (`scripts/foundation.py`; `cascade_versions.py` for builds). There is no `adopted` key.
- **Case-text check:** the bank's `/contains_protected` is called by the gateway before publish, memory writes and library registrations. It fails closed.

## Waiting on the Owner
- #79 (design): approved, for the Owner to merge. One open question: does `participant_id` survive as an optional role label inside a commission, or do the per-participant rules become per commission?
- **Participant ids (Owner, 4 Dec):** kept; the lead issues them with `participant_issue` (role + creation order in the commission, e.g. `critic-2`); the phase comes from the commission number's letter (A/B → phase skill).
- #86 (commission records and tools, #79 step 1) awaits the Owner's review.
- Token `tefd86aac` (pasted in chat) is still active. The Owner revokes it once the cloud environment uses `t502efb4e`.
- #53 and #54 are superseded by #76 and can be closed.

## Next work (in order)
1. Compaction commission, per #79: records and tools (#86, done, in review), then hooks (lead **and** specialists stop), then commission identity and audit, then the resolution gate, then the RETURN_CONTRACT proposal. Each step is a PR; **don't merge your own PRs for this commission.**
2. Engineering to-dos (the Owner's list, 3 December):
   - library role rules and research restrictions (these wait on commission identity);
   - the request-ID rule documented on every tool;
   - 1.2.0 items.
3. **Specialist tools only exist under the name `cascade-lab`.** The agents in `.claude/agents/` allow `mcp__cascade-lab__*` only.
   - Sessions using the claude.ai connector (registered as `Cascade_Lab`), or without `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN`, give them no server tools.
   - Check the cloud environment's variables, or add the connector's names to the agents' `tools:` lines.

## Access
- Admin: SSH from the Owner's Mac (`ssh cascade-lab`, as `cascadeadmin` with sudo), through Desktop Commander on the linked Mac.
- GitHub: the Mac's `gh` is the Owner's account. Agents' merges appear under his name, so check a PR's branch and title before merging (#67 was merged in error).
