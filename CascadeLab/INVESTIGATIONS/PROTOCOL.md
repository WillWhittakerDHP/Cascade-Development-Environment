# Paired investigation protocol (CL-01) — identical for both arms

Frozen before dispatch, 2026-12-01 ~10:36Z. Briefs: /home/claude/sealed/T{1,2,3}*.md (SHA-256 in /home/claude/sealed/SHA256SUMS), written by an independent author without access to the Lab.

Common to both arms:
- Same brief, same acceptance criteria, same budget (as stated in the brief), same obligations for proof, criticism and adverse controls. Do the mathematics; do not treat speed as the goal.
- Canonical N (locked, read-only): source /home/claude/inputs/N/NATIVE; scratch build at /home/claude/build/N_NATIVE/LEAN (already built; `.lake/build/bin/cascade` is N's CLI). Lean 4.35.0: `export PATH=/home/claude/toolchain/lean-4.35.0-linux/bin:$PATH`. Check Lean files with `cd /home/claude/build/N_NATIVE/LEAN && lake env lean /ABS/PATH/File.lean`. NEVER create, edit or delete files under /home/claude/build/N_NATIVE or /home/claude/inputs; NEVER run `lake build`/`lake update` there; put every file you write under your OUT directory. Set `PYTHONDONTWRITEBYTECODE=1` when running N's Python tools.
- Recovered historical sources are available to both arms: /home/claude/pkg/RECOVERY (RECOVERY.md, STARTER_SOURCES/, recover.py, instrument_candidates.tsv). Do not open case-bank narratives or historical draw narratives. Do not perform case-bank selections.
- Machine: 2 shared cores; other investigators run concurrently. Note contention if it matters.
- Outputs in OUT: RESULT.md (acceptance criteria checklist: each criterion → met / not met / partly, with evidence file paths and exact commands), MEASURE.json (wall-clock start/end via `date -u`, number of your tool calls, lines of code authored, lines of code repaired/edited in pre-existing tools, number of Lean runs and how many succeeded, errors encountered and how resolved, coverage achieved, anything the budget forced you to skip), and all raw outputs. Preserve failures and abandoned attempts (briefly) rather than deleting them.
- Do not claim more than the evidence shows: distinguish N answers, refusals, execution failures, independent-method agreement, kernel-checked statements and conjectures.

Arm differences:
- LAB arm: your own copy of CascadeLab 0.1.0 at /home/claude/arms/lab_TX/CascadeLab (start with its START_HERE.md). Use `export CASCADELAB_WORK=/home/claude/arms/lab_TX/work CASCADELAB_N=/home/claude/lab/work/N` (the scratch N root that links to the shared build). You may extend or repair your Lab copy following its PROCEDURE.md (record each change: files, why, test); do not edit anything outside your arm directory.
- NO-LAB arm: you must not read, list, search or execute anything under /home/claude/lab, /home/claude/arms/lab_*, or any path named CascadeLab. Build whatever you need yourself (you may reuse recovered sources).
