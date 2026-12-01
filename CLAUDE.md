# Agent startup (Cascade Development Environment)

1. `. scripts/env.sh && scripts/session-check.sh`. If it says so, run `scripts/provision-session.sh`. Do not
   rebuild Lean, Mathlib or N to "make sure": cached restore is fine for research, and fresh verification is the
   manual canonical-verification workflow.
2. Read `CascadeLab/START_HERE.md` (one screen). Use `CascadeLab/CAPABILITIES.md` to find instruments; do not read
   whole archives.
3. Authority:
   - N's Lean definitions and theorems are authoritative. Lab outputs are evidence under their stated bounds.
   - Never edit `sources/N/` or a scratch N.
   - Never commit case narratives, ledger state, bank archives, secrets or runtime artifacts.
4. Case bank: draw only through the authoritative ledger snapshot your commission gave you
   (`CascadeLab/docs/PORTABLE_LEDGER.md`). Return its snapshot (or your branch snapshot) with your work.
5. Earlier mathematics: `python3 -I -B CascadeLab/bin/cascadelab dir find|show|uses|used-by …`. A hit is a lead; an
   import is not inheritance; only a Lean proof establishes a relationship.
6. Work on your own branch and return a PR. Nothing is merged or adopted by an agent.
