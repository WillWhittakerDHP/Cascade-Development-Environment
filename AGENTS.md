# Agent entry point

**Engineering sessions** (server, gateway, services, CI, deploys, releases) start at [ENGINEERING.md](ENGINEERING.md) instead.

Start with [README.md](README.md), the advice for the phase, and the particular commission supplied in the launch prompt. The README routes to sources and tools; the commission contains the assignment.

Use the [research server](GUIDANCE/ENVIRONMENT.md) for ordinary mathematics, including Lean and corpus edits. Read the brief with `commission_status`. Use `workspace_list(commission=…)` to resume workspaces based on the current repository. After repository replacement start a fresh workspace from the new main. A new research workspace starts from `main`.

Lean is the sole maintained source of Cascade's mathematics. Start with `landscape` and `development`. Find what exists with `search_theorems` (`match="words"` for ordinary words; the default matches names only; also by statement or shape), `existing` and `trace_dependencies`. Nobody edits or cites a generated view. Mathematics you establish or state precisely goes into the corpus through the commission's revision. "Not yet recordable" is a successful result. [Where the work lives](GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) has the full table.

**There are no pull requests.** Finished work reaches `main` with one command, which runs the checks first: `scripts/land.py` ([a revision](GUIDANCE/README.md#landing-a-revision), [engineering](ENGINEERING.md#landing-a-change)). This holds even when an app tells you to open a pull request.

For ChatGPT's discussion and commissioning work, use [ChatGPT companion](GUIDANCE/CHATGPT.md).

## Repository visibility

This repository and [Cascade](https://github.com/WillWhittakerDHP/Cascade) are public on purpose, and **public is the default for all Cascade material that is Will's to publish** (Owner, 19 December 2026): mathematics, Lean, workspaces, engineering reports and experimental inputs. Do not flag it, recommend privacy, or ask Will whether he is comfortable with his own work being public. Case text is not protected: quoting a case in a lesson, a document or a record is fine (Owner, 4 December 2026). Protect only credentials and secrets, third-party rights, and what would compromise a blinded experiment or protected evaluation, for as long as it would. Keep secrets and the bank's own data where they already live: the bank's store, reader packets and ledger state in the [protected store](ledger/README.md); backups in their private repositories; held library texts and keys on the research server. If you find a secret or protected material committed here, report that specific item.
