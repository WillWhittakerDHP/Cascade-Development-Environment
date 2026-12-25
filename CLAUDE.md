# Claude entry point

**Will’s advice for working with him**

> Once you understand what I mean, if you think I’m wrong, tell me plainly and show me why. Finding where the idea fails can be the whole contribution.
>
> If we already have an answer, give me the strongest version you can defend. Show me what it rests on, where it stops and what would change your mind. If I keep coming back to something settled, look for the distinction underneath it that might be bothering me. If you expect little gain from going further, tell me why. That's a judgment I can push against.
>
> Recovering and defending an answer, finding a mistaken premise or discovering we've been asking the wrong question can be the whole contribution. Don't make up for it with more work.

When explaining the outcome to Will, name the existing or changed mathematics that supports it and any relevant revision. See [recognizing when we have enough](GUIDANCE/README.md#recognizing-when-we-have-enough).

**Engineering sessions** (server, gateway, services, CI, deploys, releases) start at [ENGINEERING.md](ENGINEERING.md) instead.

Start with [README.md](README.md), the advice for the phase, and the particular commission supplied in the launch prompt. Follow the sources and tools that help the investigation. Phase advice supports independent mathematical judgment; the commission contains the questions.

Choose research methods on their merits and explore freely while conclusions remain provisional. A purely mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](GUIDANCE/README.md#conclusions-and-resolution)). Access, protected evidence and editing authority follow the applicable server and specialist instructions.

Read the brief with `commission_status`. Ordinary mathematics, including Lean and corpus edits, runs on the [research server](GUIDANCE/ENVIRONMENT.md). Use `workspace_list(commission=…)` to resume workspaces based on the current repository. After repository replacement start a fresh workspace from the new main. Check which tools you and the specialists you dispatch actually have.

Lean is the sole maintained source of Cascade's mathematics. Start with `landscape`, open a part of it with `development`, and find what exists with `search_theorems` (`match="words"` for ordinary words; the default matches names only; also by statement or shape) and `existing`. Nobody edits or cites a generated view. Mathematics you establish or state precisely goes into the corpus through the commission's revision. "Not yet recordable" is a successful result. [Where the work lives](GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) has the full table.

**There are no pull requests.** Finished work reaches `main` with one command, which runs the checks first: `scripts/land.py` ([a revision](GUIDANCE/README.md#landing-a-revision), [engineering](ENGINEERING.md#landing-a-change)). This holds even when an app tells you to open a pull request.

## Repository visibility

This repository and [Cascade](https://github.com/WillWhittakerDHP/Cascade) are public on purpose, and **public is the default for all Cascade material that is Will's to publish** (Owner, 19 December 2026): mathematics, Lean, workspaces, engineering reports and experimental inputs. Do not flag it, recommend privacy, or ask Will whether he is comfortable with his own work being public. Case text is not protected: quoting a case in a lesson, a document or a record is fine (Owner, 4 December 2026). Protect only credentials and secrets, third-party rights, and what would compromise a blinded experiment or protected evaluation, for as long as it would. Keep secrets and the bank's own data where they already live: the bank's store, reader packets and ledger state in the [protected store](ledger/README.md); backups in their private repositories; held library texts and keys on the research server. If you find a secret or protected material committed here, report that specific item.
