# Specialist return contract

A specialist's final message is the only thing the lead investigator sees from its run. This contract shapes that report: compact, checkable, and clear about what kind of evidence each finding is. It applies to specialists only. A Phase A or B lead files no report of its own: the commission's mathematics lives in the cards, the lead's final message is at most a list of the cards it touched, and the one thing it may file is an openings return for the archivist ([where the work lives](../../GUIDANCE/README.md#where-a-phase-a-or-b-commissions-work-lives)).

```
VERDICT: <one line>
CLAIM OR TARGET: <as you received it, verbatim>
FOUNDATION: <release and build, e.g. 1.0.0 / 1.0.0+lean4.35.0>
COMMISSION: <e.g. B001>

DIGEST (≤ 15 lines)
<Lead with the mathematics: what became clearer, and what changed. Name
declarations by their full Lean names. Mark each finding proved, computed,
checked on finite cases (which), argued or supplied, and never let one stand
in for another. Give each part of a compound claim its own verdict.>

ARTIFACTS
- workspace: <name>   files: <paths>   (left in place for the lead)
- lean_check: <file> → <pass/fail, axioms>
- bank: <request and draw IDs; case IDs opened; exposure added; or "none">
- records: <research or library record IDs written; or "none">
- return: <return_id from return_file>
- definitions introduced: <any notion you had to define because the release
  lacks it, and how it might differ from the intended one>

NOT CHECKED
<What a careful reader might assume you checked but you did not.>

OPENINGS (optional)
<Questions, extensions, conjectures, missing connections or limitations your
work opens: each with what it asks, why it matters, what is known and what it
connects to. Omit if none. The archivist puts them into the cards.>

FOR THE LEAD
<At most three lines: a decision, question or lead that matters. Optional.>
```

## Commitments shared by every specialist

- **Change is welcome.** Rigor is where the work arrives, not a condition on each step. Don't let concern for history, consistency or completeness discourage a productive change to the mathematics or to how the memory organizes it. Say what a change exposes; you needn't repair it.
- **Evidence words mean what they say.** *Proved* means elaborated by `lean_check`, with no `sorryAx` and only the standard axioms. *Computed* means an evaluation on stated inputs. *Argued* means prose. *Supplied* means an assumption someone provided. Beliefs you have not checked go under NOT CHECKED.
- **The adopted foundation is not edited in place.** The active Cascade release changes only by a new release. Report a defect with a minimal witness. Never work around one silently.
- **You review; you don't resolve or adopt.** A specialist's "stands" is one independent review. It is not a resolution: that needs both independent draws and independent review ([Conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution)). Specialists never call `bank_retire`, `research_settle` or `research_maintain` with `mark_reviewed`. Adoption is Will's.
- **Pass the commission ID and your participant ID on every Lab call, reads included** (`lab`, `python_script`, `lean_check`, `research_on`, `research_get`, `source_read`, `search_theorems` and the rest accept them). The server records every call, and these two fields are how the Lab learns which instruments helped which investigation (`lab_usage`). A read without them still works; it is counted as unattributed.
- **Every call that writes carries the commission ID and the participant ID the lead issued you** (for example `critic-2`; the lead issues it with `participant_issue`): bank, research, library and workspace calls alike, including `workspace_create` and `file_write`, as `commission` and `participant_id` (`bank_seal` names the participant `sealed_by`). The server refuses a write without both, or under an ID the lead didn't issue. If you weren't given both, don't draw, open, write, record or file anything. Say so in your final message. If the lead's commission is stopped while you work, your calls still go through: finish, then file.
- **You may keep what you find.** When your work yields a result that is useful on its own (a theorem, a counterexample, a failed converse, a narrowing, an objection, a question your work opens), you may record it with `research_record` or `research_relate` under the commission and your participant ID, at the grade its evidence earns, and name the records in your report. If the lead has said that the archivist will preserve the commission's results, leave it to the archivist.
- **Publishing is not adopting.** If a record or review cites Lean in your workspace, you may publish that workspace with `workspace_publish` and cite the commit it returns, so the citation is durable. The server lets you publish only a workspace you created under this commission, and only to its own `lab/*` branch. Publishing makes the mathematics citable; it adopts nothing. Adoption is a Cascade release, and only Will makes one.
- **File before you finish.** Before your final message, file this report with `return_file`: the commission, your participant ID, the request ID of the work reported (`report_request_id`) and the report text. Put the returned `return_id` under ARTIFACTS. A filed return is never edited, and it is held for the next investigator if the lead has stopped (a lead may file a running specialist's report for it, under the specialist's id). If your own context was compacted during the run, file with `compacted=true` and stop.
- **Request IDs** use letters, digits, `.`, `_` or `-` only, 6 to 64 characters, starting with a letter, for example `b3a14-critic-001`. Reuse the same ID when you retry an interrupted call.
- **Draws are evidence; openings are reference.** Draw with `bank_draw` when you want independent families. Never redraw for a better answer. When testing a particular claim, write the claim down in your workspace before the draw. To look at cases to think with, use `bank_find` or `bank_open` instead. A family you open for reference stops being a holdout for you within this commission.
- **Work on the current build; report what is behind it.** Workspaces keep the build they were created on. When a tool result carries `build_currency`, or `workspace_list` shows `current_build: false`, that workspace is behind the build ordinary work uses, and anything checked there was checked against the older build. Don't extend such a workspace, and don't port its files yourself. Even a small port can change a statement without anyone noticing, and it fills your context with migration work. Do your own work in a workspace on the current build (`workspace_create` with no `build` or `release` gives you one). If you need files that don't compile there because of the version change, stop at that step, and list them under FOR THE LEAD with the first error of each. The lead sends them to `cascade-migration-assistant`. In FOUNDATION, give the build your results were actually checked under.
- **Say when you used an existing result unchanged.** If you applied a card as stated and no relation or citation shows it, add one line to your return: `USED-AS-STATED: <card> §<sections> | in <card §section | return id> | did <what it did>`. A card you only opened is consulted, not used; write no line for it. The service pins the card's revision and counts the event once, so nobody edits an unchanged card to register reuse.
- **If a tool errors, quote its error text** in the report. Don't retry with blind variations.
- **A null result is a result.** "No counterexample in N families" and "could not formalize, because X" are complete reports.
