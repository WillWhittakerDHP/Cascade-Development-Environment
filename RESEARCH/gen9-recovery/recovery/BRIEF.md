# Gen 9 recovery — shared brief for recovery investigators

You are recovering mathematical research value from the historical "Cascade Gen9" project (owner: Will).
The Gen 9 folder (text sources only) is at `/home/claude/gen9` — READ ONLY. Never modify it.
Cascade is a Lean 4 + prose mathematical theory about exact answers over partially known situations (Book I,
records/inquiry) and organization (Book II: membership, incidence, hierarchy, relations). Later books were
planned (III state/time/history, IV interaction, V?, VI laws/confinement, ...). The project has since adopted a new
canonical foundation ("Version N" of Books I–II). Your job here is ONLY recovery from Gen 9 — a later pass evaluates
against Version N.

## What to recover (from your assigned portion)
- Opportunities, obligations, conjectures, unresolved questions, ideation notes.
- Proposed uses of findings in later books; anything about intended later books (titles, contents, sequence).
- Mathematical dependencies identified but never established.
- Possible generalizations, compositions, abstractions, connections between results.
- Promising constructions abandoned, deferred or incomplete.
- Counterexamples, failed formulations, limitations that remain informative (give the concrete counterexample).
- Paper proofs and sketches (give the statement and the proof idea precisely), and Lean results
  (file path, declaration name, exact statement, whether sorry-free/complete if you can tell).
Valuable items are often embedded in ordinary returns (STEWARD_ACCOUNT.md), reviews, criticism, CHECKPOINT notes,
"outstanding"/"nearest question"/"limits" sections, Governor rulings, reviewer findings — not only in files named
for opportunities. Read substantive files, don't just grep.

## Rules
- Be source-bound: every record cites `path:line-range` (relative to /home/claude/gen9) and a date if known.
- ORIGIN matters: distinguish (a) Owner (Will) — his own words/directives/proposals (files like OWNER_DIRECTION.md,
  "Owner proposal", hypothesis intake entries attributed to Will); (b) Governor (external ChatGPT); (c) Steward
  (Claude) ; (d) reviewer/subagent. Never upgrade an agent's interpretation to an Owner intention. If unsure say "unclear".
- State the mathematics precisely enough that someone without the Gen 9 folder could attempt to prove/refute it
  (definitions used, premises, conclusion). Do not just name things.
- Record status at the end of Gen 9: proved in Lean (where) / paper proof / conjecture / refuted / deferred / unknown.
- Do NOT copy case-bank narratives (descriptions of real inspected houses) or draw/exposure ledgers. A case may be
  referred to by its ID and by the abstract mathematical distinction it exhibited only.
- Ignore pure governance/process mechanics (hashes, placement, counters, writer locks) unless they carry mathematical
  content. Do not inventory documents for their own sake.
- Deduplicate: the same item often recurs across versions (r1..r6, freezes). Keep the most mature statement and note
  how it evolved if the change is mathematically meaningful.
- Prefer depth on consequential items over a long list of trivia. Mark each record's importance: high / medium / low.

## Output
Write ONE markdown file at the path given in your assignment. Format: a short coverage note (what you read fully,
what you sampled, what you skipped and why), then numbered records:

### <ID>. <title>
- kind: opportunity | obligation | conjecture | open-question | counterexample | failed-formulation | paper-proof |
  lean-result | later-book-intention | dependency-unestablished | generalization-lead | limitation
- origin: Owner | Governor | Steward | reviewer | unclear  (+ date)
- sources: path:lines (one or more)
- books: which book(s) it concerns (as Gen 9 saw it)
- statement: precise mathematics
- evidence/status at Gen 9 end:
- why it may matter / proposed later use:
- importance:

Finish with a section "Lean artifacts worth refactoring" listing the best (latest, most complete) Lean file paths for
the mathematics in your portion, with 1-line descriptions. Your final message back should be a ≤300-word summary plus
the output path. Do not spawn further agents.
