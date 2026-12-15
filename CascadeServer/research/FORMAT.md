# Cascade research records — format (adopted 2026-12-03)

**Purpose.** Research memory, not research management. Records give ideas a life of their own, independent of the documents and conversations that produced them. Registers and other documents are *generated views* of the records.

**Design test.** If writing a record takes more than a minute of bookkeeping, the format has failed.

---

## 1. Layout

```
research/                    (private repository WillWhittakerDHP/Cascade-Research-Memory, branch research-memory)
  FORMAT.md  this file
  records/   one file per record: <key>.md
  reviews/   <key>/NNN-<commission>-<participant>.md (§8)
  keys/      former-ids.json: each former dated id and the key it became (CE-09)
  views/     generated on every write; never hand-edited
```

- The filename stem is the record's permanent **id**: a **key** the service issues when the card is created, eight
  letters and digits (e.g. `k7q2mxwh`; no `0 1 i l o u`, at least two digits, starting with a letter). It says
  nothing about the card: no date, creation order, Book, commission, author or grade. It is never reused, even
  after the card is deleted. A writer never chooses it; a retry of the same creation gets the same key.
- A card's **name** is `<key> — <current title>`: choose and cite cards by it. A retitle (`research_revise` with a
  new title) keeps the key, so the bare key always finds the card.
- **Former ids.** Cards created before 9 Dec 2026 had dated ids (`YYYY-MM-DD-slug`). The rekey migration (CE-09)
  replaced each by a key in one commit, rewriting every exact reference (relations, `settled_by`, references in
  card text outside URLs, review folders). `research/keys/former-ids.json` keeps each former id → key, outside card
  content: a reading tool given a former id reads the card it became and says so; a write naming one is refused
  with the key. Git history before the migration commit, pinned views and earlier citations name cards by their
  former ids. The migration is an address change: a revision digest reads card references in their former form,
  so no review, settlement or exposure moved.
- Git is the audit trail. The schema does not duplicate it. **Cards carry no provenance** (Owner, 9 Dec 2026): no
  author, origin or books. Who wrote a card, when, and under which commission is in the commit and its trailers
  (`research_log`, `research_changes`; `research_search(origin_commission=…)` reads the creating commit). A card's
  standing is its mathematics, so nothing on it should make an agent hesitate to revise or delete it.
- The CascadeResearch service on the research server (MCP tools `research_*`, scope `memory`) is the ordinary
  writer. It enforces this format, validates the complete set before every commit, regenerates the views and pushes.
  Direct Git edits are possible; `research_validate` with `since` reports any that broke the rules of §7.

## 2. Frontmatter

```yaml
---
id: k7q2mxwh                    # issued by the service
kind: hypothesis                # §3
grade: conjectured              # §4; omit for question/opportunity/obligation/decision
version: 1.0.0                  # §6; or exp:<commit> for unreleased mathematics, archive:sha256:<digest> for an original archive
version_source:                 # §6; only for archive and exp: versions: the evidence the version names
  locator: <custodian or URL>   #   where the original is durably kept (required for an archive version)
  member: LEAN/BookIIA/Refine.lean  # optional: the file or passage inside it
  foundation: archive:sha256:<digest>  # optional: the exact earlier vocabulary an experimental result was built on
checked_against: [1.1.0]        # §6; later versions under which the meaning was confirmed unchanged
state: open                     # question/hypothesis/obligation: open | settled | withdrawn
settled_by:                     # required when state ≠ open
resolution:                     # written by settle (§8): how it was settled and on what grounds
concepts: [bearer, attribution] # optional, free vocabulary; aids retrieval by concept
lean:                           # required iff grade: formal; optional evidence otherwise
  - decl: Cascade.Organization.placement_transport
    build: <commit or tag>
bridge:                         # if Lean establishes a formal statement that needs interpreting to reach the claim
relations:                      # §5
  - motivates: q3wz8m4d
migrated: false                 # §9
---
```

**Body.** A `# Title` line, then the claim, question, opportunity or decision, in a few sentences, precise enough to be wrong. Its hypotheses and scope belong to it: where it applies, and what is proved versus proposed. A scope substantive enough to stand alone is its own card, related to this one. Discussion is optional and comes after it. Link to sources rather than paraphrasing them.

## 3. Kinds (eight)

| kind | what it is |
|---|---|
| `question` | Something we want to understand. |
| `hypothesis` | A claim we suspect and intend to test. |
| `finding` | A result: positive, negative or obstructive. A counterexample is a finding that `refutes`. |
| `objection` | A criticism of a construction, definition or argument. |
| `opportunity` | A direction in which the mathematics might become richer. It demands neither an answer nor a discharge, and it can outlive the hypothesis that suggested it. |
| `obligation` | Something on which the standing mathematics depends. |
| `decision` | A deliberate adoption, rejection or adjudication by Will. |
| `note` | Anything else worth remembering. |

When unsure, use `note`.

## 4. Grades: the kind of warrant

A grade records what kind of warrant a claim has. It does not measure how important the idea is: a `remarked` insight can matter more than fifty `formal` findings.

| grade | meaning |
|---|---|
| `formal` | The claim **as stated** is established by the referenced Lean declarations at the named build, subject to their assumptions. |
| `argued` | A written proof or argument exists. This includes claims whose Lean support establishes a formal statement but needs a `bridge` (an adequacy interpretation) to reach the claim as stated. |
| `conjectured` | Believed for stated reasons; not yet argued. |
| `remarked` | Said in passing; kept because it might matter. |

- **A grade is never raised in place.** To strengthen a claim, write a new record at the higher grade that `supports` or `answers` the old one. A revision may lower it.
- **Agents default low.** An agent writing during an investigation uses `remarked` or `conjectured` unless it attaches Lean that meets the `formal` test above, or a complete argument.

## 5. Relations

| relation | meaning |
|---|---|
| `motivates` | This record gave rise to the target. |
| `supports` | This record gives evidence for the target. |
| `refutes` | This record shows the target is false or fails. |
| `answers` | This record answers or discharges the target. |
| `objects_to` | This record criticizes the target. |
| `refines` | This record is a sharper version of the target. |
| `supersedes` | This record replaces the target. |
| `depends_on` | This record needs the target to hold. |
| `same_claim_as` | This record states the same claim as the target. Needs a note comparing the claims and their scope. |
| `relates` | The untyped fallback: a connection whose kind is not yet clear. |

- `relates` is the untyped fallback.
- Each relation is stated once, on the record that makes it. Views compute the inverses.
- **Adding** a relation to an existing record is always allowed, because a newly seen connection is itself a discovery.
- **Removing** a relation or changing its type is a substantive change. The commit message has to say why.
- **Developments are derived, never stored.** Retrieval shows what later records say about a record (superseded by, refuted by, objected to by, refined by, answered by), its reviews at the current revision, and what it `depends_on` that has since been superseded, refuted or objected to. A flag says that a relation exists, not that a claim is invalid; it changes no state. A superseded record ranks just below its replacement and is never hidden.
- **Deletion.** A commission's lead or archivist may delete a record (`research_maintain(delete="<why>")`) that is false, redundant, mathematically unproductive or founded on a distinction no longer warranted, whether or not a successor exists. The file goes; Git keeps its text and the reason; nothing in the corpus commemorates it. A `depends_on` naming it stays and exposes its holder (warrant lost), a record it settled reopens, and other relations to it are dropped.

## 6. Versions

- `version` is the vocabulary the record's terms mean in. It is never edited.
- `version_source` identifies the evidence an `archive:` or `exp:` version names: `locator` (where the original is durably kept; an archive version needs it, since a digest alone cannot recover a missing original), `member` (the file or passage inside it) and `foundation` (the exact earlier vocabulary an experimental result was built on). It is part of the version, set when the record is written and never edited. It holds no qualification and no attribution: where a claim applies is in the claim. It is not part of the revision a review pins.
- A version difference does not make a record stale: when a later version leaves the meaning unchanged, `checked_against` says so (below).
- **`checked_against`** is how a record survives a version change without being restated. When someone confirms that a record still means the same thing under a later version, they add that version to the list. This is editorial maintenance (§7).
- The **cross-version report** sorts records pinned to earlier versions into two groups: *checked* (they list the current version) and *unchecked* (nobody has looked). Without the checked/unchecked split, "version difference ≠ staleness" quietly turns into "nothing is ever re-examined."
- `exp:<commit>` pins research done against mathematics that hasn't been released. Once that mathematics enters a release, the record can be checked against the release in the usual way.

## 7. What changes and what doesn't

| Preserved | Maintained editorially |
|---|---|
| id | concepts |
| original substantive claim | added relations |
| grade | `checked_against` |
| version, version_source | state and `settled_by` (§8) |

The original `lean` evidence belongs to the claim revision. Maintenance can index a declaration already named in backticks alongside its pinned Git source link. Pass its complete `inspect_experimental.lean_citation` in `research_maintain(index_citations=[...])`. The append-only `indexed_lean` field records that citation and verification time. The sources view returns the combined citations and identifies the indexed entries separately.

**Check a write.** Put all body sections in `claim`, including open questions. The service supplies the title heading. `context` is informal attribution and `reason` explains a change. Neither adds text to the card. For creation the result lists supplied context and reason under `outside_body`. Commissioned work ignores informal context. A successful creation or revision returns `stored` with the revision, character count and UTF-8 SHA-256 of the saved Markdown body (including title and final newline), section names and Lean citation count. Batch items report `preview` before writing and `stored` when written. A retry reports the original write. Use `research_get` for the current text.

**Repairing a citation.** Use `research_revise` with the current `expected_revision`, a reason and `lean_correct`. Each pair identifies one erroneous citation and its replacement. Copy only the exact declaration, build, source and path where present. The gateway looks up verification evidence afresh. The service keeps an already cited destination with its existing evidence and retains the old revision in Git. A stale revision, ambiguous match, chain of corrections, wording-only change or concurrent `lean_add` in the same request refuses the entire correction. This operation concerns `lean` only. It never edits `indexed_lean`, changes the grade upward or carries a prior review forward.

```json
{"lean_correct":[{"old":{"decl":"Example.ok","build":"b","path":"Old.lean"},"new":{"decl":"Example.ok","build":"b","path":"Correct.lean"}}]}
```

Correcting a record's own claim (its wording, its scope, a mistake in it) is a **revision** (`research_revise`, with a reason). The record keeps its id; the earlier text, the reason and who revised it stay readable (`research_get(section="revisions")`); reviews stay with the revision they read, so a review of the earlier text no longer counts; a conclusion resting on it is withdrawn; a revision may lower the grade, never raise it. A genuinely different claim is a new record, related to the old one (`supersedes`, `refines`, `refutes`…). `research_validate(since=<commit>)` lists changes to preserved content made outside these operations (hand edits) under `changed_outside_rules`, and the service's own revisions and deletions under `changed_by_service`.

## 8. Settlement

- Moving `state` away from `open` requires `settled_by`. That's often a `decision`, so settling stays a deliberate act.
- **Reopening** is allowed. Set `state: open`, keep the old `settled_by` in git history, and add a relation from whatever prompted the reopening.
- Nothing is settled automatically. Views can suggest candidates; they never apply them.
- **A settlement keeps its grounds.** Questions get answered, refuted, superseded or found ill-posed, and those are different events. The settling record says which (`settled_by`, with the reason). The settle call may also give a `scope`, and `evidence`: draw request ids, which the gateway checks in the bank ledger and keeps only if they're completed draws or concluded sealed examinations. The record keeps all of this in `resolution`: `as` (`settled` or `conclusion`), scope, revision, commission, participant, time, evidence, independent reviews, and `examined` (whether a qualifying draw and an independent review are both present). Search results and views show it in a few words, e.g. "answered, at scope: …, not independently examined".
- **A conclusion is held to the firm rule** ([conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution); design #79 §3). `conclusion=true` is refused unless:
  1. it is made inside a commission, with a `claim_type`: `formal` (a mathematical statement: the record is graded `formal` with its Lean), `interpretive` (an account of the phenomena Cascade describes), or `both`;
  2. the scope is stated;
  3. for an interpretive claim (or both), the evidence includes a qualifying draw under the settling commission (or one it continues); draws never stand in for a proof, and a proof never establishes an interpretation;
  4. a review (`research_review`) at the record's current revision, from a commission other than the settling line and the record's own, says `stands` or `narrowed`, and none there says `fails`.

  Ordinary settlements aren't gated.
- Inside a commission only its `lead` (or the Owner) changes a state; specialists review, they don't settle. Outside a commission (a conversation) a record can be settled informally, stamped with the connection. Adopting mathematics into Cascade is Will's, and no state here means adoption.
- **Revision.** A record's revision is a digest of its body, kind, grade, version, Lean, bridge and dependencies (its `depends_on` relations); `research_get` shows it. Claims never change in place, so in practice a revision is adding or removing something the record depends on. Saying what it supports, answers, refines or relates to is harmless: it doesn't revise the claim. When a settled record's revision changes, a **conclusion** is withdrawn at once: the record reopens, `resolution` becomes `{withdrawn: true, at, why, was: conclusion}`, and the commit says why. An **ordinary settlement** stays settled and gains `revised_since`. Either way, reviews of an earlier revision no longer count.
- **Reviews** live under `research/reviews/<record id>/NNN-<commission>-<participant>.md`, with frontmatter `record`, `revision`, `commission`, `participant_id`, `verdict` (`stands`, `narrowed` with its `scope`, `fails`), `filed_at`, `filed_by`. They are never edited after filing.

## 9. Migration of existing research

Reviewed migration by an agent is allowed. It is not required before the system is usable.

- **Copy, don't interpret.** Original wording and identifiers are copied verbatim, and the claim links its source document. Provenance is not copied onto the card: the migrating commit records it.
- **Assigning kind and grade *is* interpretation.** The agent assigns them conservatively, never above `conjectured` unless the source itself cites Lean or a complete argument, and it records any uncertainty in the body.
- **`migrated: true`** marks the record until Will reviews it and clears the flag. Migrated records show up in every view, marked as unreviewed.
- The existing register stays authoritative until the generated views demonstrably preserve its contents.
- The first full Book phase is when the new system gets evaluated against the old register. It isn't a waiting period.

## 10. Generated views

| view | purpose |
|---|---|
| Register | All research, by kind. |
| Findings | What we have learned, including negative results. |
| Opportunities | Promising directions, open-ended by design. |
| Objections | Criticisms, limitations and challenges, and what (if anything) answered them. |
| Concept dossier | Every record touching a concept (by `concepts` and full text), across kinds and versions, with version flags. |
| History of a record | Its relation graph in both directions, in date order. |
| Commission write log | What each commission wrote, read from commit trailers (`research_log`). |
| Cross-version report | Checked versus unchecked records from earlier versions. |
| Settlement candidates | Open records that something now `answers` or `refutes`. |

## 11. Validation (over the complete record set, before every commit)

- Required fields are present, and enum values are valid.
- Ids are keys, unique, and match their filenames (a dated id is invalid once the key map exists).
- Every referenced id exists, including records created in the same commit.
- `formal` ⇒ `lean` is present. `bridge` present ⇒ grade ≠ `formal`.
- `state ≠ open` ⇒ `settled_by` exists.
- No change to id, claim body, grade or version relative to the previous commit. Removed or retyped relations are flagged for a commit-message reason.

## 12. Excluded

- Assigned investigators, priorities, resolution criteria and lifecycle stages.
- Required tags.
- Any database.

## 13. The MCP

The MCP tools are a thin authenticated layer over these files, so ChatGPT and Claude have the same access. Its main operation returns **the research bearing on a concept**: a source-linked set of records with their version and migration flags, so an agent never has to load a whole register. Those flags must travel with every result. Retrieval that hides them would bring back the problem §6 exists to solve.
