# CascadeLibrary — Registry Design (draft 0.1)

*Status: draft 0.2, approved by Will 3 Dec 2026 with three amendments, all now incorporated: (1) rebuilds report compilation only, and investigators judge whether a relationship survived; (2) the critic compares definitions directly against the Lean and records a scoped verdict; (3) permission to hold a text is kept separate from permission to deliver it, and provenance is kept separate from license. For implementation on the Contabo server.*

---

## 1. Purpose

CascadeLibrary keeps track of three things and how they relate:

1. **Published mathematics**: what other authors established, in their own terms.
2. **Formal companion mathematics**: faithful Lean renderings of those theories. These stay separate from canonical Cascade.
3. **Bridges**: proven relationships between external theories and Cascade, and among external theories themselves.

The library is a starting point for inquiry, not a closed universe. External literature search stays available. Rival theories are collected deliberately, not only theories that look supportive.

---

## 2. Privacy and licensing: two tiers

The design premise: **only copyrighted full texts need to be private, and everything else is our own work product.** Keeping the private surface this small is what keeps the git workflow free of privacy friction.

| Tier | Contents | Where it lives | Access |
|---|---|---|---|
| **P (public)** | Source records, extraction cards, formalizations, bridge records, open questions | Git (public dev environment or a sibling public repo) | Anyone |
| **R (restricted)** | Full texts (PDFs, scans) of works whose license doesn't permit redistribution | Private file store on the server, **outside any git repo**, with an independent backup | Authenticated CascadeLibrary MCP only |

Rules:

- **R1.** No full text is ever committed to git, whatever its license. Full texts are large static binaries and don't belong in version control anyway.
- **R2. Holding and delivering are separate permissions.** Each source record states (a) whether we may store the text and (b) who may receive passages from it through the MCP (§3.1, `access.delivery`). Being allowed to keep a file doesn't mean we're allowed to hand it out. For works we may not hold, we keep the record plus extraction cards written from a lawfully consulted copy.
- **R3. Extraction cards restate. They don't reproduce.** Cards are written in our own words and notation, with page references. Quotation is the exception: it's used only where the exact wording carries the mathematical point, and each use is judged against that source's terms. No length counts as automatically safe. In particular, U.S. fair use has no fixed short-quotation threshold, so the registry doesn't pretend to one.
- **R4. Provenance and license are different fields.** *Provenance* records where our copy came from (e.g. "CWI institutional repository, final version"). *License* records the actual terms of reuse (e.g. CC BY-NC-ND 4.0, publisher copyright with no license granted, or U.S. government work). Different licenses grant different rights, so delivery settings come from the license, never from the provenance.
- **R5.** A private server doesn't create redistribution rights. "We have it on the server" never counts as a licensing justification.
- **R6. Every access path enforces delivery.** `library.read`, search snippets, and any future tool that returns source text all check `access.delivery` for the specific caller before returning anything. A source with `delivery: none` can still be searched for, but results show only its record and our cards, never its text.

---

## 3. Record types

All tier-P records are plain-text YAML-fronted Markdown in a `library/` tree. IDs are stable and never reused.

### 3.1 Source (`SRC-####`)

```yaml
id: SRC-0012
kind: paper | book | chapter | thesis | report | notes
title: "Universal coalgebra: a theory of systems"
authors: [J.J.M.M. Rutten]
year: 2000
venue: Theoretical Computer Science 249(1):3–80
identifiers: {doi: ..., arxiv: ..., isbn: ...}
traditions: [coalgebra-bisimulation]
access:
  provenance: "CWI institutional repository, final version"   # where our copy came from (R4)
  license: publisher-copyright-no-license | CC-BY-NC-ND-4.0 | CC-BY-4.0 | us-government-work | ...
  license_source: <URL or document where the terms are stated>
  holding: stored | record-only          # may we keep the file at all (R2a)
  file_ref: R:/sources/SRC-0012.pdf      # tier-R path; absent if record-only
  delivery:                              # who may receive passages via MCP (R2b, R6)
    passages: none | owner | commissioned-investigators | any-authenticated
    snippets: none | same-as-passages
    basis: >
      One line: which license term or judgment supports this setting.
  decided_by: owner | <commission id>
  verified_on: 2026-12-03
stance: foundational | rival | bridge-language | background
bears_on: [Book III state, observation, behavioral equivalence]
rivals: [SRC-0031]
added_by: <investigator / commission id>
notes: >
  One paragraph: why this is in the library. Our words.
```

### 3.2 Extraction card (`CARD-####`)

Written **when a source is actually used**, not in bulk up front. This is how the library gets indexed: it ends up indexed where it has actually been used.

```yaml
id: CARD-0040
source: SRC-0012
locator: "§5, Def. 5.1, p. 31"
item: definition | theorem | construction | example | counterexample | assumption
name: bisimulation (coalgebraic)
statement: >
  Restated in our notation. Any quoted phrase is marked and kept short (R3).
hypotheses: [...]
authors_framing: >
  What the author takes this to establish, in our words.
our_reading: >
  Our interpretation, explicitly marked as interpretation.
cascade_relevance: >
  Conjectured relation to Cascade, marked as conjecture.
mathlib: [Mathlib.CategoryTheory.Endofunctor.Algebra]   # if any; verified names only
```

The last three fields keep apart the four things ChatGPT rightly said to keep separate:
- the author's mathematics (`statement`, `authors_framing`)
- our interpretation (`our_reading`)
- the relation to Cascade (`cascade_relevance`)
- the formal implementation, which lives in a Formalization record

### 3.3 Formalization (`FRM-####`)

A Lean development of an external theory, kept in a **formal companion** namespace (e.g. `CascadeCompanion.Coalgebra`) that never imports canonical Cascade.

```yaml
id: FRM-0007
renders: [CARD-0040, CARD-0041, CARD-0045]   # exact definitions rendered
lean:
  namespace: CascadeCompanion.Coalgebra
  path: companion/Coalgebra/Bisimulation.lean
  build: {lean: ..., mathlib_commit: ...}     # computational build, distinct from math version
fidelity:
  headline_results: [CARD-0046, CARD-0047]   # source's own theorems, proved in Lean
  examples_reproduced: [CARD-0050]
  counterexamples_reproduced: []
  deviations: >
    Every place the formalization departs from the source (generality,
    classical vs constructive, finiteness assumptions), with reasons.
status: draft | kernel-checked
reviews:                                     # zero or more scoped verdicts
  - critic: <critic commission id>
    revision: <companion commit reviewed>
    scope: [CARD-0040, CARD-0041, CARD-0046, CARD-0047]
    verdict: faithful | faithful-with-noted-deviations | unfaithful
    method: >
      Compared each cited definition and hypothesis against the Lean
      declarations (names listed), not only against the declared deviations.
    findings: >
      Every discrepancy found, declared or not, e.g. "common containment
      rendered as adjacency in Higraph.Blob.contains; Thm 3 still holds,
      Thm 5 does not express the source's claim."
```

**Fidelity review.** Lean checking shows the rendering is internally sound. That's all `kernel-checked` means. Fidelity is established by review, and a review is **scoped**:

- The critic must not have written the formalization.
- The critic works **directly from the cited definitions and hypotheses**, comparing each one with the corresponding Lean declaration. The author's `deviations` list is input to the review, not the thing being reviewed. The most consequential deviation is often one the author never noticed, such as a rendering of Harel that quietly treats common containment as adjacency while several containment theorems still compile.
- The verdict covers only the cards in `scope` at the stated `revision`, for example "reviewed for the definitions and results on these four cards." A later investigator can rely on exactly that and nothing more.
- Reproving the source's headline results (`fidelity.headline_results`) is supporting evidence the critic weighs. It doesn't substitute for the comparison.
- A change to a reviewed declaration voids the reviews whose scope includes it. Voiding is automatic. Re-review isn't.

### 3.4 Bridge (`BRG-####`)

A relationship between two theories. Either side may be Cascade or an external formalization.

```yaml
id: BRG-0003
kind: representation | correspondence | common-generalization | obstruction
endpoints:                        # both pinned exactly; either may be external
  - ref: FRM-0007
    revision: <companion commit>
  - ref: CASCADE
    revision: {math_version: 1.0.0, commit: <Cascade repo commit>}
build: {lean: ..., mathlib_commit: ..., bridge_commit: ...}
statement: >
  Plain-language statement of what is proved.
lean:
  path: bridges/Coalgebra_Inquiry.lean
  main_theorems: [...]
status: conjectured | kernel-checked | reviewed
events:                           # append-only
  - type: build                   # written by tooling; carries no mathematical judgment
    endpoints: [<rev>, <rev>]
    build: {...}
    result: compiled | failed
    log_ref: ...
  - type: assessment              # written by an investigator
    endpoints: [<rev>, <rev>]
    judgment: survived | narrowed | strengthened | failed
    evidence: >
      The proof (Lean path + theorem) or counterexample supporting the
      judgment, plus what changed in scope for narrowed/strengthened.
    by: <commission id>
```

Required content by kind:

| Kind | Must contain |
|---|---|
| **Representation** | An embedding or translation map, a proof that it's faithful in the stated sense, and preservation theorems for the named properties |
| **Correspondence** | A relation between constructions on each side, plus transfer theorems in at least one direction. Neither side has to reduce to the other |
| **Common generalization** | A third structure, with proofs that each side is an instance of it, and a statement of what the generalization forgets |
| **Obstruction** | **(S)**: the class of translations quantified over. **(P)**: the property they fail to preserve. A proof that no translation in S preserves P. An obstruction record without explicit S and P is rejected, because "Cascade can't express X" is almost never the provable claim |

**Version awareness: compilation is not judgment.** Each bridge pins the exact revision of both endpoints. That covers bridges between two external theories too, where no Cascade version is involved. When either endpoint moves, a rebuild records a `build` event: what compiled against which revisions. That's all it records, because a build result can mislead in both directions:

- Renaming a declaration can break the build while the theorem stays true.
- Strengthening a definition can let the same proof compile while narrowing what the theorem covers.

Whether the relationship **survived, narrowed, strengthened or failed** is an investigator's `assessment` event, and it must cite the proof or counterexample behind it. A bridge is flagged **unassessed at current revisions** when no assessment judges its current claim and pinned revisions. A rebuild of the same claim never unseats a verdict (Owner, 4 Dec 2026); a failed rebuild shows as a warning (`build_failed_since_assessment`). Failed bridges are never deleted. A failure is information about how one of the theories changed.

### 3.5 Open question (`OQ-####`)

```yaml
id: OQ-0002
concerns: [FRM-0007, CASCADE, BRG-0003]
question: >
  Is the observation map in transition-system theory an attribution,
  supplied content, or neither?
status: open | addressed-by: BRG-xxxx | dissolved
```

---

## 4. Directory layout (tier P)

```
library/
  sources/       SRC-####.md
  cards/         CARD-####.md
  questions/     OQ-####.md
companion/       Lean: CascadeCompanion.*   (never imports Cascade)
bridges/         Lean: imports Cascade + companion; one file per bridge
registry/        generated index (JSON) rebuilt from the Markdown records
```

Tier R lives at a server path such as `/srv/cascadelibrary/restricted/`. It is never under a repo root.

---

## 5. MCP surface (minimal)

A few tools, with everything else expressed as queries over the registry:

| Tool | Does |
|---|---|
| `library.search` | Search over tier-P records, plus text search inside held tier-R files. Text snippets are returned only where the source's `delivery.snippets` permits it for this caller (R6) |
| `library.read` | Return a page range or section of a held source, only where `delivery.passages` permits it for this caller. Otherwise return the record and cards, with a note that the text isn't deliverable |
| `library.register` | Add or update a Source, Card, Formalization, Bridge or Open Question record (validated against this schema). `assessment` events and review verdicts must cite their evidence |
| `library.query` | Structured queries: rivals of X, bridges touching Book III, obstructions with given S and P, bridges unassessed at current revisions, cards lacking scoped review, open questions on Y |
| `library.rebuild_bridges` | Rebuild bridges against specified endpoint revisions and record a `build` event for each: compile result, exact revisions of both endpoints, and log. It never writes an assessment or changes `status` |
| `mathlib.search` | Thin wrapper over a server-hosted Loogle, not a new search engine |

ChatGPT's longer list (`compare_theories`, `find_generalizations`, `trace_mathematical_inheritance`, `find_open_questions`, …) reduces to `library.query` patterns. Discovering a new correspondence stays investigator work. No tool pretends to do it.

---

## 6. Decisions for Will

1. **Where tier-P records live:** inside Cascade-Development-Environment, or in a sibling public repo such as `CascadeLibrary`. A sibling repo keeps the library's history independent of the environment's version history.
2. **Whether the companion and bridge Lean code shares CascadeRuntime's build** or has its own lakefile pinned to the same Mathlib. Sharing is simpler. A separate build stops companion breakage from blocking the runtime.
3. **The tier-R store:** a plain directory on the VPS plus off-box backup, or Contabo object storage. Either works. The rule that matters is "outside git, behind auth."
4. **Who may register records:** any commissioned investigator, or only integrative commissions after review. The suggested default: any investigator may register Sources, Cards, `conjectured` Bridges and assessment events, and scoped fidelity reviews require a critic.
5. **First pilot bridge:** proposed as partition refinement to bisimilarity against Book I inquiry (see the source list, §C and §J).
6. **Who sets `delivery` for each source.** The suggested default: Will decides for every source, and new sources default to `passages: owner, snippets: none` until he does.

**Resolved 4 Dec 2026:** (2) companion and bridge Lean gets its own lakefile pinned to CascadeRuntime's Mathlib. (5) The pilot bridge is commissioned as [B3-A15](../../COMMISSIONS/LIB-P01/README.md) (launched as LIB-P01). Library commissions take ordinary book numbers `B{book}-{A|B}{n}`, so the research memory's commission tools accept them. (6) Will decides delivery per source, and the basis is the license (R4). Open to commissioned investigators: SRC-0001 and SRC-0002 (CC BY) and SRC-0052 (US government work). SRC-0003 to SRC-0011 are freely posted by authors or institutions but grant no reuse license. They were opened briefly on 4 Dec and set back to owner-only the same day, after review. Investigators read those at the posted copies; each source's basis names where. (1) The registry stays on the server only; no public copy is published, so `library_export` goes unused for now. Texts under non-commercial terms (CC BY-NC-*, Hoare's CSP edition) are not held; investigators consult the free copies and write cards from them.

---

## 7. Implementation notes (server service, 3 Dec 2026)

The registry runs as `cascade-library` on the research server (`CascadeServer/library/`, gateway module `gateway/cascade_gateway/library.py`, deploy step `66-library`, permission `library`). These are the places where the running service settles, narrows or departs from the text above:

- **Decision 1 (where tier-P records live).** The service holds the authoritative registry, under `/srv/cascade-library/records`, covered by `cascade-backup`. `library_export` writes the records into a workspace as Markdown under `library/`, and `workspace_publish` puts them on GitHub. That keeps the service off the network, like the bank. It's open to the Owner to choose otherwise.
- **Decision 3 (the tier-R store).** A plain directory, `/srv/cascade-library/restricted`, mode 700 and owned by `cascade-library`, outside every repository. Backups go into the existing age-encrypted, private off-server archive.
- **Decision 6 (delivery).** Only the Owner sets delivery. That means an `admin`-scoped token, a token named in `CASCADE_LIBRARY_OWNERS`, or the `cascade-library` CLI on the server. Texts enter the store only through `cascade-library ingest`, and ingesting never widens delivery.
- **Tools.** The service has `library_status`, `library_search`, `library_read`, `library_query`, `library_register`, `library_guide`, `library_rebuild` and `library_export`. Reviews, assessments and delivery decisions are `library_register` record types rather than separate tools. No `mathlib.search` was added, because `search_theorems` and `find_related_mathlib_results` already search the server's Mathlib index.
- **`any-authenticated` vs `commissioned-investigators`.** Every library tool requires the `library` permission, so in practice these two levels currently admit the same callers.
- **Review voiding is per revision, not per declaration.** A review is valid only while the formalization's `lean.revision` equals the revision it reviewed. Any new revision voids it, even one that leaves the reviewed declarations untouched. This is coarser than §3.3, and errs toward re-review.
- **Build events.** These are written only by `library_rebuild`. Each records the workspace commit, whether the tree or file was modified, the release and build, the record's pinned revisions, and whether they match. A bridge is reported as *unassessed at current revisions* when no assessment covers its current claim and pins; builds never clear or unseat a verdict.
- **R3 guard.** A card whose text shares a 12-word verbatim run with a held text is refused, unless that passage is declared as a justified quotation. This is a guard against accidental copying, not a judgment of fair use or license compliance. Texts the library doesn't hold can't be checked.
- **Scanned PDFs.** No OCR is done. Ingestion reports pages with no extractable text.
