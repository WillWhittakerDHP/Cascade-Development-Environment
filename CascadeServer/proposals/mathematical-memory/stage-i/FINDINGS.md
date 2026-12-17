# CE-25 · Stage I · The shape of Cascade's mathematics

Read-only survey of research memory commit `601ef8fe` (atlas edition, 15 Dec 2026) and Cascade 1.0.1.
Explorable view, private to the Owner: <https://claude.ai/artifact/E9q2qcZHBnxAde8pfEeMov> (overview → formal groups → cards → Lean statements).
Canonical issue: #431. Design: `DESIGN.md` §9–10 (PR #430).

## The answer in brief

- **The mathematics groups by construction.** Cards whose cited Lean states results about the same objects form coherent groups. Two deck neighbourhoods match them (observability 81%, compound guard 79%). The large ones do not: "organization · finite-horizon continuation" holds 183 formal cards from 61 groups, and no group has more than 10% of them. "Withdrawal · revision" (49 groups) and "recurrence · return" (23 groups) are similar.
- **Most research Lean speaks a commission's own vocabulary.** Of 4,178 cited research declarations, 2,565 (61%) are stated only over definitions their commission wrote. Only 291 use adopted objects alone. Formal groups agree with origin commission at NMI 0.71 and with atlas neighbourhoods at 0.43. Restricted to adopted vocabulary, those figures fall to 0.52 and 0.37.
- **Revision noise is small.** 600 cited files appear at 611 revisions. Only 11 files and 16 declaration names (14 of them with unchanged statements) are cited at more than one revision. Only 3 pairs of cards cite identical sets of declarations.
- **The duplication is re-derivation.** There are 18 identical statements under different names across commissions, about 160 cited local definitions with textually identical copies elsewhere (a loose fingerprint), and several results proved again in different settings (examples below). The server's sweep already holds 1,153 unpresented candidates (406 `duplicate`, 216 `repeated_construction`).
- **Relations mostly do not carry the mathematics.** `relates` is 71% of 3,956 relations. Between two formal cards it shares no statement object and no declaration 66% of the time; for a random pair the figure is 98%. Typed links follow the objects much more closely: `carries` 12%, `depends_on` 32%, `refines` 36%.

## Four examples

1. **Scattered: kernel inclusion.** B1-B91 `m8f3vezm` ("withdrawal · revision") has the general result `Resolves Γ obs q ↔ ∃ g, q = g ∘ obs`. B3-A06 `dbs72p77` ("observability") has the linear case `(∃ R, R ∘ O = F) ↔ ker O ≤ ker F`. B3-A09 `h66n9zy6` restricts it to a submodule, and its counterexample card `mg29ypzg` sits in a third neighbourhood. The general and linear cards have no relation path between them, yet all four share the adopted object `Cascade.Observation.Resolves`.
2. **The deck agrees, the Lean is scattered: viability.** The cards mostly share a neighbourhood, but `Viab`, `formedN`, `pre` and `ViabDomain` are defined separately in B3-A08, in B040 (three times), in a B3-A11 critic file and in RR-18. Cards cite each other's declarations about different `Viab`s. The adopted `Form.Viab` is an unrelated status type. This needs a canonical definition and bridges, not filing.
3. **Restated: survival under withdrawal.** "Withdrawal keeps an exclusion iff some support avoids it" is proved in RR-13 (`delete_keeps_iff`), B3-A10 (`exclusion_survives_iff`), B007 (`withdraw_resolves_iff_of_minComplete`, beyond finiteness, with the infinite counterexample) and B005 (`yvt587dt`). 1.0.1 has `Excludes` and `IsSupport` but not this theorem. The design's worked inquiry depends on it.
4. **The design's own example rests on unpublished Lean: Hall's condition.** 1.0.1's `matching_iff_hall` concerns injective functions and never mentions `Matching`. The answering card `rdkntp38` (formal) cites `A001.MatchingHall.matching_iff_hall_card`, which exists only in workspace `a001-incidence`: never pushed, and not compilable by the experimental index.

## Gaps that would affect a reconstruction

**Evidence**
- 14 live workspaces (A001–A003, last used 8 Dec) hold 247 cited declarations on `lab/*` branches that were never pushed. 26 formal cards rest wholly, and 16 partly, on Lean that is not in Git (these workspaces plus `archive:sha256` originals).
- The experimental index refuses 58 cited files, mostly because of its admitted-path rule (`ce22/`, `sources/BookIII-preparation/`, `RESEARCH/gen9-coverage/`, `RESEARCH/B052`). Structural tools do not see them.
- 2,054 citations give a commit but no file, and 251 give a file but no commit. They resolve only by searching the tree.

**Building together**
- A joint check was run in workspace `eng-ce25-joint`. Nine cited files from four families were copied byte for byte from their pins under new module paths, with no source edits. All nine elaborated against 1.0.1 (429 s). Importing them together failed only on the collision the textual scan predicted: two copies of `B3A13.Replacement`.
- Across all cited files the scan finds 34 such collisions in 14 files, mostly copies. It finds no shadowed adopted names and no references to names that 1.0.1 dropped. Mathlib deprecation warnings are appearing.

**Recovery**
- The server runs `73a85e1`. #429 (nested `.lake` output pushed the `lab` archive over the 95 MB off-site limit; off-site pushes failing since 00:17 UTC on 16 Dec) is merged but not deployed, although #422 records it as deployed. Off-site freshness is unverified from this session (no `ops`). Workspace-only Lean depends on that archive.
- The atlas is sealed and the Owner key drill passed on 12 Dec (#394). Working editions are now in the drill (#427).

## Judgment: where to begin

**Begin Stage II, if at all, with formal group 4: support, exclusion and withdrawal.** About 40 cards from 15 commissions are spread across four neighbourhoods. They have adopted anchors (`Cascade.Support.Excludes`, `IsSupport`, `Essential`, `Relevant`) and a central criterion proved at least four times. This is the mathematics the design's worked inquiry needs, so the first development and Stage II's practical test would coincide. A narrower alternative is recovery through a view (the `Resolves` core of group 2).

**Do not begin** with the large mixed neighbourhoods, or with viability. Viability first needs a mathematical choice of canonical definition: Phase B work, not reconstruction.

**Before Stage II** (separate decisions):
1. Publish the 14 A001–A003 workspaces, so the corpus seed can see their Lean.
2. Deploy #429 and confirm a fresh off-site push.

**Where the evidence challenges the design**
- **Homes for objects before declarations.** Because most theorems are about local definitions, "one principal home per declaration" would give every private copy of a concept its own home. Identify objects first (same definition, adopted, or bridged), then let theorems inherit their homes.
- **Drop the revision-grouping step** (§3, "group comparable revisions by repository and path"). It would resolve 11 files. Present the sweep's existing candidates instead.
- **Treat `relates` as leads, not structure.**
- **Seed the corpus from workspaces and archives as well as `exp:` commits**, or it will silently miss formal results, including the design's own example.

## Method and limits

The sources were the open atlas edition and its citation file, `research_get(section="sources")` for the 804 citing cards (read-only, attributed to CE-25/lead), every Lean file in this repository's history (1,632 distinct; all 236 pinned commits present), and Cascade v1.0.1/v1.0.0. A text-level Lean reader (`tools/leanx.py`) resolves statement identifiers through namespaces, `open`s, the file and its imports at the pinned commit, and the adopted release. A declaration's objects are the definitions its statement uses, plus half weight for the objects in those definitions' signatures. Cards are grouped by IDF-weighted cosine similarity, an 8-nearest-neighbour graph and Louvain (seed 42).

It is not an elaborator: 424 cited declarations have no resolved object. Every example above was read from the statements. The 467 cards without Lean (argued and open work) are not placed here, and they are the material most at risk in a reconstruction. One clustering setting was used.

Reproduce: `tools/pull_sources.py` (needs a `memory` token) → `index_blobs.py` → `inventory.py` → `structure.py` → `compare.py` → `revisions.py` / `examples.py` → `export.py`, each taking the data directory and repository path.
