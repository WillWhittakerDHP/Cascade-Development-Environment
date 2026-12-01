---
id: G9R-D-04
title: 'Cascade 4.0.0 endpoint: running correspondence to inherited Cascade 3.0.0'
kind: obligation
status: open
classification: genuine-obligation
books: placement-open
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["CURRENT.md:287", "CURRENT.md:311-315", "FUTURE_PLANNING.md:59-63", "sources/planning/Post_ASI_Pre_Gen9_Plan.md:815-923"]
recovery_records: [D-06, D-55, D-57]
n_evidence: []
recovery_lean: []
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Recorded as "Owner direction for the full March series": after the series across all books, reinterpret or rewrite
pinned Cascade 3.0.0 (`lean/Cascade.lean`, 67,189 lines) into Cascade 4.0.0. "Keep a running correspondence to the
inherited declarations, meanings, and guarantees, including where the newer account preserves them, changes the
premises, or changes what can be inferred." Not begun in Gen 9.

A Steward advisory note (2026-11-12, "at Will's request"; "Nothing here is a commission or a decision") proposed a
standard-name crosswalk, self-rated: `Determines` ≈ functional dependency (high); `NoSpurious`/`MixingClosed` ≈
lossless-join decomposition (medium); `RecordTracks` ≈ view-update translatability (medium); `StepsLift` = back
condition of a bounded morphism (high); `RoutesLift` ≈ path lifting (medium); `CoherentMatch`, `FIT` ≈ possibly
noninterference (low). "None was checked against a textbook statement or proved as a Lean equivalence." Its pruning
rule: prune by what model builders consume, never prune counterexamples.

## Present assessment against Version N (2026-12-01)
N is a rewrite of the Books I–II subject matter. I found no correspondence to Cascade 3.0.0 in N's `BOOK/` or
`README.md` (searches for "3.0.0" and "inherited"; `LEAN/` comments and `tools/` not searched). Parts of the
crosswalk are realised as N prior-art notes: the back condition is attributed to bounded morphisms (Book I §10.1);
difunctionality to Riguet; middle exchange is explicitly not claimed to be Beck–Chevalley. Whether the direction
survives N's adoption is Will's decision; it is listed as owed because it is labelled Owner direction and nothing in
the folder withdraws it.

## Residual question and next discriminator
If retained: a table keyed by 3.0.0 declaration (start with the anchors of recovery records D-47…D-54, each already
matched to N in `eval_D.md` §3) with columns preserved / premises changed / inference changed / not carried. The
3.0.0 parts with no N counterpart on present evidence are `Balance`, `Arithmetic` pair relations, `PortLaws`,
`SignConvention`, `ValueInUse`, the timed layer, and `RecordingModel` definability.
