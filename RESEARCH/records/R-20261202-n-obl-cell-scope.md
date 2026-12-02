+++
id = "R-20261202-n-obl-cell-scope"
kind = "obligation"
status = "open"
targets = ["Book II"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry CELL-SCOPE"]
aliases = ["N:OBLIGATIONS:CELL-SCOPE"]
+++
# Replies that speak only of a listed classification (N obligation CELL-SCOPE)

**Original row:** N `OBLIGATIONS.md` `CELL-SCOPE` · Replies that speak only of a listed classification (F; met by Version N at a narrow contract).

The cell generator answers *determined no* about an unplaced bearer: an unlisted bearer and an unclassified one share
the empty signature (Book II §3.2; `Organization.CellGen`). The reply does not say that it speaks only of the listed
classification. *Contract shape.*  A reply over a generated organization marks bearers outside the listed ones, or the
question is refused for them. *Version N.*  **Met with a marker; the theorem was never false.**  What the generated organization says is proved
exactly: a bearer is a constituent of a class blob iff it is listed and in the class
(`Organization.CellGen.Spec.constituent_classBlob_iff`); an unlisted bearer satisfies no class predicate
(`Organization.CellGen.Spec.unlisted_holds_nowhere`) and agrees with every unclassified listed bearer
(`Organization.CellGen.Spec.emptySignature_agree`); answers are invariant under extending the listing for questions
whose candidates are listed (`Organization.CellGen.Spec.listing_invariant`), and listing an unlisted classified bearer
changes its answer (`Organization.CellGen.Spec.listing_changes_atom`).  `Cascade.askCellScoped` returns the unchanged
polar reply (`Cascade.askCellScoped_reply`) with `listed` exactly when every candidate the input supplies is listed
(`Organization.CellGen.Spec.cellScope_listed`, `Organization.CellGen.Spec.cellScope_unlisted`). So a *determined no*
marked `listed` is a negative about the supplied classification, and one marked `unlisted` says only that the listing
does not place the bearer. Neither is a claim of physical absence; no existence law or closure was added. Tests
(`LEAN/tests/CellScope.lean`): listed classified and unclassified bearers, unlisted classified and unclassified, two
holders of the empty signature, a mixed candidate list, a changed listing, composed questions, membership vs
constituency, counting vs membership, malformed input; planted false claims rejected
(`LEAN/controls/FalseCellListed.lean`; `LEAN/controls/ListingHypothesisNeeded.lean` shows the listing hypothesis of
`listing_invariant` cannot be dropped). *Version N, after a case draw [restricted].*  The draw found `listed` returned for listed bearers that the classification
places in no class of the perspective asked. Repaired: a fourth case `unclassifiedAlong gs`, and `listed`
only when every candidate is in some class of each perspective that the question, its constraints or its definitional
laws read (`Organization.CellGen.Spec.cellScope_listed_covered`, `Organization.CellGen.Spec.cellScope_unclassifiedAlong`;
`LEAN/controls/FalseUnclassifiedListed.lean`). No verdict changed. A case draw [restricted] found no further
defect in the computation but one clear case the marker cannot see: a record that decides some classes of a perspective
for a bearer and leaves another open — a classification decides every membership of a listed bearer. Documented
(Book II §3.3, "What a classification asserts"). *Status.*  **Met at a narrow, stated contract; not a blocker at that scope.**  Every negative is either about a listed
bearer the classification classifies along the perspective asked, or marked. *Residual (X).*  (a) Per-class *decided* membership in a classification, so that a partly decided perspective is
representable and marked (the alternative today is an interval of suppliers, or splitting the perspective); (b) the
marker is conservative — it reads every candidate of the input, and the root reads every perspective — so some answers
are over-marked; (c) `Cascade.ask` itself carries no marker: scope is a separate return.

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.
