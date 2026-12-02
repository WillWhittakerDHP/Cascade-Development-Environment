+++
id = "R-20261202-n-obl-extension-entry"
kind = "obligation"
status = "open"
targets = ["cross-book"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry EXTENSION-ENTRY"]
aliases = ["N:OBLIGATIONS:EXTENSION-ENTRY"]
+++
# Asking an extension's questions (N obligation EXTENSION-ENTRY)

**Original row:** N `OBLIGATIONS.md` `EXTENSION-ENTRY` · Asking an extension's questions (X).

Book I §15: a new setting is asked through `Cascade.askIn`; the convenience entry `Cascade.ask` enumerates the library's
own settings. *Version N:* the scoped entries `Cascade.askScoped` and `Cascade.askCellScoped` are wrappers beside
`Cascade.ask`, which is unchanged. The extension test (`tests/ExtensionProbe.lean`) adds vocabulary to reference questions, draws one
supplier from a Book II organization, and proves conservativity when the list of marking alternatives is nonempty, and
its failure when it is empty. *Contract for later books.*  Each extension states its setting as a value, proves its
account, and proves conservativity of its added vocabulary over the questions it does not read.

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.
