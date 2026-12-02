+++
id = "R-20261202-fr-input-renaming-theorem"
kind = "obligation"
status = "resolved"
targets = ["Book I"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation XW-4 and §9 (paper arguments); the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "RESEARCH/register-recovery/lean (CL-05 research tree over Version N; builds against the provisioned N, axiom audit: propext, Classical.choice, Quot.sound only): `RegisterRecovery.semanticAnswer_ren`, `RegisterRecovery.semanticAnswerA_ren`, `RegisterRecovery.Org.atoms_ren`"]
aliases = ["FR:XW-4"]
related = ["R-20261202-n-live-v1-identifications-completions", "R-20261201-n-obl-persist"]
disposition = "Proved over Version N in RESEARCH/register-recovery/lean (kernel-checked, axioms audited); a research result, not adopted into the canonical books."
+++
# Input-level bearer renaming preserves the semantic verdict

XW-4 was a paper argument: a simultaneous bearer renaming of candidate referents, μ, bearer literals and
interpretations should preserve `semanticAnswer`. The stabilization register did not claim it. Version N keeps the
anonymous fragment only (`Cascade.fsem_rename`, `Cascade.answerOf_neutral`; `refIs` is not neutral).

**Proved in CL-05 over Version N** (research tree, not adopted into the books). For a permutation σ of bearers:
`RegisterRecovery.semanticAnswer_ren` gives
`semanticAnswer (Input.ren σ I) (Question.ren σ q) = semanticAnswer I q`, where `Input.ren` maps candidate referents
and the organization's model, and the bearer literals (`exists_`, `refIs`) of constraints, laws and the question. It
covers the whole language. The proof goes through the supplier-generic statement `semanticAnswerA_ren` (meaning,
admissibility, answers and possible answers are each invariant) and `Org.atoms_ren` (renaming μ renames the four
structural atom families, including membership in the ordered meaning). Executable routes are not covered; N proves
them equal to `semanticAnswer` on their own classes.
