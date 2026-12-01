---
id: G9R-C-20
title: Two wholes considered together "as a single whole" — admitting the composite is itself the connection; a merge forgets the pair
kind: recovered-result
status: partially-resolved
classification: conservative-extension
books: [II]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:42-50", "work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean:775-850,878-945", "work/2March08/STEWARD_ACCOUNT.md:43-50,238"]
recovery_records: [C-40]
n_evidence: [Organization.Language.addWhole_homEquiv, Organization.Language.addWhole_shareM_iff, Organization.Language.IncHom.shareM, Organization.Incidence.CoMembership.combined_grammar_imports_adjacency, Organization.Incidence.istar_eq_iff_nestClosed, Organization.Correspondence.transR_eq_iff_shareM, Organization.Occurrence.forget_loop]
recovery_lean: []
depends_on: [G9R-C-19]
importance: medium
---
## Historical observation (Gen 9)
Owner hypothesis F (intake v12, 2026-11-19): "two wholes that can be either adjacent or connected as a single whole
without negating their independent organization as wholes".

Steward construction (2March08): `adjoin X U V : OrgAccount M (Option W)` adds one composite whole containing the
members of `U` and of `V`, with `U`, `V` as its subwholes.
- `adjoin_keeps`: every field on old pairs is unchanged, `U ≠ V` still, local connectedness of old wholes unchanged.
- `adjoin_joins`: members of `U` and `V` become co-members, and `U`, `V` become connected in the incidence grammar.
  `adjoin_nest`: connected in the nesting grammar. `adjoin_example`: not connected in the link grammar.
- Merge instead of adjoin: `merge_forgets_register` (a register pair whose ends merge is invisible to the projected
  step relation); `register_projects` (at distinct images it survives); `merge_nonregister_images` (a fine
  non-register pair can map onto a coarse register pair realised by another fine pair).

Steward finding: "as a single whole" stayed ambiguous among five readings — common container, admitted composite, a
relation, a pair question, a merge. None was selected. Consequence drawn: a composite cannot be cited as evidence of
connection, because in two of the three grammars it *is* the connection.

## Present assessment against Version N (2026-12-01)
The Owner's phrase asks for two things at once: the wholes remain themselves, and they count as one. N's incidence
chapter gives the first half a clean form and shows the cost of the second.

Independence preserved: adding a whole is a map of incidences; old overlaps are carried forward and reflected
(`Organization.Language.IncHom.shareM`, `addWhole_shareM_iff` for the empty case). That is `adjoin_keeps`.

The composite is the connection: N's version is `CoMembership.combined_grammar_imports_adjacency` — a relation reached
only because the grammar counts co-membership as a step is imported, not derived. `adjoin_joins` is the same fact with
the composite as the imported step. Inherited versus immediate membership (`istar_eq_iff_nestClosed`) is exactly the
difference between `adjoin_joins` (members of `U` and `V` become co-members only through the composite, i.e. by
inheritance) and the unchanged immediate memberships.

N's `addWhole` adds an *empty* whole and proves it invisible to positive existential questions
(`addWhole_homEquiv`). Gen 9's `adjoin` adds an *inhabited* one and is therefore visible: it creates overlap. N has no
construction for adding an inhabited composite; it would be new vocabulary that changes no existing answer.

The merge reading is N's transport of identity: `Organization.Correspondence.transR_eq_iff_shareM` (merging turns
identity into overlap) and, for occurrences, `Organization.Occurrence.forget_loop`. `merge_forgets_register` is the
occurrence-loop case.

My assessment of the hypothesis itself, kept apart from the Owner's wording: of the five readings, only "admitted
composite" and "a pair question" satisfy "without negating their independent organization"; a merge negates it by
construction. And the admitted composite does not distinguish adjacent from connected — it yields the same
co-membership either way. So hypothesis F as stated does not by itself supply the adjacent/connected difference; that
difference has to come from G9R-C-19.

## Residual question and next discriminator
Lean target over `Organization.Incidence`: define `adjoinI I U V : M → Option W → Prop` (members of the new whole are
those of `U` or `V`) and prove (a) `ShareM (adjoinI I U V) (some w) (some w') ↔ ShareM I w w'`; (b) the new whole
overlaps `some w` iff `w` overlaps `U` or `V`; (c) the inclusion `I → adjoinI I U V` is a homomorphism and is a
homomorphic equivalence iff some existing whole already contains `fib U ∪ fib V`. (c) is the precise sense in which a
composite adds information: exactly when no existing whole already plays its part.
Open for the Owner: which of the five readings was meant.
