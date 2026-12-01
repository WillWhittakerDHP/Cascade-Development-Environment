---
id: G9R-C-18
title: The automorphism obstruction to deriving a relation from organization — a corollary of N's isomorphism invariance, with "kinds fixed" as "kinds in the signature"
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean:138-239,262-345,350-471", "work/2March08/STEWARD_ACCOUNT.md:23-33", "work/2March09/freeze/FREEZE_2M09_CLAIMS.md:96-97,113-117", "work/2March09/probe/CrossOrgProbe.lean:19-52,129-296", "work/2March09/STEWARD_ACCOUNT.md:24-37,134-144,158-168"]
recovery_records: [C-37, C-38]
n_evidence: [Cascade.Language.Iso, Cascade.Language.Iso.sat_iff, Cascade.Language.Iso.answer_eq, Organization.Language.incInterp, Organization.Perspectives.cell_below_both_iff, Organization.Perspectives.joint_in_one_org, Organization.Incidence.CoMembership.same_incidence_different_links, Organization.Occurrence.forget_swap]
recovery_lean: []
depends_on: [G9R-C-19]
importance: high
---
## Historical observation (Gen 9)
`Row R A B C := R A B ∧ R B C ∧ ¬ R A C`. `Auto X` is a bijection of members and wholes preserving all five fields of an
`OrgAccount`; `LabelFree R := ∀ X φ v w, R X (φ v) (φ w) ↔ R X v w`.

- **`no_labelFree_row_of_auto`**: if `R` is label-free and some automorphism fixes `A` and sends `B` to `C`, then
  `¬ Row (R X) A B C`. Instance: three wholes, one member each, nothing joined. `account_underdetermines_row`: no
  function of the account satisfies both rows `A B C` and `A C B`.
- **Escapes** (reviewer M1): `marks_row` (a self-link on `B`; reading "exactly one of the two is marked") and
  `count_row` (`B` has two members; reading "exactly one of the two has two members") are label-free and satisfy the row
  with nothing connected. The unsupported step is treating the asymmetry as evidence of adjacency.
- **Scope correction (2March09, after an Owner challenge).** The obstruction is conditional on a single organization.
  Probe `MultiOrg K M G`: groups carry a distinction kind, automorphisms fix kinds. With only the floor group populated
  the row `w ~ s, s ~ x, ¬ w ~ x` is blocked (`floorOnly_no_row_wsx`). With room and plumbing groups populated the
  label-free reading "co-participate under a non-floor distinction" satisfies it (`full_row`) and no automorphism swaps
  `w`, `x` (`full_no_swap`). With kinds free, the swap returns (`full_swap_if_kinds_free`).
- **Owner hypothesis under test** (owned by evaluator D; the mathematics only here): organization emerges from the
  interaction of organizations disclosed under different distinctions. Supported: overlap across kinds breaks
  symmetries one organization leaves. Not shown: adjacency from overlapping membership alone — with two walls in the
  same groups no label-free reading separates them (`bath_cannot_select`); an "assembly" group separates them but its
  natural warrant is the adjacency itself. The relation the full model does produce is co-membership.

Standing: AdjConn unseated; probe is a standalone core-Lean file, 19 theorems, revision 2 not re-reviewed; the Owner
rejected the 2March08 proposed findings before adjudication.

## Present assessment against Version N (2026-12-01)
N has no automorphism statement. It has the theorem the obstruction is a case of.
`Cascade.Language.Iso.sat_iff`: an isomorphism of interpretations preserves and reflects every formula, with the
assignment mapped along it. Take the isomorphism from an interpretation to itself. Then every relation *definable by a
formula of the signature* is invariant under every automorphism, which is `LabelFree` for that relation, and
`no_labelFree_row_of_auto` follows in two lines. An incidence is an interpretation (`Organization.Language.incInterp`),
so this applies to Gen 9's setting directly. (Gen 9's `LabelFree` is a semantic condition and covers relations that are
not definable; the N route gives the obstruction for the definable ones, which are the ones a question can ask.)

N also makes the scope correction exact instead of ad hoc. `Cascade.Language.Iso` must preserve constants (`const_eq`)
and each relation symbol (`holds_iff`). So:
- "kinds fixed" = the distinction kinds are *symbols or constants of the signature*; every automorphism fixes them, and
  formulas may mention them;
- "kinds free" = the kinds are *elements of a sort*; automorphisms may permute them, and no formula can name one.
`full_no_swap` versus `full_swap_if_kinds_free` is the difference between those two signatures. The escapes `marks_row`
and `count_row` are definable relations, as they must be.

The Owner's hypothesis, in N's terms, is Book II Chapter 3. Several perspectives on the same bearers, put side by side
in one cell organization, record what no single perspective does
(`Organization.Perspectives.joint_in_one_org`; two classes share a cell iff some bearer is in both,
`cell_below_both_iff`). Perspectives are tags in the presentation, i.e. kinds fixed. So N already contains the supported
half as a construction, and its opening line — "sharing a class is not sharing a place" — is the unsupported half
stated as a boundary. Nothing in N derives adjacency from co-classification, and
`CoMembership.same_incidence_different_links` shows one incidence compatible with different links.

## Residual question and next discriminator
(1) Lean target (short): for `h : Cascade.Language.Iso I I` and a formula `φ` with two free variables,
`sat I (ρ[x ↦ h a, y ↦ h b]) φ ↔ sat I (ρ[x ↦ a, y ↦ b]) φ`; corollary: no definable `R` has `Row R A B C` when some
automorphism fixes `A` and sends `B` to `C`. This replaces the Gen 9 `OrgAccount`-specific proof by one valid for every
signature, including multi-incidence ones.
(2) The useful converse is open in both projects: when a finite interpretation has *no* automorphism swapping `B` and
`C` over `A`, is there a formula separating the pairs `(A,B)` and `(A,C)`? For finite structures with full first-order
logic, yes (orbits of tuples are definable). For the positive existential fragment N's questions mostly live in, no in
general — and that gap is where "symmetry is broken but the question still cannot ask" would show up.
(3) For the Owner hypothesis: the open case is a multi-perspective organization with *sided* boundary elements
(G9R-C-19). `Organization.Occurrence.forget_swap` says sides are lost exactly when positions are forgotten; whether an
occurrence structure with positions, plus perspectives, yields a definable "separates" relation with no automorphism
obstruction is a finite check on the Gen 9 probe table.
