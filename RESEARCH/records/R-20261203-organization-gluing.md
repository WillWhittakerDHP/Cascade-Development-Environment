+++
id = "R-20261203-organization-gluing"
kind = "idea"
status = "open"
targets = ["Book III", "Book II", "Book I", "cross-book"]
sources = ["B3-A12 attachment return, COMMISSIONS/B3-A12/attachment (provisional, N-r2): Attachment.lean, Hiding.lean, Modes.lean", "N-r2 Cascade.Assembly: fieldEq_iff_amalg, rect_iff_product, CyclicMarginals.cyclic", "Abramsky and Brandenburger, 'The sheaf-theoretic structure of non-locality and contextuality' (2011); Vorob'ev (1962) on consistent marginals; Beeri, Fagin, Maier and Yannakakis (1983) on acyclic database schemes; Reiter (1987) on consistency-based diagnosis"]
related = ["R-20261202-bearer-degrees-of-freedom", "R-20261202-b3-pa-b02-comparing-presentations-subject", "R-20261202-b3-pa-c02-criterion-applied-value-equality", "R-20261202-b3-pa-e02-withdrawal", "R-20261202-intended-observed-attribution", "R-20261202-b3-pa-c06-order-change-recurrence", "R-20261202-state-through-interfaces"]
+++
# When does state attributed to organizations amount to state of the bearer?

Attributing a set of conditions to a bearer induces, by restriction, an attribution at each of its organizations. Going back is a sheaf condition with two halves. **Separation** asks whether the organization-level attributions determine the bearer-level one; **gluing** asks whether a given organization-level attribution comes from any bearer-level one at all.

## What is established (B3-A12, provisional on N-r2)

For constituents `P` with value types `V p`, organizations as subsets of `P` and possibility-set attributions:

- A greatest bearer-level candidate exists, and a family is realisable exactly when that candidate realises it (`realizable_iff_canon`).
- Two organizations that agree on their overlap always glue (`glue_two`), which is Book II interface assembly in sheaf form.
- Three pair-organizations of three Boolean constituents, each attributing "my two members differ", agree on every overlap but have no bearer-level realisation (`Triangle.compatible`, `Triangle.not_realizable`; Boolean core from N-r2 `CyclicMarginals.cyclic`). Withdrawing any one organization's attribution restores a realisation (`Triangle.withdraw_restores`).
- With every constituent able to vary, organization-level attributions separate every bearer-level attribution exactly when the cover contains the whole bearer (`separates_all_iff`).

So bearer-level and organization-level attachment coincide only under conditions on the shape of the cover: a whole-level organization for separation, and acyclic overlap for gluing (proved here only for two organizations).

## Interpretations that remain open

An unrealisable compatible family means different things under different readings. If the organizations are simultaneous descriptions of one bearer at one time, it is an inconsistency to be located, and minimal withdrawals are its diagnoses. If they are different occasions or contexts, it may be a coherent attribution with no bearer-level state, as in contextuality. The mathematics does not choose. A relationship-carrying attachment, with state on pairs of organization and local condition, could record the choice; it has not been constructed.

## Questions

- **Running intersection.** Does Vorob'ev's theorem (pairwise consistency suffices for every family exactly when the cover is acyclic) hold for Book II organizations with interfaces, ports and nesting rather than flat subsets?
- **Time as a cover.** On overlapping time windows, "toggle each step" around an odd cycle is the triangle. Are recurrence and acyclicity questions colouring and gluing questions over a cover of time? See [recurrence](R-20261202-b3-pa-c06-order-change-recurrence.md).
- **Stronger attributions.** Abramsky–Brandenburger separate probabilistic, possibilistic and strong contextuality. Which level do graded evidence and error bounds (A09) need?
- **Changing constituents.** Every result fixes `P`. Replacement, merge/split and re-identification change the base of the cover itself.
- **Diagnosis as revision.** Do minimal conflicts and hitting-set diagnoses give the right shape for revision when intended and observed organizations disagree? See [withdrawal](R-20261202-b3-pa-e02-withdrawal.md) and [intended and observed attribution](R-20261202-intended-observed-attribution.md).
