# CE-16 Tier 2: bounded unfolding (draft, not yet run)

Tier 1 passed its blind review (see `../README.md`), so the brief allows Tier 2.

`Unfold.lean` is a MetaM extractor. For each theorem statement in a Cascade-owned namespace, it delta-unfolds Cascade-owned definitions one level per round, for at most `depth` rounds. It does not unfold:

- Mathlib or core constants
- instances or projections
- `@[irreducible]` definitions
- recursive definitions (self-reference, `brecOn`, `WellFounded.fix`, `_unary`)

It then pretty-prints the result with full names, and the Tier 1 `shapes.py` groups the output.

Planned measurements:

1. **The three-edge difunctionality example.** Unfold `CascadeResearch.Records.globalIds_iff_difunctional` and `Cascade.Assembly.eqRep_iff_difunctional`, and check whether their shapes agree. The experimental declaration is fyc8986j's `exp:166b6d6f…/COMMISSIONS/B3-A10/histories/Records.lean`, compiled into a workspace so it is indexed there.
2. **The controls.** Re-run the three Tier 1 negative controls (R054, R071, R115) and confirm they stay apart.
3. **Extraction cost.** Time, memory, and coverage (theorems changed, failed, and depth used) over all 265 modules, at depth 2.
4. **A detection comparison.** A cold lexicographer DETECT run with unfolded shapes, against a names-only baseline.

**Status (2026-12-10 04:00Z):**

- The first test check never finished. It ran for more than 20 minutes with the server saturated by research checks (load average about 12.8 on 6 vCPUs, eight checks running), and was cancelled to give its slot back.
- These runs are lower priority than research. Under PR #345 they would wait in the queue behind research instead of taking a slot.
- `scratch/T2Small.lean` (Cascade.Assembly only, two declarations) is ready in workspace `eng-ce16-t2`, for a quiet window.
