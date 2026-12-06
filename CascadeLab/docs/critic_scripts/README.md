# Critic scripts

Unregistered scripts written by critics during CL-01. They are kept as history, not instruments: none is in the
index, and none is run by `selftest`.

**`fuzz_rel.py` was promoted in CascadeLab 1.9.0 as the `relational-fuzz` instrument** (issue #216): generator in `cascadelab/finite/relational_gen.py`, runner in `cascadelab/relational_fuzz.py`. This copy is kept as history.

## `fuzz_rel.py`: the `validate_spec` question (answered for the Owner's CE-02 rulings, 2026-12-06)

The CE-02 archivist pilot judged `fuzz_rel.py` "not yet" and asked whether `lean.relational.ask_term`'s call to
`finite.relational.validate_spec` refuses the generator's deliberately ill-sorted specs before N sees them, which
would hollow out the comparison between N's `invalid` refusal and Python's `well_typed`.

It doesn't. `validate_spec` checks the encoding only (naturals, shapes, key collisions, duplicate open tuples), never
sorts. Over seeds 0–4999 of the script's own generator, 3,644 specs pass it, and 2,255 of those (62%) are ill-sorted:
they reach N, so the `invalid` comparison is exercised.

There is a different problem: 1,356 of the 5,000 (27%) contain a duplicate open tuple, which `validate_spec` refuses.
`fuzz_rel.py` builds every spec's Lean source in one loop without catching `SpecError`, so any batch that contains
such a seed stops before N runs, and N's own handling of duplicate open tuples is never tested. Before a promotion,
the generator must either deduplicate open tuples or count Python-side refusals separately, beside the fixed-seed
fixture, the planted-wrong-verdict control and the custodial fixes the pilot listed.

`offset_cex.py` no longer runs (`relabel_bearers` has no `offset`); its idea is in `transform.bearers()`.
