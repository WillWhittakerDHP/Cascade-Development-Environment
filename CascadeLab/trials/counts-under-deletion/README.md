# counts-under-deletion

Maintain the counts by x of a finite family of pairs while pairs are deleted. The updater sees only each deletion
request (x, y), never whether the pair was present, and cannot reread the source.

Start: `cascadelab trial show counts-under-deletion`, then `trial status` and `trial run`.

- **sql-rows@1** (SQLite, one row per pair) and **fn-rows@1** (adjacency map in Python) are independent
  realizations of the full demand. Both pass every workload against `reference.py` (an explicit set of pairs).
- **counts-only@1** keeps only the counts and decrements on every request. It is the deliberate failure: first
  divergence on the crossed family {(0,1),(1,0)} after `delete (0,0)`; minimal witness {(0,1)} then `delete (0,0)`
  (`witnesses/`, regression `absent-pair-delete`). Retired with that reason; still replayable.
- **counts-only@2** is the same rule under a narrowed demand (`counts-after-present-deletions`: the caller promises
  each deleted pair is present). It passes where the precondition holds and is `not_applicable` elsewhere. Its
  ground, `grounds/CountsDelete.lean`, proves the rule exact under that precondition and wrong without it, for a Lean
  model of the rule; that proof does not verify `v2.py`.

The Toy Box side of the same question: `cascadelab toy determine CascadeLab/examples/toybox/counts_after_delete.json`
(counts by x and y fix the present counts; they leave the counts after deleting (0,0) open between the diagonal and
crossed families).
