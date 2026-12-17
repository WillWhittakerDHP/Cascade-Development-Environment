# The successor tree

The live version of every research Lean file of Cascade, in one tree that builds against the adopted
foundation. It was assembled from every branch that held research Lean (`../consolidation/population.json`
pins each path to the commit of its live version and lists what was left out and why), and it is where
duplicate mathematics is consolidated: one definition, one name, every caller migrated, the duplicate deleted.

* A file's module name is its path under this directory (`Research/B005/Hull.lean` is `Research.B005.Hull`;
  a directory with a hyphen is quoted, `COMMISSIONS.«B3-A08».organized.Formation`). Any file can import any other.
* The branches the files came from, the immutable release and `../Inherited/` are untouched; this tree is the
  successor of those sources, not an edit of them.
* Build, find and migrate with the tools in `../consolidation/` (its README has the rule, the commands and the
  ledger of what was merged). `../consolidation/ACCOUNT.md` is the before/after account.
* Not every file compiles: `../consolidation/tree.py status` lists the ones that fail or are blocked, with the
  first error. They are unfinished work, not exclusions.
