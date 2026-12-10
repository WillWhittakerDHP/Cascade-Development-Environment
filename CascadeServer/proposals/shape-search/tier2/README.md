# CE-16 Tier 2: bounded unfolding of Cascade-owned definitions

Tier 1 passed its blind review (see `../README.md`), so the brief allowed Tier 2. This directory records the experiment. Nothing from it is deployed.

## What was run

`Unfold.lean` is a MetaM extractor. For each Cascade-owned theorem statement, it delta-unfolds Cascade-owned definitions one level per round, for at most `depth` rounds (here 2). It never unfolds:

- Mathlib or core constants
- instances or projections
- `@[irreducible]` definitions
- recursive definitions (self-reference, `brecOn`, `WellFounded.fix`, `_unary`)

Each declaration gets a budget of 400k heartbeats, and runtime exceptions are caught. Results are printed with full names, and the Tier 1 `shapes.py` groups them with the same filters: ≥20 tokens, ≥2 modules, ≤12 members, generated lemmas excluded.

- `analyze.py`: Tier 1 against Tier 2 over the whole build, plus the controls.
- `names.py`: a names-only baseline for the groups that only Tier 2 finds.
- `scope.py`: per-scope lists, for comparison with the lexicographer run.

Runs were in workspace `eng-ce16-t2` on build `1.0.1+lean4.36.0-1657eb89fad5eb75`, 10 December 2026, after the job queue (#345) was live.

## Results

| | |
|---|---|
| extraction, all 265 modules, depth 2 | **49–52 s**; peak resident **2.4 GB** (VmHWM, all modules imported); 13 MB JSONL output |
| coverage | 10,935 owned theorems processed, 0 failures. Of the 6,127 indexed non-generated theorems: 6,121 extracted, 5,576 changed by unfolding |
| Tier 1 → Tier 2 groups | 146 groups (390 members) → **77 groups (177 members)**. 93 Tier 1 groups split, 0 grew, **11 new** (23 members) |
| controls R054, R071, R115 | apart at Tier 1, and still apart at Tier 2 |
| relation-functionality group (R151, 12 declarations) | together at Tier 1, **split** at Tier 2: each `*Correct_functional` unfolds to a different body, as the critic's "per-setting obligations" verdict implied |

### The difunctionality example (the brief's test)

The experimental declaration `CascadeResearch.Records.globalIds_iff_difunctional` (card fyc8986j, `exp:166b6d6f…/COMMISSIONS/B3-A10/histories/Records.lean`) was compiled into the workspace and extracted together with `Cascade.Assembly.eqRep_iff_difunctional`.

- **Tier 1 shapes differ.** One is `… ↔ C1 V3` and the other is `C1 V3 ↔ C2 V3`, because each hides its body behind a different constant.
- **After one round of unfolding the shapes are identical** (75 tokens): `(∃ G ι₁ ι₂, ∀ n m, ρ n m ↔ ι₁ n = ι₂ m) ↔ ∀ n n' m m', ρ n m → ρ n' m → ρ n' m' → ρ n m'`.

Unfolding finds this identity across differently named constants, and Tier 1 cannot.

One limitation: bound names are abstracted by **name**, not by binding scope. Two statements that reuse a name in separate binders, against one that does not, would differ. Here both happened to reuse their names in the same way.

### The 11 groups only Tier 2 finds, against a names-only baseline

A names-only baseline (the same final name component, or one name a suffix of the other) recovers **9 of the 11**. It misses two:

- `Combined.Public.tOcc_eq` / `Ops.vOcc_eq`
- `Cascade.Language.NameFamily.anonymous_le` / `Cascade.Language.OddCycle.edge_le`

### Cold lexicographer DETECT, against Tier 2 and names-only (return 002-lexicographer-1)

The lexicographer was not given shape search. Its scope was `Cascade.Language.*` plus `Combined.Public`/`Ops.*`: about 1,000 theorems, of which it extracted all and read ~30 candidate pairs. Group counts in that scope:

| scope | Tier 1 | Tier 2 | names-only (exact last component) |
|---|---|---|---|
| Language | 5 | 3 | 17 (mostly unrelated same-named lemmas) |
| Public+Ops | 42 | 19 | 6 (T-suffixed names defeat it) |

- **DETECT found everything Tier 2 found in scope, and more.** It found about 45 T-view template copies, 16 `rdT_*`/`rd_*` field pairs that state one fact twice, `isoBH`/`isoB` and `gsat_val`/`satC_val`, and the `Rule`/`Implication` closure parallel. That last one is not a group at either tier, because the hypotheses and types differ.
- **DETECT rejected the `NameFamily`/`OddCycle` groups**, including the pair names-only misses. The printed statements are identical but `family` is a different local example in each, so these are coincidences.
- **Surviving unfolding is not a clean "same fact" signal.** Some Tier 2 survivors are what DETECT classes as template copies (`possible_iffT`/`possible_iff`, `routeOptT_mono`/`routeOpt_mono`), and others are true one-fact-twice pairs (`rdT_Sx_get`/`rd_Sx_get`, `regOfT_val`/`regOf_val`).

## Recommendation

**Do not ship Tier 2 as build-wide groups or as an automatic lead source.**

- It costs about 50 s and 2.4 GB per build.
- It discards most Tier 1 groups, which the blind review found useful.
- Over the whole build it adds 11 groups. A names-only rule finds 9 of them, and the critic and lexicographer's reading rejects the remaining Language pair as a coincidence.
- A bounded cold DETECT did better in scope.

**The one clear gain is a pairwise question:** do two named declarations agree once Cascade-owned definitions are unfolded? That gain is the difunctionality example, which concerns an experimental declaration in a workspace. A small on-demand tool could answer it for two names, given a build or a workspace file, at the cost of one elaboration (seconds for a single module). Adding that would change research-tool behaviour, so it is proposed here (issue #348) rather than built.

**Built afterwards, with Owner approval:** `compare_unfolded` (#357), live since 10 December 2026. On the difunctionality pair it reports the same structure after one round of unfolding, with no constants renamed, and `definitionally_equal: true` (Meta isDefEq of the statements as written). No kernel check has confirmed this yet. It compares unfolded terms structurally, by binding position, which removes the bound-name limitation noted above.
