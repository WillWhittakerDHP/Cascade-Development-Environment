+++
id = "R-20261202-a10-consumer-relative-retention"
kind = "opportunity"
status = "open"
targets = ["Book I", "Book III", "cross-book"]
sources = ["B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories/Revision.lean (`Fut`, `le_fut`, `summary_suffices_iff`, `fut_anti`, `fut_withdraw_iff_profile`) and Ladder.lean (`traceEq_sync`, `Branching.trace_eq_not_block_eq`, `keySim_blockEq`, `traces_quot`) (provisional, on N-r2)"]
related = ["R-20261202-b3-stage-composition", "R-20261202-b3-pa-d07-sufficient-records-summaries-growth", "R-20261202-b3-pa-e02-withdrawal", "R-20261202-state-formation-operations", "R-20261202-observability-and-estimation"]
+++
# What a summary must retain is relative to its consumers

**Finding (provisional, Lean on N-r2).** For any class Ω of operations on inquiry states (or presents) and any present answer, *future equivalence* — no sequence of Ω-operations leads to different answers — is the coarsest relation refining the answer and preserved by the operations; a summary suffices for every future answer exactly when its kernel lies inside it; more operations give a finer relation. This is the Myhill–Nerode/Kalman construction. Different consumer classes give different coarsest relations: the formed family suffices for admissions and not for withdrawals; continuation words suffice for continuation questions in every synchronous context and not for blocking in a context; blocking-equivalence does not give continuation words either (critic's `Deadlock.blockEq_not_traceEq`), so the consumer equivalences form a lattice with incomparable members; failures lie above both and key simulation above failures (`failEq_traceEq`, `failEq_blockEq`, `keySim_failEq`).

**Why it matters.** It answers "is there one smallest record?" with "one coarsest *equivalence* per consumer class, and the classes disagree", and it gives a construction of an observational state from histories plus consumers, bearing on the Owner's question whether state precedes stage theory. It does not supply a physical reading: the transferred `Accounts` results show a separating record language is the extra supply.

**Opportunity.** Place the retention theorem in Book I beside `Supply` traces and `Sufficiency` (it generalizes `cache_sound_iff` and `no_withdraw_on_families`); study representation size and growth (PA-D07), timed and probabilistic consumers (A09's lumpability), and consumer classes mixing admission, withdrawal, correction and as-of queries.
