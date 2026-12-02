# Extension docket (concise, evidence-driven)

Ordered by demonstrated need. Each item: need (evidence) → smallest change → check. None is
required for the 0.2.0 candidate to be usable. **X-1 was built in 0.2.0** (`book1-diff --rows`). Add only when a commission actually needs it
(PROCEDURE §3).

| # | Item | Evidence of need | Smallest change | Check |
|---|---|---|---|---|
| X-1 | **(done in 0.2.0)** Brief-shaped Book I result rows | T1 Lab arm wrote a ~160-line driver because `book1-diff`'s report is per-document, not one row per (input, query) | `book1-diff --rows out.jsonl` emitting one flat row per (doc, query, mode): N class/verdict/route/refusal/which list + oracle fields + flag | fixture with expected rows; projection list unchanged |
| X-2 | **Presentation-setting adapter + completion enumerator** | recovered `shape_diff.py` targets `Shape.Route` (absent from N); N's `Setting.presentation/split/leafClaim` have no Lab path | Lean emitter for `PresentationAsk` (`Form.Pres`) like `lean/relational.py`; port the completion enumerator as its challenger | agree on `shape_diff gen` families; kernel check if reducible (test first, cf. O-2) |
| X-3 | **Full-projection oracle mode** | T1 Lab arm needed the brief's full bit projection; the oracle's reduction is argued, not proved | `oracle.ask(..., projection="full", bearers=…, attrs=…)` enumerating all listed bits | full and reduced modes agree on generated families (evidence for the reduction) |
| X-4 | **Isolated resource-capped runner** | recovered `run_isolated.py`/`run_matrix2.py` (RLIMIT_AS, OK/TIMEOUT/OOM/ERROR/SKIPPED, monotone skip); Lab `run.run` has timeout only | `run.run(..., mem_bytes=…)` with preexec rlimit and `oom` class; `skip_after_fail` helper for scale families | fixture that exceeds a tiny cap → `oom`/`timeout`, never an answer |
| X-5 | **Mention-view / projection transforms** | recovered `gen_free_view.py`; Book I relevance/projection questions | `transform.mention_view(doc, query)` with the stated expected effect from N's view theorems (cite them) | oracle invariance on generated families + N comparison |
| X-6 | **Scoped replies** (`askScoped`, `askCellScoped`) | commission asks for scope-carrying entries; no Lab adapter yet; **CL-02 T5**: the Lab arm hand-wrote the whole cell-scoped pipeline (no instrument) | Lean emitter printing the scope report fields verbatim | N `tests/ReplyScope.lean` cases re-expressed and matched |
| X-7 | **History CLI from named tables** | T3 Lab arm used the Python API because `history --system` needs index-coded moves | accept `{states, labels, delta:{state:{label:target}}, obs, key}` | round-trip fixture |
| X-8 | **Joint, supplied, stand-in, orgs adapters** | not exercised in CL-01 | one emitter per setting when a commission needs it | per-setting refusal/answer fixtures |
| X-9 | **Kernel-reducible Book I checker** (native, *not* Lab) | MATH_RETURN O-2 | owner decision; outside locked N | — |
| X-12 | **Nondeterministic systems in `history`** | CL-02 T6: belief-set propagation vs history enumeration written by both arms; `history` is deterministic-only | `System` with set-valued moves; subset construction as the second method | agree with enumeration on generated systems |
| X-10 | **(done in 0.3.0)** Hash-chained bank ledger | CL-02 critique I5 (the label is now fixed in code; other ledger fields are still editable) | append-only events with `prev_sha256`; `bank status` verifies the chain | tamper fixture → status exit 1 |
| X-11 | **Batched relational asks (one Lean process, many specs)** | CL-01 T2-Lab: 156 asks × 3.65 s | `relational --batch DIR` writing one file with per-spec `LAB` lines and per-spec theorems | see CL-02 measurement in `INVESTIGATIONS/CL02/README.md` before building |

Retired from consideration: reviving old schemas (`budget`, `Shape.Route`), regex declaration maps,
one-shot packaging/renaming scripts, the historical aggregate wrapper.
| X-13 | Independent type checker (nanoda via Lean Action) in the canonical-verification tier | CL-03 CI supplement: leanchecker replays N in ~21 min (measured); nanoda is a genuinely independent kernel implementation but needs a Rust toolchain on the runner | `nanoda: true` in a manual workflow; compare with leanchecker on N | runs on N; records time |
| X-14 | Converter for exact D1/D2/D3 selection files into history evidence | the real ledger keeps three unresolved items; only maintained-collection evidence is supported | `bank history-evidence` accepting validated selection records | fixture from synthetic selection outputs |
| X-15 | Passage search by section/phrase with ready pins | CL-03 investigator located prose by grep | `dir passage --section "II §6.4"` | fixture against BookII.md |
| X-16 | Axioms and line ranges in `trace render` | CL-03 investigator | include verified axioms when `--run` | — |

