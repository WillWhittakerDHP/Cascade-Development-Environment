# Findings for adjudication

None of these was repaired. No native file, no Book III register and no earlier log was edited. Each item gives its scope, its evidence and a proposed handling, for an explicit Owner decision.

None is a defect in the formal mathematics. The library builds from source. The axiom audit is clean, and every case bank, control, declaration check and draw regression reproduces N's recorded outputs (`CLOSEOUT_STATEMENT.md`). F1 concerns the archive's packaging. C1–C5 concern canonical prose, companions and docstrings: what the listing marker reports, and how to supply partially decided records.

## F1 — A manifest-pinned bytecode cache is rewritten by the native checks (packaging; blocks the "identical digests" requirement)

**Scope.** `NATIVE/tools/__pycache__/gen_docs.cpython-313.pyc`, one of two Python bytecode caches that are part of the 374-file canonical identity.

**Observation.** After `run_checks.sh`, `sha256sum -c ../NATIVE_MANIFEST.sha256` reports 373/374. The digest was `4adc1f8f…388a` as shipped and is `6a97504e…1cc1` after the run. Every other shipped file is unchanged, including all 369 source and text files and the other cache, `docslib.cpython-313.pyc`.

**Cause.** Established in `commands/logs/21_pyc_rewrite_analysis.log`:

1. The shipped cache records its source's modification time as 1796099405, an odd second.
2. ZIP stores times at two-second resolution, so `tools/gen_docs.py` extracts with mtime 1796099406.
3. Python therefore judges the cache stale. When `tools/check_docs.py` runs `import gen_docs` (step `10_check_docs`), it rewrites the cache.
4. `python3 -I` ignores `PYTHONDONTWRITEBYTECODE`, so the harness's export of that variable does not prevent the rewrite.

The rewritten cache unmarshals to a code object equal to the shipped one, field by field and recursively. Only the cache header's timestamp and the marshal byte layout differ. `docslib`'s cache survives because its source time is an even second. Both versions of the file are kept in `native_postrun/`.

**Consequence.** On any fresh extraction of the locked archive, running the native README's own documented checks changes one manifest-pinned file. Under `set -euo pipefail`, the START_HERE command block therefore exits 1 at its final manifest check (`commands/logs/20_closeout_main.log`). This is the first and only failure. It was preserved and not rerun, because the cause lies in the archive, not in the detached harness.

**Proposed handling (Owner's choice).**
- (a) Record that the two `__pycache__` files are build by-products whose digests are not reproducible under the documented commands. Judge N's native identity on the other 372 files, which reproduce exactly. This needs no change to N.
- (b) If a successor identity is ever adopted for another reason, exclude `__pycache__/` from the native tree and its manifest.
- (c) A detached harness could run Python with `-B` to avoid rewriting the cache. That would hide the property, not change it, so it is not applied here.

## C1 — Book II §3.3: the post-r4 remedy is not faithful for several bearers (moderate; introduced by the post-r4 edit)

**Scope.** `BOOK/BookII.md`, lines 284–289 (section "What a classification asserts"), which says a partially decided record "is supplied faithfully … by moving the classes it leaves open for a bearer into a perspective of their own, in which the bearer then has no class and the marker reports it."

**Evidence.**
- `inPersp p b` holds when *any* class tagged `p` contains `b` (`LEAN/Organization/CellScope.lean:304`), and a class carries one tag.
- Suppose two bearers have overlapping but unequal open sets: bearer 20 is open on {C1, C2}; bearer 21 is in C1 and open on C2.
- Moving 20's open classes into one perspective makes "is 21 in C2?" a **determined no marked `listed`**, with no flag on 21's open membership. Moving per bearer in the other order gives the same result.
- One perspective per class instead gives `unclassifiedAlong [(2,[21])]`.

The critic's probe `critic_r5/probes/r5_move_open_classes.lean` compiles against the built library with every guard passing (`commands/logs/40_probe_r5_move_open_classes.log`). A liveness control that inverts the decisive guard fails with exactly one error, as required (`critic_r5/probe_controls/`, `commands/logs/41_probe_control_inverted_b.log`).

The r4 critic's proposed wording carried the condition this sentence dropped ("in each new perspective the record, for each bearer, either decides every class or places it in none"). The detached critics README therefore misdescribes this hunk when it calls the post-r4 edits "the critic's own wording or narrower" (D1).

**Proposed wording** (critic's proposal, not applied): "…by splitting the perspective so that, in each new perspective, the record decides every class for each bearer or places the bearer in none of them (one perspective per class, with an explicit 'not' class for a decided negative, always suffices); a bearer left open there is then in no class of that perspective, and the marker reports it whenever that perspective or the root is read; or, …"

## C4 — CASES.md Q5 states a marker value that the compiled test contradicts (false statement in a canonical companion)

**Scope.** `BOOK/CASES.md:1280`, which says "the marker says `listed` for `12`".

**Evidence.** I checked this directly. `LEAN/tests/CellScope.lean:52` guards `askCellScoped S (Iw [[some 12]]) (inGas 0) == some (no, .unclassifiedAlong [(0, [12])])`, and that test passed in this run (`native_checks/03_test_CellScope.log`). CASES.md's own Q6 (lines 1294–1295) says "is `12` gas?" is "marked unclassified along fuel". The books are correct (Book II §3.3 table). This text predates the r4 diffs.

**Proposed wording** (not applied): "…the marker says unclassified along fuel for `12` and `unlisted` for `13` and `14`."

## C3 — The superseded marker wording survives in Lean docstrings and the generated technical reference (moderate; parallel to r4's N1)

**Scope.** I verified each location directly:

- `LEAN/Organization/CellScope.lean`:
  - lines 39–40 ("in no class of a perspective the question reads")
  - lines 286–288 (the `unclassifiedAlong` constructor docstring)
  - line 295 (`readPersps` docstring "The perspectives a question reads"; the function also reads the constraints and all laws)
- `LEAN/Cascade/AskScoped.lean:30–31`
- the generated copies in `BOOK/technical/01_answering.md` (around lines 1285–1286 and 1330–1331)

Separately, `CellScope.lean:41–43` still gives the older remedy ("split the perspective, or supply an interval of suppliers"), which no longer matches the book's post-r4 sentence. The code behaves as the corrected books say; only documentation text is affected.

**Proposed handling.** Align the docstrings with Book II's corrected wording and regenerate the technical reference. Docstrings only; no proof changes. Because this touches locked Lean source, it is a successor-identity matter or a recorded erratum.

## C5 — OPERATIONS.md omits the fourth marker value (minor)

**Scope.** `BOOK/OPERATIONS.md:98` lists the marker as "listed, unlisted bearers, or cell blobs". It omits `unclassifiedAlong` and its guarantee (`askCellScoped_unclassifiedAlong`). I verified this directly.

## C2 — "its definitional laws" is narrower than the code (minor; r4's own wording)

**Scope.** `BOOK/BookII.md:270` and `:850–851`. The marker reads the keys of *every* definitional law of the input, including laws that neither the question nor a constraint calls (`relevantKeys`, `lawKeys I.laws`). Probe `r5_uncalled_law.lean` compiles with all guards passing. The error runs in the conservative direction: it over-marks and never falsely certifies.

**Proposed wording:** "a perspective that the question, the constraints or the definitional laws read".

## D1 — Detached record

`DETACHED/VERIFICATION/critics/README.md` (N return) says the post-r4 edits "are the critic's own wording or narrower". For the Book II §3.3 remedy hunk this is not so (C1). This file is detached review material, not native.

## Nits (no claim changes)

Book I line 1456 says `ans_of_ans_bot` is a second proof of `bot_ans` "by extremal decision". The two statements are identical, as the compiled `rfl` probe `r5_bot_ans_same_type.lean` shows. But the proof goes through the homomorphism from the bottom (`botHom`, `sentence_of_posEx`) and does not invoke `extremal_decision` itself. The five r4 nits were left as they were; the critic judges that none changes a claim.
