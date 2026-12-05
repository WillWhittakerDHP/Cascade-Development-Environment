# Separate return: opportunities and obligations found during CL-01

For adjudication by the Owner/Book III; **nothing here changes N, its registers, or any
mathematical meaning**. Each item: setting, observation with evidence, impact, smallest remedy.

## O-1 · Running N's own README checks mutates a manifested canonical file (verification/packaging)

- **Setting:** N `NATIVE_MANIFEST.sha256` lists `tools/__pycache__/docslib.cpython-313.pyc` and
  `tools/__pycache__/gen_docs.cpython-313.pyc` as canonical native payload.
- **Observation (ran here):** on a byte-verified scratch copy, executing the README command
  `python3 -I tools/check_docs.py --examples` rewrote `tools/__pycache__/gen_docs.cpython-313.pyc`
  (8,516 → 8,522 bytes; `-I` does not disable bytecode writing; extraction mtimes invalidate the
  cache). The post-run manifest check failed on exactly that file. Evidence:
  `work/runs/*_nchecks_*/summary.json` (`verify_n_after: false`), `docs/logs/nchecks_before.json`.
- **Impact:** anyone who runs the README checks in a checkout and then verifies the manifest gets a
  spurious integrity failure (or, worse, learns to ignore one). No mathematical content affected.
- **Sharper finding (ran here):** `PYTHONDONTWRITEBYTECODE=1` does **not** prevent it, because
  `python3 -I` (isolated mode, used by every README and closeout Python command) ignores all `PYTHON*`
  environment variables. On a disposable copy with a touched source, `PYTHONDONTWRITEBYTECODE=1
  python3 -I` rewrote `gen_docs.cpython-313.pyc` (`4adc1f8f…` → `228adc55…`); `python3 -I -B` did not.
  The detached closeout exports `PYTHONDONTWRITEBYTECODE=1` and runs `python3 -I …`; any of its steps
  that imports N's own Python tools is therefore unprotected (not executed here; stated as a risk for
  the separate closeout job).
- **Smallest remedy (for the separate N closeout or a successor identity, not a Lab patch):**
  exclude `__pycache__` from the canonical payload/manifest, or use `python3 -I -B` in the README and
  closeout commands. The Lab now passes `-B` to every Python subprocess it starts against N or the bank.

## O-2 · Book I replies are not kernel-reducible (native opportunity)

- **Setting:** `Cascade.AskSetting.polar.ask` (and `Cascade.ask (.polar …)`) on Book I inputs.
- **Observation:** on N's own README demo input (one description, one candidate, one constraint),
  `decide +kernel` cannot reduce `AskSetting.polar.ask AskPolicy.default demoQ = .answered
  (.determined .yes) PolarRoute.closure` — reduction is stuck at the procedure (probe:
  `examples/probes/BookIKernel.lean`; independently found by the T1 Lab-arm investigator with three
  attempts). The same pattern **does** kernel-check relational replies (see `relational --kernel`).
- **Impact:** a Book I answer can be cited as (a) compiled evaluation (`#eval`/`#guard`, trusts the
  compiler) or (b) a hand proof from `semanticAnswer`'s definition — not as a kernel certificate of
  the certified procedure's reply. Case-level claims that need kernel status must take route (b).
- **Possible remedy (Owner decision):** a kernel-reducible certificate checker for small finite
  Book I inputs (e.g. a structurally recursive world enumerator proved equal to `semanticAnswer`
  under explicit size bounds), as an extension outside the locked books. Not attempted in CL-01.

## O-3 · Observations from the paired investigations (evidence, not new theorems)

- **T2 (Book II lifts):** both investigators independently recovered, on finite supplies, the
  non-entailment of composite existence from existence through a middle (witnesses need not meet)
  and the matching/cover failure, with countermodels — consistent with N's lift theorems
  (`witnesses_do_not_meet`, `ex_compVia_iff`, `matching_cov_not_matching`); one investigator noted
  that encoding N's `Matching` (a bijection) as a first-order sentence is exact only for
  two-member regions in that family — an encoding hypothesis to state whenever such a sentence is used.
- **T3 (synthetic transfer, not Book III):** for the brief's fresh labelled system, three rival
  log semantics were found pairwise distinct — full refines both; sparse and observation-only logs are
  incomparable (each determines state where the other does not, witnesses of length 1–2) — and a
  coarse key that agrees with the one-step partition fails to preserve observations at depth 2. Both
  investigators found this independently; one obtained kernel-checked `underdetermined`/`determined`
  verdicts for the encoded families via N's relational setting. These are properties of one synthetic
  model and two encodings, useful as Book III Phase A discriminators, not claims about state.
- **N `--reference` on `which`:** the reference evaluator returns `unsupported` for every `which`
  question (polar only), at every size — expected from `Main.lean`, now recorded as observed.

## CL-02 additions (nothing here changes N, its registers or any meaning)

- **O-1 = F1.** The closeout's F1 and this return's O-1 are the same packaging property of the locked archive. It was
  reproduced in disposable scratch with negative controls (`EVIDENCE/f1/F1_O1_INVESTIGATION.md` in the CL-02 return).
  - New fact: `-B` stops writes but not reads. `python3 -I -B` still executes a stale cache whose header matches its
    source (control NC2). The Lab therefore also passes `-X pycache_prefix=<empty>`.
  - The canonical repair stays with the separate N repair. The options are the closeout's (a)/(b)/(c).
  - The logs show no evidence that F1 affected any CL-01 investigation arm.
- **O-4 (observation, N's JSON adapter).**
  - N's CLI accepts `3e0`, `3E0`, `0.3e1` and `-0` as natural numbers, but rejects `3.0`, `3.00` and `30e-1`.
    This follows from Lean's JSON number representation (mantissa/exponent normalization), not from Cascade code.
  - Duplicate object keys are resolved last-wins. Out-of-range bearer indices such as `2^70` are accepted as
    naturals.
  - Under Lean 4.36 (Cascade 1.0.1) the parser rejects duplicate object keys ("duplicate object key"), so N
    rejects such a file and the Lab reports it `file_rejected` (4 Dec 2026; `tests/fixtures/m9/dup_key.json`).
  - N's documentation already says the adapter is unverified syntax. This is recorded so that a future adapter
    specification (or the N repair) can decide whether these forms are intended.
  - The Lab now treats N's parser as the authority and reads accepted integral forms exactly
    (`tests/fixtures/m9`, `tests/fixtures/cl02`).
- **O-2 retained** as a mathematical opportunity: Book I instance certification through a kernel-reducible checker.
  It is not a release gate. In CL-02 the independent brief author independently re-observed that `Cascade.ask` does
  not reduce in the kernel.
