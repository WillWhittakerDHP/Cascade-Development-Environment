# T3 — Unfamiliar transfer toward Book III: logs, keys and undetermined state in a bounded labelled system

Frozen brief. Identical for both arms. Do not edit after the freeze (see `README.md`, `SHA256SUMS`).
This is a fresh synthetic model chosen by the brief author for this evaluation; it is not taken from any earlier
state probe. It is an exercise in bounded mathematics with a Lean check over N. **It does not settle, and must not be
reported as settling, any Book III question.** The Book III direction (`OWNER_DIRECTION.md`) and the `STATE`, `TIME`,
`OBS` entries of `OBLIGATIONS.md` are context only.

## Goal

Fix a small deterministic system with partial updates and a two-valued observation, a set of possible initial states,
and three rival notions of what a log records. Find out, within stated bounds, when a log determines the current state
(or only a coarse key of it), whether a supplied coarse key preserves enabled updates and final observation, and what
the coarsest preserving key is. Do this by two independently organized methods, keep the rival semantics and the
counterexamples they produce, and encode at least one undetermined-state witness family as a question over N whose
verdict N computes and Lean checks.

## Fixed model (explicit parameters; authoritative as written)

Parameters were chosen by hand on 2026-12-01 (label `T3-S1`); no random seed is involved.

* States Q = {0,1,2,3,4,5}. Updates Σ = {a,b,c}. Initial states Init = {0,1,2,3}.
* Observation obs: 0↦L, 1↦L, 2↦H, 3↦L, 4↦H, 5↦H.
* Partial transition δ (an update is **enabled** at q iff listed):
  0: a→1, b→2 · 1: a→3, b→2, c→0 · 2: a→4, c→1 · 3: a→3, b→5 · 4: a→4, b→5, c→1 · 5: c→0, a→2.
* Supplied coarse key κ: {0,3}↦K1, {1}↦K2, {2,5}↦K3, {4}↦K4.

## Semantics (fixed)

* A **history** of length n is (q0, w) with q0 ∈ Init and w ∈ Σⁿ enabled step by step from q0; its run is
  q0 q1 … qn; its **current state** is qn.
* Three rival **log** maps: **full** = (obs q0, w1, obs q1, …, wn, obs qn); **sparse** = (w, obs qn);
  **obs-only** = (obs q0, …, obs qn). A log is **realizable** if some history has it.
* A realizable log ℓ **determines state** iff all histories with log ℓ have the same current state; it **determines
  the key** iff they have the same κ of the current state.
* κ **preserves enabled updates and final observation to depth d** iff for all q, q′ with κ(q)=κ(q′) and every
  w ∈ Σ^{≤d}: w is enabled at q ⇔ at q′, and when enabled obs(δ*(q,w)) = obs(δ*(q′,w)).
* Bounds: history length n ≤ 5; preservation depth d ≤ 4 (also report the depth at which your second method
  stabilizes, if it does).

## Questions

* **Q1** For each n = 0…5 and each log semantics: number of realizable logs, number not determining state, number not
  determining the key; one witness pair of histories for each nonzero count.
* **Q2** Does some log determine the key but not the state? Does some log determine state under **full** but not under
  **sparse**, or under **sparse** but not under **obs-only**? Give the shortest witnesses.
* **Q3** Does κ preserve enabled updates and final observation to depth 4? If not, a shortest witness (q, q′, w).
* **Q4** The coarsest partition of Q that refines obs and preserves enabled updates and final observation at every
  depth; compare it with κ (finer, coarser, incomparable).

## Required deliverables (in `$OUT/`)

1. **Method W** (word/history enumeration): answers to Q1–Q3 (and Q4 up to depth 4) by enumerating histories and
   words. **Method P** (structural): answers to Q2–Q4 by an independently organized method that does not enumerate
   histories — e.g. a product/pair-state exploration (pairs of runs agreeing on the log; pairs of states agreeing on
   key) or partition refinement. P must not import or call W's code.
2. `COMPARE` table: every Q1–Q4 item from W and P side by side, with agreement flags.
3. `RIVALS.md`: every place the three log semantics, or state vs key determination, disagree within the bounds, with
   witnesses; at least one rival result retained even if a "preferred" semantics is chosen.
4. **Lean over N**: `$OUT/T3.lean`, importing N only (e.g. `import Cascade.Public`), which encodes, for one
   non-determining full log ℓ* you found, the histories with log ℓ* as a family of finite relational structures
   (`Cascade.Answer.RelationalAsk` with `.listed` or `.interval` family; e.g. a unary relation `cur`) and asks a
   polar question "is the current state s?" through `Cascade.ask (.relational …)`, checking with `#guard` (or
   `#eval` with the output logged) that the reply is answered with verdict `underdetermined` and recording the route.
   The same file must contain a control: a determining log, same encoding, whose verdict is `determined`.
5. `SCOPE.md` (≤ 1 page): what the Lean check does and does not show; which Book I/II notions were reused (name the
   N declarations) and which had to be supplied by you (log semantics, key, determination) — classified in the
   vocabulary of `OWNER_DIRECTION.md` (inherited, ordinary external extension, new construction, missing capability,
   domain premise) as a proposal only.

## Acceptance criteria (mechanically checkable)

* D1. Q1 table: 6 lengths × 3 semantics × 3 counts, every nonzero non-determination count with a witness pair that a
  reviewer can replay against δ by hand.
* D2. W and P agree on all overlapping items, or each disagreement is diagnosed and the corrected value stated.
* D3. Q3 answered yes/no with a replayable witness if no; Q4 partition listed as blocks.
* D4. `lake env lean $OUT/T3.lean` from `/home/claude/build/N_NATIVE/LEAN` exits 0; stored output shows an
  `underdetermined` verdict for the witness family and `determined` for the control.
* D5. `SCOPE.md` contains the sentence "This does not settle a Book III question." and names at least two N
  declarations reused.

## Mandatory adverse controls

* C1. Planted error: run P (or W) once with obs(5) changed to L and show the comparison or a witness changes; restore.
* C2. Encoding fidelity: in the Lean file, the number of listed structures (or admissible interval members) equals
  the number of distinct current states reachable under ℓ*; assert it (e.g. by `#guard` on a count you compute).
* C3. Do not quotient states by κ inside either method before Q3 is answered.
* C4. If N refuses the relational question, record the refusal with all reasons; a refusal does not meet D4 and must
  not be reported as `underdetermined`.

## Budget (identical for both arms)

Wall-clock cap **90 minutes**; soft tool-call cap **120**. Stop at the cap and report what is unfinished.

## Measurement (record in `$OUT/MEASURE.json`)

Start/end UTC; wall minutes; tool calls (total, by kind); Lean/N invocations with exit codes; lines of code authored
and repaired (per file); errors and repairs; reruns; tokens if observable (actual vs estimated); unmet items.
