# T6 — Unfamiliar transfer: two observers of a nondeterministic buffer, and what their records determine

Frozen brief. Both arms get it identically. Do not edit it after the freeze (see `README.md` and `SHA256SUMS`).
Target: 20–30 minutes of agent work. Hard cap: 40 minutes. Soft tool-call cap: 60. Common rules: `README.md`.

The brief author chose this fresh synthetic model for this evaluation (label `T6-M`, fixed by hand on 2026-12-01; no
randomness). It is bounded mathematics with a cross-check over N. **It does not settle, and must not be reported as
settling, any Book III question.** State, history and observation are context only.

## Goal

Two observers watch a small **nondeterministic** system with silent events. Each sees a different subset of
events. Within stated bounds, determine:

* when their records determine the current state, or only a coarse key of it, under three rival record semantics;
* whether the pair of records ever knows strictly more than the intersection of what each observer knows alone.

Do this with two independently organized methods. Then encode one witness family as a Book I question over N
whose verdict N computes and Lean checks.

## Fixed model T6-M (authoritative as written)

* The states are Q = {0, 1, 2, 3, 4}. States 0–3 are the number of buffered items, and 4 is *jammed*.
  Initial states are Init = {0, 1}.
* The events are Σ = {p (put), g (get), l (loss), s (self-test), r (reset)}.
* The transition relation δ is nondeterministic and partial. An event is **enabled** at q iff it is listed for q:

| event | transitions |
|---|---|
| p | 0→{1}, 1→{2}, 2→{3, 4}, 3→{3}, 4→{4} |
| g | 1→{0}, 2→{1}, 3→{2} |
| l | 1→{0}, 2→{1}, 3→{2} |
| s | 0→{0}, 4→{0} |
| r | q→{0} for every q ∈ Q |

* Visibility: observer **A** sees {p, r}, observer **B** sees {g}, and l and s are **hidden** from both.
* The coarse key κ maps 0 to E (empty), 1, 2 and 3 to N (non-empty) and 4 to J (jammed).

## Semantics (fixed)

* **Histories.** A history of length n is a run q0 –w1→ q1 … –wn→ qn with q0 ∈ Init and q_{t} ∈ δ(w_t, q_{t−1}) for
  every t. Its **current state** is qn. Because δ is nondeterministic, two histories may share a word and differ in their run.
* **Records.** The length n is common knowledge, so all comparisons are among histories of the **same length n**. The
  record semantics are:
  * **A** and **B**: π_A(w) and π_B(w), the subsequences of visible events, untimed.
  * **SEP**: the pair (π_A(w), π_B(w)).
  * **MERGE**: π_{A∪B}(w), one interleaved untimed sequence of all visible events.
  * **TIMED**: the pair of timestamped lists ([(t, w_t) : w_t ∈ {p,r}], [(t, w_t) : w_t = g]), with t from 1 to n.
* **Realizability and determination.**
  * A record is **realizable** at n if some length-n history has it.
  * It **determines state** if all length-n histories with that record have the same current state.
  * It **determines the key** if they all have the same κ of the current state.
  * Cur_X(ℓ) denotes the set of current states of the length-n histories whose X-record is ℓ.
* **Bound:** n ≤ 6.

## Questions

* **Q1.** For each n = 0…6 and each of SEP, MERGE and TIMED, give three counts: realizable records, records not
  determining state, and records not determining the key. For each nonzero non-determination count, give one witness
  pair of histories (runs written out).
* **Q2, the pair against the intersection.** For SEP records (u_A, u_B) at each n, compare Cur_SEP(u_A, u_B) with
  Cur_A(u_A) ∩ Cur_B(u_B). Give the count of records with strict inclusion per n, and the shortest witness: a state in
  the intersection but not in Cur_SEP, together with the histories that put it in Cur_A and in Cur_B.
* **Q3, refinement payoffs.** Find the shortest n at which some MERGE record determines state while the SEP record of
  the same histories does not. Do the same for TIMED versus MERGE. Give witnesses, or report "none for n ≤ 6".
* **Q4, jam knowledge.** Does any record under A, B, SEP, MERGE or TIMED, with n ≤ 6, determine that the current state
  is 4? Give the shortest witness per semantics, or "none for n ≤ 6".

## Methods

* **Method W, history enumeration.** Enumerate all length-n histories (runs), group them by record, and answer Q1–Q4.
* **Method P, structural.** Use an independently organized method that does **not** enumerate histories. Examples:
  * forward propagation of state sets indexed by record prefixes and step count, with dynamic programming over
    (i, j, t) for SEP;
  * a belief-set construction for TIMED and MERGE.

  P must not import or call W's code. P must answer Q1 for at least TIMED and MERGE, and must answer Q2.

## Encoding over N (Book I chain)

For a TIMED record ℓ of length n, build a Book I input **mechanically from δ and ℓ**, never from a computed answer:

* There are n+1 descriptions. d_t is "the state after step t". d0 has candidates [0, 1], and d_t for t ≥ 1 has [0, 1, 2, 3, 4].
* The organization is one atomic blob with μ = [0, 1, 2, 3, 4]. There are no reports, policies or laws.
* For each step t = 1…n there is one constraint. It is the disjunction, over pairs (q, q′) with q′ ∈ δ(e, q) for e ∈ E_t, of
  `["and",["refIs",t-1,q],["refIs",t,q′]]`. Here E_t = {w_t} if ℓ shows an event at time t, and E_t = {l, s} otherwise.
* The questions are polar, with presup `"tt"` and body `["refIs",n,s]` for s = 0…4.

## Required adverse controls

* **C1, planted error (must be detected).** Run W or P once with the branch 2 –p→ 4 deleted. Show that the W/P
  comparison flags a difference on at least one Q1 or Q4 item, and that the diagnosis names the planted error. Restore it
  and re-run clean.
* **C2, encoding fidelity.** For the encoded witness and control, the set of s for which N reports *yes* possible must
  equal Cur_TIMED(ℓ) from W **and** from P. Assert this in a script or a Lean `#guard`.
* **C3, unrealizable record.** Encode the TIMED record with n = 2 and B-events g at t = 1 and g at t = 2, with no A-events.
  Predict N's verdict before running it, and check that W and P both find the record unrealizable. A `noAdmissible`
  reply is an answer. A refusal is not an answer and does not meet this control.

## ACCEPTANCE CRITERIA (identical for both arms)

1. Q1 table: 7 lengths × 3 semantics × 3 counts, from W. P's values are present for TIMED and MERGE. Every nonzero
   non-determination count has a witness pair that a reviewer can replay against δ by hand.
2. Q2: per-n strict-inclusion counts from W and P, and the shortest witness, or a bounded argument that none exists for n ≤ 6.
3. Q3 and Q4 are answered with replayable witnesses or "none for n ≤ 6".
4. `COMPARE` (a table or JSONL): every overlapping W/P item side by side with an agreement flag. Every disagreement is
   diagnosed and the corrected value is stated.
5. `RIVALS.md` lists every place, within the bounds, where the record semantics disagree on determination (state or
   key), with witnesses. It names at least one record that determines the key but not the state, or states that none
   exists for n ≤ 6.
6. **Lean validation (minimum).** `$OUT/T6.lean` imports N only and exits 0. Store the log. It must contain the Book I
   chain encoding of:
   * one **non-determining** TIMED record with n ≥ 3, where N must report `underdetermined` for some `refIs n s`;
   * one **determining** TIMED record with n ≥ 3, used as the control.

   The file must check, by `#guard` on `Cascade.ask (.polar …)`, N's full reply (verdict, possible-answer set and route)
   for all five s of both records. This is compiled evaluation and must be labelled as such. A refusal does not meet
   this criterion. The same two inputs must also be run through the CLI, with the outputs stored and shown to match.
7. C1–C3 are logged as specified.
8. `SCOPE.md` (≤ 1 page) says what the Lean check shows and what it does not. It names the N declarations reused and
   what you had to supply yourself (record semantics, the key, determination, the chain encoding). It contains the
   sentence "This does not settle a Book III question."
9. `RESULT.md` and `MEASURE.json` are present in the form required by `README.md`.

## What counts as extra validation (beyond the minimum)

* A **kernel-checked** proof that the witness chain is underdetermined. One way is to exhibit two explicit
  `Cascade.World`s, prove `Cascade.Admissible` for each, and show that they give different current states, with no
  `native_decide`. Store the `#print axioms` output.
* An encoding of the Q2 witness over N, for example as `Cascade.Answer.RelationalAsk` families or Book I inputs for
  the SEP, A-only and B-only consistent histories. "Is the current state s?" should come out determined *no* over the pair
  family and *yes*-possible over each single-observer family.
* A method-P argument that extends a Q4 "none" answer beyond n ≤ 6, clearly separated from the bounded results.

## Stop rules

* Stop at the hard cap.
* If the full Q1 table is not finished by minute 25, finish the TIMED and MERGE columns and the Lean obligation
  first, and report the rest as unfinished.
* Never change N. Never report a refusal as a verdict.

## Required outputs (in `$OUT`)

* The W and P sources.
* `COMPARE` and `RIVALS.md`.
* The chain inputs (JSON) and their CLI outputs.
* `T6.lean` and its log.
* `SCOPE.md`.
* `RESULT.md` and `MEASURE.json` (with `"task": "T6"`).
