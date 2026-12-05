# LIB-P01 · Return: partition refinement, bisimilarity, and Book I agreement

**Lead:** Claude (`LIB-P01 lead`) · **Foundation:** Cascade 1.0.0 (N-r2), build `1.0.0+lean4.35.0` · **Branch:** `lab/lib-p01` · **Pinned revision of every record:** `bc46ebb4805b01c5e513151583722f69e1c52425`

Everything below is provisional under [conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution). The theorems are proved, meaning elaborated by `lean_check` with no `sorryAx` and only `propext`, `Classical.choice` and `Quot.sound`. The readings of what they mean for Cascade are argued.

## What became clear

**1. The folklore is true at full generality, provided "coarsest stable refinement" means the fixed point and not the algorithm.** Fix any labelled transition system on any state type, and an initial partition `p` by observation. Then bisimilarity relative to `p` is exactly the coarsest stable refinement of `p` (`bisimilar_iff_csr`). This needs no finiteness and no image-finiteness. Both are the same greatest fixed point. For an equivalence relation, Paige–Tarjan's block-stability condition *is* the back-and-forth condition (`stable_iff_isBisim`). The supremum of stable partitions is stable because the equivalence closure of a bisimulation is a bisimulation.

**2. Where generality actually bites is in getting there by splitting.**

| setting | naive splitting from `p` | Lean |
|---|---|---|
| any system | never drops below bisimilarity; if it stops changing, it has reached it | `csr_le_approx`, `approx_fixed_eq_csr` |
| finite state space (labels arbitrary) | stops after finitely many rounds | `exists_approx_eq_csr` |
| image-finite (finitely many `a`-successors per state), any state space | the intersection of the ω iterates is bisimilarity | `omegaApprox_eq_csr` |
| infinitely branching | can fail at ω: two states stay together at every finite stage and are not bisimilar | `Counter.omegaApprox_ne_csr` |

The counterexample is the textbook one. `s` steps to chains of every finite length; `t` steps to the same chains and also to an infinite loop. The library's held texts don't state the image-finite or the counterexample results, according to the librarian's report, so these are our own development, not renderings. Paige–Tarjan was **not consulted**. The `O(m log n)` algorithm is not formalized, only the semantics of naive splitting. Nothing so far needed the paper.

**3. Book I already has both halves of stability; what it lacks is the construction.**

- *Deterministic change.* Book I's `Cascade.Agreement.Respects` is exactly Paige–Tarjan stability of the agreement partition (`stable_iff_respects`). Bisimilarity relative to an output is agreement on the **generated** question language, one observation per word: "what would the output be after `w`?" (`csr_iff_agree_generated`). Its joint view is the behaviour map into the final automaton (`view_generated`, `Det.beh_unique`). It is the coarsest language that answers the output and that every operation respects (`generated_coarsest`).
- *Relational change.* This half was found by the independent critic, who corrected me. I had written that Book I has no notion of a non-deterministic change respecting agreement. It does: the back condition `Cascade.Relational.Back` of Book I §10.1 (bounded morphisms), read along the joint view, is stability label by label (`stable_iff_back`). For a functional step it reduces to `Respects` (`back_graph_iff_respects`). Hence: **two situations are bisimilar iff some view that refines the observation and satisfies Book I's back condition identifies them** (`csr_iff_back_view`).
- *The gap.* Book I states `Back` for an arbitrary map in Chapter 10 and never connects it to agreement. More importantly, Book I takes the question language **as supplied** (§6.2, "sameness is relative to a question language") and asks of a given operation whether it respects it. The refinement tradition **constructs** a language: the coarsest one closed under the dynamics. Book I's own §6.1 boundary ("sufficient now need not mean sufficient after an update") is the failure of stability. Book I has no construction that repairs it.

**4. The obstruction concerns generating bisimilarity, not expressing it.** Every equivalence is agreement on some one-question language (`bisimilar_is_agreement`), so Book I can *express* bisimilarity. What fails is reaching it with questions of bounded depth. Let S be the Book I question languages whose agreement contains the ω-intersection of the splitting iterates. S includes every language of finite-depth observations (`finiteDepth_omegaCoarse`); the critic widened the class from finite-depth. On the infinitely branching counterexample, no language in S has agreement equal to bisimilarity (`no_omegaCoarse_language`). The bound is sharp: for image-finite systems the depth language is in S and does reach it (`depth_agree_iff_bisimilar`). This matters for Cascade because infinite branching is not exotic there. Partial presentations with unboundedly many undeclared parts (Book I Ch. 13; Book II Chs. 7–8) are exactly where a supplier can offer unboundedly many successors.

**5. Questions as partitions.** Groenendijk–Stokhof's questions-as-partitions (CARD-0014) are what Cascade's agreement is: the kernel of a joint view. Stability and bisimilarity are defined only for partitions. Inquisitive semantics (CARD-0016, CARD-0017) shows that mention-some and conditional questions are not partitions. That doesn't break anything proved here. It does mean the comparison so far covers only Cascade's partition-shaped questions (OQ-0002).

## The independent challenge

- **Critic-1** (`LIB-P01 critic-1`, saw the claims and declarations but not my reasoning). C1, the companion results: STANDS. C2, the deterministic correspondence: STANDS, with two wording notes: "coarsest" holds up to agreement, and Book I's factorization form needs `Nonempty O`. C3, the obstruction: STANDS-NARROWED, because the class was narrower than the proof needs. C4, my interpretation: REFRAMED, because I missed `Cascade.Relational.Back`. C3 and C4 are now repaired in the registered bridges, with credit in the docstrings. Its probe file is unpublished in lab workspace `critic-lib-p01`.
- **Critic-2** (`LIB-P01 critic-2`, fidelity review of FRM-0001). Verdict: **faithful-with-noted-deviations** for CARD-0003, 0004, 0005, 0008, 0009 and 0015 at `bc46ebb`. No declaration says something different from a card it renders. It caught one overclaim: CARD-0003's span-bisimulation theorem was listed as a reproved headline, but the Lean takes the back-and-forth clauses as the *definition*. It also listed partial coverage (U1–U6). I removed CARD-0003 from the headlines and added U1–U6 to the deviations. CARD-0002 (general coalgebraic bisimulation) is out of the review's scope because nothing formalizes it. Probes are in workspace `critic2-frm0001`.
- **Blind case-bank examination** (`LIB-P01 banker-1`, seal `seal-31fc2dcf5159f262`, draw `lib-p01-banker1-draw1`, 3 families, label *exploratory*). This tested my *interpretive* claim: record-described changes generally fail to respect agreement on the initially askable questions, and the adequate vocabulary is their closure. Tally: **2 agree, 1 challenge.** CP05-E5-016 (mulled window leak) and CP04-L1-016 (swale pooling) agree. CP03-C5-025 (chimney liner) challenges: there the reader needed *more vocabulary with no change at all*, an unseen present feature, and the one described change (moving up the flue) is stipulated to respect agreement. The banker's sharpest point is that "accepting evidence" must be kept apart from "a change of situation". Otherwise every record with an unknown confirms the claim trivially. I take that as correct, and it reshapes the next question.

## Records registered (CascadeLibrary)

| record | what |
|---|---|
| CARD-0002 – CARD-0017 | extraction cards: Rutten (SRC-0005, -0006), Jacobs (SRC-0010), Groenendijk–Stokhof (SRC-0020, free copy), Paige–Tarjan (SRC-0022, **standard statement, paper not consulted**), inquisitive semantics (SRC-0024, free copy) |
| FRM-0001 | companion formalization `COMMISSIONS/LIB-P01/CascadeCompanion/Refinement.lean` @ `bc46ebb`; review by critic-2 at that revision |
| BRG-0001 | correspondence: `bridge/CascadeBridge/AgreementStability.lean`; build event + assessment **survived** |
| BRG-0002 | obstruction (S, P explicit): `bridge/CascadeBridge/FiniteDepthObstruction.lean`; build event + assessment **survived** |
| OQ-0001 | the next question (below) |
| OQ-0002 | stability for non-partition (inquisitive) questions |

## Layout and builds

- `CascadeCompanion/` with `lakefile.toml` at `COMMISSIONS/LIB-P01/`: requires **Mathlib only**, pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`, the same rev as `CascadeRuntime/locks/N-r2.json`. It cannot import Cascade.
- `bridge/` with its own `lakefile.toml`: requires Cascade at tag `v1.0.0` (`04b282e…`, `NATIVE/LEAN`) and the companion by path. This is the only place both sides meet.
- All checks were run by the Lab's `lean_check` against the cached foundation. I did **not** run `lake build` on the two lakefiles themselves, so treat them as declared, not exercised.

## Deviations from the commission's procedure (please read)

1. **Commission ID.** The research-memory endpoints (`commission_status`, `participant_issue`, `handoff_post`, `return_file`) refuse `LIB-P01` because they accept only `B{n}-{A|B}{k}`. So there is no lab handoff, no issued participant IDs and no filed returns. Library, bank and workspace records carry `LIB-P01` and hand-issued participant IDs (`LIB-P01 lead`, `librarian-1`, `banker-1`, `critic-1`, `critic-2`). The archivist RECORD step was not run for the same reason. This file is the return.
2. **Specialist tools.** `.claude/agents/*.md` grant `mcp__cascade-lab__*`, but this session exposes the server as `mcp__Cascade_Lab__*`. So `cascade-*` subagents launched by type have no lab tools; the first librarian came back empty-handed. Each specialist was therefore run as a general agent instructed to read and follow its own `.claude/agents/<role>.md` and the return contract, with the tool names translated. Independence was kept: critics received claims and declarations, never my argument.
3. **Settlement.** Not proposed. The theorems are reviewed and challenged, but the case-bank evidence bears only on the interpretation, came out 2–1, and argues for reframing. The work is not ready for settlement or for Phase B.

## The next question worth asking (OQ-0001)

Book I has **two** notions of change, and this commission compared only one. Operations on *situations* (§6.2 `Respects`, §10.1 `Back`) are what bisimulation is about. Updates of *families* by evidence (§6.4: restriction, revision, fibre-uniform evidence, the retained image) are what the blind draw actually kept meeting.

The question: is the coarsest view that stays sufficient for a question under every admissible update the coarsest stable refinement of that question's partition for the family-level (determinized) system? And is fibre-uniform evidence (`Cascade.Sufficiency.Recognizes`) exactly the back condition for the evidence step?

If yes, Book I's two kinds of change are one stability notion at two levels, and the closure construction this commission found missing from Book I would serve both. If no, the separating example will say what an inquirer's update is that a system's transition is not. Either way, the chimney case belongs in it as a regression. There, the question language had to grow with no change at all.
