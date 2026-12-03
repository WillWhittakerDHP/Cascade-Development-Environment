# B3-A10 — managing review and connected questions

**Reviewed December 2, 2026 (America/New_York); provisional research, not adoption.** A10 is a substantial, connected response to the [broad histories and records brief](README.md). Its strongest contributions are a general theory of retention relative to future operations, constructive two-component history joining, exact continuation transport, finite occupation-profile characterization and a repaired account of withdrawal with alternative justifications. The critic changed the construction, not merely its presentation. The original stage questions and much of PA-E now have consequential new mathematics.

The return also leaves important scope and interpretation errors. It has not established a complete timed history theory, a full ATMS implementation, epistemic warrant from recency, or a reconstruction of all relevant earlier-book interfaces. Its account explicitly says the cited theoretical sources were not reread during the investigation. The broad brief's request to learn bodies of theory through their prose and mathematics remains incompletely met, despite substantial internal mathematics and candid disclosure.

Following Will's [current direction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#live-questions-without-permanent-tracks), this review reconciles evidence into existing records. No successor commission, permanent history track, mathematical adoption or Phase B assembly follows.

## Source identity and verification

| Item | Exact source |
| --- | --- |
| Return | [PR #36](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/36), head 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b |
| Issued base | a55503a78af2507dab09d974972ab513afb0ce70, research/b3-a10-histories-revision |
| Account, critic and formal work | [Pinned histories directory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/166b6d6fe010d55a2608a99d45c5cd3b2bdd877b/COMMISSIONS/B3-A10/histories): twelve Lean files, README and CRITIC |
| Foundation | Exact [N-r2 receipt](../B3-A01/FOUNDATION_LOCK.md); source commit 1487703e509dd1acffe533448e7d486028aa15e1, archive SHA-256 4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4 |
| Connected managing reviews | [A07](../B3-A07/REVIEW.md) and [A08](../B3-A08/REVIEW.md), preserved independently of the earlier common handoff |

Independent [source-bound verification](review/SOURCE_BOUND_VERIFICATION.json) passed at the exact submitted head: all twelve selected modules were freshly elaborated, with 23 elaborations including repeated local dependencies. Every research elaboration and persisted-declaration axiom audit passed. Across the twelve distinct modules, 991 persisted declarations were audited; the reported axioms are only propext, Classical.choice and Quot.sound. The valid-warning control passed, while the false-proof, sorry and hidden-sorry controls were correctly rejected. The report states the diagnostic/audit scope, including its limit for explicitly suppressed anonymous examples.

The N-r2 archive identity, 372-file native manifest, toolchain and dependency pins were verified. Its existing foundation build was reused; this was not a fresh replay of foundation proofs or a rebuild of the historical preparation projects. The original return's [GitHub research check](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/47006837878) also passed. The additional small examples and fixed-point connection below are analytical review arguments, not newly claimed Lean results. Source reading, fresh elaboration, historical transfer and mathematical adoption remain distinct.

## 1. Retention: an observational state relative to operations

Revision.Fut supplies a genuine general result. Given a carrier S, deterministic total operations act, an observation obs, and an allowed operation class Ω, two members are equivalent when every finite sequence from Ω yields the same observation:

$$
s\sim_\Omega t \quad\Longleftrightarrow\quad
\forall w\in\Omega^*,\
\operatorname{obs}(\operatorname{run}(s,w))
=\operatorname{obs}(\operatorname{run}(t,w)).
$$

The empty sequence preserves present observation. Prefixing an allowed operation preserves future equivalence. Conversely, every relation preserving observation and the operations lies within Fut. Thus it is the coarsest operation-stable observational equivalence. The exact summary theorem says a summary supports every future answer iff its equality classes lie within Fut; a nonempty answer type allows a decoder on unattained summary values.

There is a useful further fixed-point connection. For a relation R on S, define

$$
\Phi_\Omega(R)(s,t)
\quad\Longleftrightarrow\quad
\operatorname{obs}(s)=\operatorname{obs}(t)
\ \land\
\forall o\in\Omega,\ R(\operatorname{act}(s,o),\operatorname{act}(t,o)).
$$

Analytically, Fut is the greatest fixed point of this monotone operator. The returned fut_obs and fut_act give Fut ⊆ Φ(Fut); splitting a word into its empty or first-operation case gives the reverse inclusion. For any relation R ⊆ Φ(R), le_fut gives R ⊆ Fut, without assuming that R is an equivalence. This is a consequence of the returned definitions and lemmas, not an additional Lean theorem or a finite computation result.

The shared method connects to [A08's viability kernel](../B3-A08/REVIEW.md), while the objects and quantifiers differ. Viability retains conditions with some admissible continuation inside the retained set. Future equivalence relates states whose observations remain equal under every selected operation applied to both. Here operations are total and deterministic, with a fixed global allowed class; partial enabled operations, divergence and consumers of infinite histories need their own formulations.

This materially advances PA-D07(c) and Will's question about whether stages can help make state intelligible. Taking histories as S provides an observational state relative to their supplied future consumers. The theorem itself is about arbitrary S; it does not construct a physical interpretation, a finite quotient, an executable minimizer, a growth bound or a stochastic realization. The classical existence of a decoder is not a practical storage algorithm.

More permitted operations can require more distinctions. The withdrawal-profile theorem gives a useful concrete instance, but its equivalence concerns the original withdrawal-only model with fixed base, contents and dependence. The critic's law-revision example shows why contents that can be forgotten for that class may matter for a larger one. The repaired justification model and mixed operations need their own instantiation.

A useful further connection is that separate sufficiency for two operation classes need not imply sufficiency for their mixed sequences. Analytically, take starts s,t with observation 0. Let A move them to u,v, both still observed as 0, and leave u,v fixed. Let B leave s,t,u fixed but move v to z, observed as 1; leave every unmentioned state fixed. Repeated A alone and repeated B alone never distinguish s,t; A followed by B does. Therefore the inclusion

$$
\mathrm{Fut}_{A\cup B}\subseteq \mathrm{Fut}_A\cap\mathrm{Fut}_B
$$

can be strict. The general Fut theorem already permits a combined operation alphabet. The substantive remaining work is to supply coherent admission, withdrawal, correction, objection, law-change and historical-query operations together.

## 2. Different future comparisons: a proved refinement diagram

Ladder proves real distinctions among possible continuation words, possible eventual blocking in a context, failures consisting of a word plus refused events, and equality under a key satisfying simulation. Trace equivalence and the selected blocking equivalence are incomparable. Failures determine both; equal keys under KeySim determine failures.

The return's replacement of “ladder” by “lattice” is directionally useful but still too strong if it asserts a lattice of these named comparisons. The code proves implications and incomparability, not that failures are their least common refinement or that the displayed collection is closed under meet and join. All equivalence relations have a surrounding lattice; this does not give the named subset the unproved universal properties.

Blocking here is a particular finite, existential consumer: an environment still offers something, while the joint system can reach a point at which nothing offered can proceed. It does not retain which word led to the block. The failures comparison retains that extra information. Hidden transitions, divergence, fairness, guaranteed success and a full process-testing semantics are not transferred.

The continuation-key theorem is especially strong. Local step simulation exactly characterizes untimed continuation-and-ending-key transport. Ladder then identifies the resulting relation with N-r2 right saturation and directly invokes Relational.me_of_rightSat. This is actual reuse of Book I mathematics. KeySimOn restores a step-closed scope such as reachable presents; the code proves scoped sufficiency, not a new scoped converse. Unreachable alternatives should not silently become obligations of a claim scoped to a subject's reachable histories.

## 3. Joining histories: positive construction, shared witnesses and global compatibility

Joint.exists_merge_iff constructs a merged word for two component words exactly when their projections onto shared events agree in order. Joint.run_sync_iff relates joint runs to the component projections; joinable_iff uses their endpoints. This is meaningful positive composition mathematics. Under nondeterminism it asserts existence with the specified words and endpoints, not preservation of a separately chosen sequence of intermediate presents.

A literal identification with Hoare's CSP trace law needs an additional alphabet condition. A10's sync allows a label outside both component alphabets as an inert joint step. Hoare's [CSP §2.3.3, L1](https://www.cs.ox.ac.uk/ucs/hoarebook.pdf), printed p.53, restricts the joint word to the union of the alphabets. Restrict the ambient words accordingly, or describe A10 as permitting extra inert events. The two-word merge criterion remains sound.

The result does not settle the many-component question. Three words can agree on every pairwise shared projection while admitting no common word:

| Component alphabet | Required word |
| --- | --- |
| {a,b} | ab |
| {b,c} | bc |
| {c,a} | ca |

Each pair shares one occurrence and agrees on it. A common word would require a before b before c before a. This analytical extension connects PA-B03 to the transferred Accounts result that pairwise coherence need not imply joint coherence. Global compatibility, repeated-occurrence alignment, timed coupling and partial-order histories remain substantive work. A supplied independence relation can also identify some word orders that the present carrier distinguishes.

Records develops the complementary witness problem: one assignment satisfying all clauses is stronger than independently existentially projecting each clause. Disjoint names are a sufficient condition for joining those projections safely. The README and file docstring incorrectly call this an exact condition; sat_append_of_disjoint proves only sufficiency. Repeating the same satisfiable clause gives overlapping names and still permits exact joining. The broader question is compatible witness amalgamation over the overlap.

globalIds_iff_difunctional is a genuine representation theorem: a bipartite relation is exactly equality of two global-ID maps iff it is difunctional. The maps need not be injective within each source. SatAligned, however, asserts only the equalities on listed edges; a missing edge does not assert inequality. A sparse non-difunctional list of positive identifications may consistently imply additional equalities. The theorem does not demand that every usable list of assertions arrive closed, nor does it turn uncertain alternatives into simultaneous equality requirements. This connects directly to A07's supplied identification and transport questions.

## 4. Return, irreversibility, missing stretches and unknown beginnings

Runs answers the original stage proposal through connected constructions. A return of the complete present forces periodic repetition under one autonomous stationary update function. Conditional determinism with a changing future input sequence is insufficient; the relevant input or protocol phase would also have to match. Return of an observed class is weaker still.

A monotone potential is constant on a returning segment; a strictly increasing one prevents return of the complete present while another coordinate can cycle. This keeps deterioration and an on/off distinction together without deriving either interpretation from the bare transition system.

The excursion criterion is useful for missing stretches: between observed endpoints x,z, a condition holds throughout every compatible stretch precisely when no condition-violating intermediate is reachable from x and can reach z. A global invariant is sufficient, not necessary. Specifying elapsed step count would change the problem to bounded reachability; real-time durations require further structure.

Unknown beginnings are handled by post-images. A reset can settle the present while leaving the beginning open. A known deterministic toggle with an unknown number of unrecorded occurrences can leave the present open again. The finite-cardinality theorem concerns the number of possible full presents under a total deterministic law and a fully specified word. It does not imply subset inclusion or that every selected answer field shrinks: two initially indistinguishable states can deterministically move to states separated by the selected question.

## 5. Clock and duration records: exact characterizations at explicit scope

Clocks.settled_iff_invariant characterizes global recoverability from all possible readings, with unconstrained true-time assignments and one common admissible regrading. Identity membership suffices for the converse; closure of the regrading class is not needed. The supplied examples separate unknown origin, unknown constant positive rate and order-only regrading.

The affine example is not arbitrary time-varying clock drift. The duration ratio uses total division; a physical ratio interpretation needs the relevant nonzero interval or presupposition. A particular reading, or a law restricting the possible histories, may settle a question that is not globally recoverable. Independently calibrated clocks and partial calibration remain open.

The strict cross-clock question has an asymmetric boundary. For d = second reading minus first reading and nonnegative error bound ε, the proved model gives:

| Reading difference | Field for “first before second” |
| --- | --- |
| d > ε | {true} |
| d ≤ −ε | {false} |
| −ε < d ≤ ε | {true,false} |

“Outside the band” needs this endpoint qualification.

The original PA-C05 discriminator distinguishes missing calendar meaning from uncertainty about calibration. A10 already supplies a true-time domain and an interpreted date question, then varies calibration. It does not discharge the case where no calendar interpretation has been supplied at all. Connect this with A07's ordinary-question versus diagnostic-status distinction.

Temporal.settled_by_durations_iff is a strong converse theorem: on unrestricted fixed-length finite windows, a question factors through the full occupation profile iff it is invariant under every permutation of occasions. Equal profiles yield a permutation by gluing equal-cardinality fibres. Counting occasions becomes elapsed duration only under an equal-weight interpretation. The theorem is not a transfer of all real-time duration, averaging or rate mathematics.

At-time values, episodes and joint occupancy can be lost. For example, four equal slots A,B,A,B and A,A,B,B spend the same total in each condition and end alike, but have two versus one B-episode. Additional laws can matter: a known sorted/monotone history can be reconstructed from its profile. Retain the global obstruction without claiming that duration data can never help recover arrangement.

The original PA-C07 severity discriminator itself needs correction. Earlier {1,3} and later {2,4}, with nondecrease imposed, leave only (1,2), (1,4), (3,4): strict worsening is then determined. Using later {2,3,4} retains (3,3), which makes the intended “nondecrease determined, strict worsening open” comparison work. This review corrects that live discriminator while preserving its source provenance.

## 6. Silence, deadlines and corroboration require an observation account

The deadline theorem concerns one possible response after a trigger at zero, an in-time test t < d, and exact detection at all times t < c. In that model, silence determines failure exactly when d ≤ c. With c < d both response answers survive.

There is no present-time coordinate separating “deadline still pending” from “deadline passed but unwatched”; the repaired README acknowledges this. No normative duty or response-capacity law is derived. “Called for” and the observation account remain supply.

Records.silence_settles_iff similarly quantifies over unrestricted event sets and exact detection on a supplied covered region. Necessity uses the freedom to insert an event at an uncovered point. A law can independently rule out such an event, so coverage is not universally necessary across all richer model families. The arbitrary-misses construction permits an empty report in every history; it does not show that all imperfect detectors are useless. Bounded misses, compulsory detections and probabilistic observation are genuine alternatives.

The critic usefully separates three supplies: occurrence alignment, provenance of the observation process, and a reliability/fault policy. Coverage must also be attributed to the relevant source in a specified naming scheme. Under an at-most-one-fault policy, two distinct reporting processes can settle a fact when a report and its copy cannot. This is a logical fault-policy result, not a theorem of probabilistic independence.

## 7. Withdrawal and objection: a substantial repair, with derivation still supplied

The original dependence filter cannot represent alternative support: a conclusion supported by A or B must survive either withdrawal alone and fail when both are removed. The critic proves that no relation of the original form can give this behavior. Its destructive update also fails to restore dependents on re-admission and disagrees with the first objection semantics.

The repair separates persistent justifications from the asserted environment. A node is active when asserted or when one justification has all antecedents active. The alternative-support example, copy example, commuting environment edits and restoration result now fit together. Re-admission restores the previous environment when the same formerly asserted token is restored and contents/justifications remain fixed; this is not a theorem about arbitrary changed-content admission.

The repaired exclusion theorem directly reuses N-r2 supports, under a finite catalogue of currently derivable nodes. An exclusion survives exactly when one of its supports remains derivable. Determination additionally needs nonempty surviving possibilities; an inconsistent family can exclude everything.

“ATMS-style justification closure” is the accurate comparison. No minimal consistent labels, nogood construction or label-update algorithm are implemented. Arbitrary antecedent sets are allowed. The proof that some surviving sub-environment derives a node may use the entire surviving environment; it does not construct a minimal label. De Kleer's [An Assumption-based TMS, §4.3 and §4.7](https://www.dekleer.org/Publications/An%20Assumption-Based%20TMS.pdf) specifies additional label properties and algorithms.

Nor does JInquiry require the contents of antecedents to logically imply the consequent's content. In the alternative-support example, the source nodes' world predicates are tautological while the derived node constrains the world. The justification is additional substantive supply. Inductive activation under supplied rules should not be mistaken for independently established validity or warrant.

The objection repair consistently edits the environment under a declared policy and propagates through justification. It does not implement all of Dung's argumentation semantics, all four original objection targets, affirmative contrary evidence or objections to objectors.

## 8. Correction and the two time axes

The first correction counterexample retained a stale inference after changing its premise. The critic's re-derivation policy removes that difference in the example. Reference copies and snapshots genuinely give different results under their supplied policies. This is a productive policy comparison, not a universal inequality between correction and withdraw-then-admit.

Calling the example AGM's Levi identity is inaccurate. In [Alchourrón, Gärdenfors and Makinson (1985), p.511 and §2](https://www.cs.huji.ac.il/w~lehmann/nonmon/AGM_JSL.pdf), revision by x contracts the negation of x and then expands by x, with logical closure. A10 gives one token-level family equality and no corresponding AGM operator or postulate transfer. Logical contraction is available in AGM; a bare belief-set representation lacks the token/provenance distinctions needed for selected source-sensitive withdrawal.

Bitemporal supplies an important separation:

| Question | Indices needed |
| --- | --- |
| What did the account say then about an earlier occasion? | Earlier inquiry stage and valid time |
| What does the revised account now say about that occasion? | Current inquiry stage and the same valid time |
| Does the account describe different conditions at two occasions? | Two valid times, under a specified inquiry stage |

The worked logs correctly distinguish different values at different valid times from conflicting entries about the same valid time. They also keep an unrelated coordinate settled through the example correction. But conflict plus a recency policy gives a revised accepted answer; the newer entry can be mistaken. “We were wrong” needs a substantive reliability or justification account before becoming an epistemic conclusion.

There is also a concrete ordering premise missing from the general interface. current takes the last eligible entry in list order, not the entry with greatest admission-stage number. The examples are ordered. An unsorted log [false at stage 3, true at stage 1] about the same valid time returns true at stage 3. Require an admission-ordered log, or implement greatest-stage selection with a tie policy, before stating a general latest-admission guarantee.

The “unrelated answer preserved” theorem is a two-coordinate example over an unconstrained product of Boolean histories. A temporal law coupling those coordinates could propagate a correction or create inconsistency. It is not a general locality theorem.

The as-of prefix result uses fixed act and observation semantics. Recovering an old question under its old meaning, alongside today's changed interpretation of the same interval, remains open and meets A07 directly. Conjunctive admission at a fixed history carrier and question only shrinks fields; it can empty them. Physical advancement of a present family, reinterpretation and changing the time queried are different operations.

## 9. Earlier books and actual historical transfer

The proposed new Book I record incorrectly generalizes that premises are identified by content. Supply.famOf uses a predicate list, but N-r2 Support already takes arbitrary premise identities P with a separate interpretation P → M → Prop. Its Alternatives example explicitly distinguishes two premises with identical content. InputA.constraints is unsourced, while reference reports have source policies.

The worthwhile extension is a coherent interface for persistent justifications, derivation, editing and provenance-sensitive consumers. The new construction already uses Book I's token-parametric support machinery. Its placement, computational realization and relationship to existing supply traces remain open.

The historical transfers are real and scoped. Direct comparison confirms 17 theorem statements/proofs copied from Stages through readings_differ_under_replacement and all 26 from Accounts, with documented header/namespace adjustments. The excluded identity_not_from_position requires an untransferred historical dependency. “Byte for byte” applies to these bodies, not unchanged complete source files.

Transferred persistence still assumes forward link persistence on nonempty linearly ordered stages. A separating record language gives an injective profile relative to a chosen world family; injectivity does not validate that family's physical interpretation. Material-overlap criteria remain supplied. Historical real-time histories, replay formation from shared member laws and other untouched modules are not thereby transferred.

A10's repaired fixed-input formedAdm projection includes successor admissibility. For matching admission and step data it corresponds to A08's formedAt condition set. Its conservativity theorem requires continuation of every admitted configuration; A07's selected-field theorem can require only a continuing representative for every answer. The historical derivation from member laws and a shared assignment remains distinct from this generic interface.

## 10. Theory reading and the next connected question

The account explicitly relies on standing knowledge rather than rereading the cited literature. Focused primary checks in this review found useful connections and consequential misidentifications. In addition to CSP and Levi above, the statement that Lamport clocks preserve “exactly happened-before” is false. The [original paper, p.560](https://lamport.azurewebsites.net/pubs/time-clocks.pdf) proves that happened-before implies increasing logical-clock values and explicitly rejects the converse. A10's common real-clock regrading theorem remains valid; it is not Lamport's distributed-clock construction.

These checks do not substitute for the broad theoretical learning requested in the brief. Preserve the ambition to learn the theories' own questions, representations, algorithms and limitations. The return earns substantial internal mathematics and several successful uses of earlier Cascade results; full source-grounded connections remain available for further exploration.

The strongest shared question after A07, A08 and A10 is: **what information about a subject and our inquiry must survive mixed sequences of meaningful operations?** Present answer agreement, continuation, context interaction, intervention, withdrawal, changed meaning and historical recovery can require different distinctions. The results give both successful reductions and precise failures, while leaving physical interpretation and the choice of operations explicit.

Eighteen existing records receive the reviewed findings. The proposed separate retention record is consolidated into PA-D07; the proposed entry/dependence extension is retained through PA-E02/E07 with the corrected Book I diagnosis. No parent record is closed. The existing register remains the home for these questions, without another tracker or automatic successor.

