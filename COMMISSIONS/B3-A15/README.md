# B3-A15 — Recurrence, stages and abstraction in organized state

Book III · Phase A · Cross-book state and organization · Continuing A08–A13

[Repository README](../../README.md) · [Phase A advice](../../GUIDANCE/PHASE_A.md)

## The open question

**Relative to what mathematical representation can a bearer’s history be called cyclic, and under what conditions does recurrence survive composition, projection and abstraction?**

In our earlier discussion of stages, we considered repeatedly operating things, irreversible progressions, missing beginnings and intermediate observations, and processes combining recurrence with deterioration. We wondered whether understanding stages and their operations could help determine the meaning of state itself, rather than requiring that state be completely understood first. The question is not simply whether a given transition graph has a cycle; it concerns what is being attributed, what is observed, and what the available observations and laws warrant about histories of an organized bearer.

A machine might alternate between on and off while accumulated wear increases strictly. Its operating condition returns, its full condition does not, and a representation retaining only operation conceals that difference. Two observations of the same condition could witness persistence, an unobserved departure and return, or two quite different underlying conditions with the same observable reading. Conversely a reset can identify a present condition without identifying its beginning. These examples expose the distinctions we want to understand, not a prescribed class of machines.

## Mathematical tensions

A10 provides a foothold in recurrence of a full present under autonomous stationary deterministic evolution, and the insufficiency of recurrence in a projected observation. How should we distinguish a repeated condition, recurrence of a complete state, periodicity of a history, periodicity of a transition word, a cycle of a relation, and equivalence of future observable behavior? What changes when evolution is nondeterministic, externally controlled, time dependent, partly supplied, or only partially observed? A finite return witness and an assertion about indefinitely repeated behavior are different things.

There is a useful elementary comparison: two independently and synchronously evolving coordinates on periodic orbits with least periods m and n have a joint least period lcm(m,n). A strictly increasing coordinate precludes recurrence of the joint state. What is retained when components are coupled, their histories must share witnesses, their time or event indices differ, or the organization itself changes? How do local conditions combine into whole conditions, and when can a property of the whole be transported to the parts or conversely? The existing criterion for joining component histories is relevant but may not settle the recurrence question.

Book II's excursions and interface summaries suggest another route. Equal endpoint observations need not distinguish persistence from excursions. Which information would let a summary support questions about the existence, necessity or exclusion of an excursion, its intermediate conditions or its repetition? A projected transition relation can introduce spurious paths through incompatible hidden witnesses. A summary exact for one question or one composition may lose distinctions needed by another.

We are interested in the logical form of reasoning about state: the families of operations by which simultaneous conditions, successive stages, restrictions, projections, composition and recurrence become intelligible. The distinction between histories of the bearer and histories of inquiry about it matters here. Evidence can be withdrawn without reversing physical evolution, and uncertainty can recur without the underlying condition recurring. There may be a common mathematics of representation and operation, but it must not erase the difference in their meanings.

## Mathematical setting

Relevant CascadeResearch starting points include `2026-12-02-b3-stage-composition`, `2026-12-02-b3-pa-c06-order-change-recurrence`, `2026-12-02-state-formation-operations`, `2026-12-02-kinds-of-change`, and `2026-12-02-summaries-under-revision`. The A10 component-history joining result (PA-B03, `exists_merge_iff`) and its related research records offer a connection to composition.

The [A08 review](../B3-A08/REVIEW.md), [A10 review](../B3-A10/REVIEW.md), [A11 source map](../B3-A11/SOURCES.md), [A12 provisional return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/63fcec7a8a839ea02992378a6926aa83a9ddda19/COMMISSIONS/B3-A12/attachment/README.md), [A13 brief](../B3-A13/README.md), and [research source guide](../../RESEARCH/SOURCES.md) situate the question. Dynamical systems, transition systems, automata, trace semantics and relational composition offer possible mathematical connections, not an assumed choice of formalism.

The comparison foundation is adopted Cascade 1.0.0 (N-r2), tag v1.0.0, verified ordinary Lean 4.35.0 build. Earlier books remain available for proposed reconstruction. This focused inquiry may inform A16 but is independently worthwhile even if no unified account emerges.
