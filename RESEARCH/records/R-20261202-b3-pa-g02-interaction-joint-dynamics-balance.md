+++
id = "R-20261202-b3-pa-g02-interaction-joint-dynamics-balance"
kind = "obligation"
status = "open"
targets = ["later subject", "Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-G02", "B3-A08 return 5527db8e96987a98d45e7d52a043065be5180bd2 (provisional, N-r2); COMMISSIONS/B3-A08/REVIEW.md"]
aliases = ["BookIII:PA-G02"]
requires = ["R-20261202-b3-pa-b03-interacting-systems-common-history"]

+++
# Interaction, balance and joint dynamics (Book III PA-G02)

How do member laws and interface conditions yield an admissible whole, and when do compatibility equations earn existence, uniqueness, reliability or dynamic stability? Shared assignments borne by no individual member, interfaces throughout a common history, and reconfiguration that takes time connect this to [joint histories](R-20261202-b3-pa-b03-interacting-systems-common-history.md). Algebraic balance can be studied separately from the additional supply needed for a dynamic interpretation. Historical placement in Book IV does not settle the mathematical home of these results.

## Scalar balance and robustness

For `pool(s) = target(u − h s)`, the provisional N-r2 theorem `Feedback.unified_exists_unique` assumes a continuous pool with positive global lower slope `m`, a continuous target with downward-slope bound `c`, `h ≥ 0` and `c h < m`. It gives a unique solution for every real drive. With target Lipschitz bound `Λ`, `unified_rate` and `unified_tolerance` bound the response and transfer drive tolerance into a whole-condition band. This transfers and extends the historical scalar analysis; its organized-channel and history wrappers are not all transferred. [Balance review](../../COMMISSIONS/B3-A08/REVIEW.md)

The positive margin is sufficient, not necessary. Two analytical review examples preserve that limit. At `m = c = h = 1`, `pool(s) = s + s³` and `target(y) = −y` give `s³ = −u`: unique for every drive, with no local Lipschitz inverse at zero. With `pool(s) = s`, `target(y) = −2y`, `m = h = 1`, `c = 2`, the unique solution is `s = 2u` despite a negative margin. These are not additional Lean proofs. The returned no-solution and many-solution boundary examples refute a uniform guarantee without providing a complete classification.

## Interpreting and composing the result

A real-line solution must still lie in the physical domain justified by member laws. Removing whole-line brackets does not remove the historical application's nonnegative-reference and admissible-channel premises. Strong monotonicity concerns a residual at fixed drive; passivity needs ports and a supply pairing. A unique balance can have either a divergent iteration or a convergent relaxation law, so it does not itself establish temporal stability.

Open questions concern member-law uncertainty, gain, contact and domain restrictions; useful weaker conditions for existence and reliability; transfer to organized channels; changed organizations; and compatible histories. A shared assignment and a time-taking reconfiguration still need meaningful constructions. [Whole conditions](R-20261202-state-through-interfaces.md) and [stage composition](R-20261202-b3-stage-composition.md) connect these issues without treating every algebraic result as dependent on a finished dynamic theory.

Historical references: Book III crosswalk: G2a; Child residual: C32-compat-sufficiency; N-rest child: B4-01..17
