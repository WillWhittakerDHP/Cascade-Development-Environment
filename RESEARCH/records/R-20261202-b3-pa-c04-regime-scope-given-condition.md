+++
id = "R-20261202-b3-pa-c04-regime-scope-given-condition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C04", "B3-A09 return 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd (provisional, N-r2); COMMISSIONS/B3-A09/REVIEW.md"]
aliases = ["BookIII:PA-C04"]
requires = ["R-20261202-b3-pa-c03-temporal-scope-instant-side", "R-20261202-b3-pa-c08-law-evidence-silence-which"]
+++
# Regimes: scopes given by conditions (Book III PA-C04)

What does a claim mean “while” or “when” another condition holds? A regime can be the set of occasions satisfying a condition, with that set itself varying across possible histories. Comparing readings from different operating conditions or carrying a measured parameter between them needs an account of the regime and of what persists.

The original discriminator has different readings of one coordinate under two operating conditions. Treating both as readings of the same condition creates a conflict; scoping them to their own conditions admits both. Asking whether the quantity changed across regimes needs a relation between those regimes. A point reading during a transition also need not settle a window reading or establish stabilization.

## Inputs, targets and admitted domains

Under one fixed linear model, initial family, channel, horizon and initial-condition target, changing the known input leaves exact distinguishability unchanged because the forced response cancels. Unknown inputs in the carrier can invalidate that result. A bilinear example reveals a hidden coordinate under unit input and hides it under zero input; another reads the state directly but identifies an unknown gain only after a pulse. State observation, parameter identification and experimental access differ. None of these results establishes parameter persistence across an unspecified regime change. [Recovery and scope review](../../COMMISSIONS/B3-A09/REVIEW.md)

`LinearRecovery` supplies a kernel criterion and a linear decoder on a supplied linear subspace. A fixed nonzero parameter or conservation total can define an affine slice instead. In the review's analytical example, `Γ = {(1,y)}`, `O(x,y) = y`, `F(x,y) = x`: the answer is always 1 but no linear decoder sends 0 to 1. On `Γ = x₀ + P`, the condition `P ∩ ker O ⊆ ker F` gives an affine decoder `R(Ox) + (Fx₀ − R(Ox₀))`. This extension is analytical, not an added Lean theorem. Linear, affine and nonlinear admitted families need appropriate comparisons.

## Reliability has an operating scope too

Finite-dimensional linear observation gives a Lipschitz bound from exact recovery. The cubic example has no Lipschitz inverse but has a uniform Hölder bound. The exponential example lacks a global uniform inverse modulus for absolute reading error, while logarithm remains continuous at every positive reading. Analytically, for `x,x′ ≥ a`,

`|x − x′| ≤ exp(−a) |exp(x) − exp(x′)|`.

A relative-error model changes the guarantee: if `y = exp(x)`, `|w − y| ≤ ηy` and `0 ≤ η < 1`, then `|log(w) − x| ≤ −log(1 − η)`. These analytical qualifications preserve the returned counterexample to an unrestricted global guarantee. A guarded tolerance decision can be exact while a requested numerical value remains imprecise, provided the model, domain, units and error bound cover the actual condition.

## Continuing questions

Regime-dependent time scopes, possible regime coordinates and the domains of laws remain open, as do parameter persistence, stabilization across a window and subject persistence over a decision interval. The original organizational questions ask which state record separates surviving organizations. The examples above help formulate these questions without supplying their cross-regime laws. [Temporal scope](R-20261202-b3-pa-c03-temporal-scope-instant-side.md) · [Law and evidence](R-20261202-b3-pa-c08-law-evidence-silence-which.md)

Historical references: Later Book Obligations: OS-02; Book III open mathematics: O10, O14; Child residual: N-rest.E1-1.2, FUT-68, FUT-86; 34-parent reconciliation: E-G2-VII-e; Gen 9 coverage row (repealed): B2-R23, X-08
