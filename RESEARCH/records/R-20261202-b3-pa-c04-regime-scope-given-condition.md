+++
id = "R-20261202-b3-pa-c04-regime-scope-given-condition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C04", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption"]
aliases = ["BookIII:PA-C04"]
requires = ["R-20261202-b3-pa-c03-temporal-scope-instant-side", "R-20261202-b3-pa-c08-law-evidence-silence-which"]
+++
# Regime: a scope given by a condition rather than a clock (Book III PA-C04)

**Original row:** Book III register `PA-C04` · Regime: a scope given by a condition rather than a clock. **Standing in the source:** open. **Depends on:** PA-C03, PA-C08.

**Question.** What does it mean to claim a condition 'while' or 'when' another condition holds, when are two readings taken under different operating conditions comparable, and what licenses carrying a parameter measured in one configuration into another?

**Remaining obligation.** (a) A regime as a scope: the set of times or occasions on which a stated condition holds, itself possibly unknown, so that the scoped question quantifies over a set that varies across cases. (b) Whether histories should carry a regime coordinate, and what a law's domain becomes when it is a regime. (c) A persistence premise for a parameter across configurations, with its regime index. (d) 'Stabilised' as a regime constant on a window, and the statement that a point reading inside a transition does not fix the window reading. (e) Persistence of a subject over a decision interval as an admission premise. (f) The two deferred organization rows: which state record separates surviving organizations.

**Discriminator.** Two readings of one coordinate under two operating conditions, with different values. Read at one common condition they conflict and empty the family; read as scoped to their own conditions both are admitted. Then ask the cross-condition question 'did it change': it is open unless a law relates the two regimes.

**Source IDs (as given).** Later Book Obligations: OS-02; Book III open mathematics: O10, O14; Child residual: N-rest.E1-1.2, FUT-68, FUT-86; 34-parent reconciliation: E-G2-VII-e; Gen 9 coverage row (repealed): B2-R23, X-08

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## Reviewed A09 evidence and live questions

[A09's managing review](../../COMMISSIONS/B3-A09/REVIEW.md) adds precise examples of why an inference must carry its operating scope. Under one fixed linear model, a fixed initial family, channel, horizon and initial-condition target, changing the known input does not change exact distinguishability: the forced response cancels. With unknown inputs included in the carrier, that conclusion can fail. A bilinear example reveals a hidden coordinate under unit input and hides it under zero input. A separate gain example reads the state directly but identifies the unknown parameter only after a pulse. These results distinguish state observation, parameter identification and experimental access; they do not establish persistence of an inferred parameter across an unspecified change of regime.

LinearRecovery proves a kernel criterion and existence of a linear decoder on a supplied linear subspace. A fixed nonzero parameter or conservation total often instead defines an affine slice. The managing analytical example Γ={(1,y)}, O(x,y)=y, F(x,y)=x resolves the target constantly as 1 but admits no linear decoder because a linear map sends 0 to 0. For Γ=x₀+P, the direction-space condition P∩ker O⊆ker F yields an affine decoder R(Ox)+(Fx₀−R(Ox₀)). This is an analytical extension, not an added Lean theorem. Distinguish a linear subspace, an affine restriction and a nonlinear admitted family when transferring recovery claims.

The stability results likewise depend on scope. The returned linear theorem obtains a Lipschitz bound from exact recovery when the observation space is finite dimensional. The cubic example lacks a Lipschitz inverse but has a uniform Hölder bound. The exponential example lacks a uniform global inverse modulus for absolute reading error over its entire range; its inverse logarithm is still continuous at every positive reading. Analytically, on x,x′≥a it satisfies |x−x′|≤exp(−a)|exp(x)−exp(x′)|. A relative-error model also differs: if y=exp(x), |w−y|≤ηy and 0≤η<1, then |log(w)−x|≤−log(1−η). These added analytical observations qualify "no modulus at all" without weakening the returned counterexample to a global guarantee.

Guarded decisions can settle a tolerance criterion while a requested numerical value remains imprecise. Their warrant requires the supplied model, domain, units and error bound to cover the actual condition. Whether those premises remain valid across operating conditions is part of this record's original question. Regime scopes varying across possible histories, cross-regime parameter persistence, transition-window interpretation and subject persistence remain open; the new examples do not supply those laws automatically.
