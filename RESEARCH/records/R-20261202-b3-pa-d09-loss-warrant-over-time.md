+++
id = "R-20261202-b3-pa-d09-loss-warrant-over-time"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D09"]
aliases = ["BookIII:PA-D09"]
requires = ["R-20261202-b3-pa-c08-law-evidence-silence-which", "R-20261202-b3-pa-d02-which-observations-suffice-separating"]
+++
# Loss of warrant over time: staleness and re-observation (Book III PA-D09)

**Original row:** Book III register `PA-D09` · Loss of warrant over time: staleness and re-observation. **Standing in the source:** open. **Depends on:** PA-C08, PA-D02.

**Question.** What can a dated record still settle after intervening opportunities for change that were not observed, and when do the laws and the record together justify observing again?

**Remaining obligation.** (a) The possibilistic half: the field of the present condition given a dated record and a set of lawful unobserved transitions; when it widens, holds or narrows. (b) The proposed entropy measure needs a probability model, whose probabilities require independent supply. (c) Comparison of candidate observations by what they separate among the histories the old record leaves together (this is PA-D02 applied at a later date).

**Discriminator.** A record 'intact at t0' and two unobserved events, each of which may or may not cause an irreversible breach. The field of 'intact now' is {yes, no} after one event and still {yes, no} after two; possibilistically nothing changed, while any probability model says the chance of breach rose. The two descriptions must not be conflated.

**Source IDs (as given).** Gen 9 queue: 25

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A09 return, December 2, 2026 (research, not adoption)

[B3-A09](../../COMMISSIONS/B3-A09/inquiry/README.md) bears on (a) and (c). The present compatible set after unobserved lawful change is the successor image of the dated set, and it determines all later filtered sets (`InformationStates.filt_future_eq`); merging dynamics can make it forget which past conditions were compatible (`merge_loses_past`). For re-observation, a tolerance verdict stays warranted under bounded reading error when the estimate keeps a margin `κε` (`LinearRecovery.guarded_decision`); the modulus `κ` can be very large while exact recoverability holds (`conditioning_unbounded`), so whether to observe again depends on precision as well as on what separates. Item (b) is sharpened: probability-zero conclusions are exactly the set-membership exclusions (`Probabilistic.support_bayes_eq_filt`), so any entropy measure adds content supplied by the law. The record remains open.
