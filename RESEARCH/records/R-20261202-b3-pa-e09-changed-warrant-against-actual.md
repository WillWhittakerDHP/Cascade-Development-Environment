+++
id = "R-20261202-b3-pa-e09-changed-warrant-against-actual"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E09", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-E09"]
requires = ["R-20261202-b3-pa-a04-same-subject-another-time", "R-20261202-b3-pa-c06-order-change-recurrence", "R-20261202-b3-pa-e03-correction-act-changes"]
+++
# A changed warrant against an actual intervention (Book III PA-E09)

**Original row:** Book III register `PA-E09` · A changed warrant against an actual intervention. **Standing in the source:** open. **Depends on:** PA-E03, PA-C06, PA-A04.

**Question.** How does the inquiry distinguish a change in what is warranted about the same physical interval (corrected evidence, a revised interpretation, a changed framing) from new evidence that the subject itself was changed (repair, replacement, reorganization, a change of condition)?

**Remaining obligation.** (a) Represent the two as different acts on different objects: a revision act changes the record's standing and leaves the set of histories' meaning alone; an intervention is an occurrence in the history, admitted by a report like any other. (b) A criterion, on the retained object, for when two descriptions of what happened are indistinguishable by every available question (and so the choice between them is supply). (c) Keep four explanations of a changed answer separately available: new evidence about the same interval; a corrected entry; a changed question or framing; an actual change of the subject.

**Discriminator.** Two inquiry states giving different answers to 'does condition P hold'. In one continuation the second state has a corrected valid time; in another it has a report of an intervention between the two times. Asked 'did P hold at the earlier time', the first continuation may change its answer and the second must not.

**Source IDs (as given).** Whole-condition questions: R-warrant; 34-parent reconciliation: D05; N-rest child: FUT-bonsai

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Admitting evidence that the subject changed only restricts (`evidence_never_reopens`); correction can reopen (`AsOf.correction_reopens`); changed against wrong is separated by the valid-time question at the latest stage and not by the present answer or the earlier as-of answer (`AsOf.changed_vs_wrong`) ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean)).

**After the independent critique.** The critic showed the first separation was written into the correcting evidence. [Bitemporal.lean](../../COMMISSIONS/B3-A10/histories/Bitemporal.lean) derives it: with entries (valid time, value, admission stage) and a recency policy, "wrong" is a conflict about one valid time and "changed" is a difference across valid times with no conflict (`conflict_only_in_wrong`, `changed_vs_wrong`, `change_recorded`); token-wise correction keeps unrelated settled answers (`correction_keeps_unrelated`). `evidence_never_reopens` is scoped to carriers of complete histories. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
