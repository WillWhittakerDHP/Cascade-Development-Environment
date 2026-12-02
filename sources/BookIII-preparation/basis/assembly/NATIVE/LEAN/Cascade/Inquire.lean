import Cascade.Ask

/-!
# Cascade.Inquire — how a question may be settled (`Cascade.inquire`)

`Cascade.inquire` is not an answering entry.  It reports, for a polar question and a catalogue of
observation schemas, what could settle the question: the needs of the question, the relevant
descriptions, the reference fields of focus descriptions, and for each schema whether its outcomes
would split or reduce the current possibilities (`Inquiry.inspect`).  The report also carries the
verdict computed along the way and a **ranking** of the schemas.

* The verdict field is sound under any allowance (`inquire_verdict_sound`) and is the reference
  outcome when unbudgeted (`Inquiry.inspect_verdict_eq_run`).  To *answer* a question, use
  `Cascade.ask`.
* The schema analyses are exact where all their slices were computed (`Inquiry.inspect_schema_sound`).
* **The ranking has no theorem.**  It is an ordering heuristic over the analyses, not a claim that
  one observation is better than another.
-/

namespace Cascade

/-- **Inquire into a polar question** under the policy's state allowance.  Not a verdict. -/
def inquire (I : Input) (q : Question) (cat : List Inquiry.Obs) (focus : List Nat)
    (p : AskPolicy := AskPolicy.default) : Inquiry.InspectResult :=
  Inquiry.inspect I q cat focus (some p.states)

/-- A verdict reported by `inquire` is the semantic answer. -/
theorem inquire_verdict_sound (I : Input) (q : Question) (cat : List Inquiry.Obs) (focus : List Nat)
    (p : AskPolicy) {v : Verdict} (h : (inquire I q cat focus p).verdict = .verdict v) :
    v = semanticAnswer I q :=
  Inquiry.inspect_verdict_sound I q cat focus (some p.states) h

end Cascade
