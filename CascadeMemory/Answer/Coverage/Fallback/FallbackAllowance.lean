import Cascade.Ask
import Cascade.Answer.Examples
import CascadeMemory.Inquiry.Wanted

/-!
# What the fallback adds under a fixed allowance

The reference fallback changes no answer (`Cascade.Answer.Setting.answers_agree`).
`fallback_answers_where_closure_stops` is the open statement that, under one state allowance, the relevance closure can
stop where the reference search answers.  The `#guard`s evaluate the question `coupledAsk` at seven states, where the
default policy answers by the reference route and the strict policy refuses.
-/

set_option autoImplicit false

namespace Cascade.Answer.Coverage.Fallback

def fallback_answers_where_closure_stops : Wanted := ⟨∃ (a : PolarAsk) (n : ℕ) (v : Verdict)
    (t : List (PolarRoute × Decline)),
  askWith { AskPolicy.default with states := n } (.polar a) = .polar (.answered v .reference) ∧
  askWith { AskPolicy.strict with states := n } (.polar a) = .polar (.refused (.allDeclined t)) ∧
  (.closure, .resource "closure search (answer block or separated guard)" n) ∈ t⟩

/-- Three descriptions over two bearers, with three constraints that couple them. -/
def coupledAsk : PolarAsk :=
  ⟨⟨3, List.replicate 3 [some 0, some 1], Examples.fanOrg 2, [], [],
    [.or (.coref (.d 0) (.d 2)) (.attrIs 0 (.d 0) true), .constituent 1 (.d 1),
     .or (.not (.attrIs 0 (.d 1) true)) (.attrIs 0 (.d 0) false)], []⟩, ⟨.tt, .constituent 1 (.d 0)⟩⟩

#guard Setting.polar.askWith { SearchPolicy.default with states := 7 } coupledAsk ==
  .answered (.underdetermined ⟨true, true, false⟩) .reference
#guard Setting.polar.askWith { SearchPolicy.strict with states := 7 } coupledAsk == .refused (.allDeclined
  ([.oneDescription, .unaryQuantifier, .qualified, .mentioned].map (·, .outsideClass "class test failed") ++
    [(.closure, .resource "closure search (answer block or separated guard)" 7)]))

end Cascade.Answer.Coverage.Fallback
