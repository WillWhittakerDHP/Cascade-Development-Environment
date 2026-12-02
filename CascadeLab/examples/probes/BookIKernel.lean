-- CL-01 probe: Book I polar reply is NOT kernel-reducible (expected: `decide` fails to reduce). See docs/MATH_RETURN.md O-2.
import Cascade.Public
open Cascade Cascade.Answer
def demoInput : Input :=
  { nDesc := 1, cands := [[some 0]], org := ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩,
    reports := [], policy := [], constraints := [.attrIs 0 (.d 0) true], laws := [] }
def demoQ : PolarAsk := ⟨demoInput, ⟨.denotes (.d 0), .attrIs 0 (.d 0) true⟩⟩
#eval match AskSetting.polar.ask AskPolicy.default demoQ with
  | .answered v r => s!"{reprStr v} {r.label}" | .refused _ => "refused"
theorem t1 : AskSetting.polar.ask AskPolicy.default demoQ = .answered (.determined .yes) PolarRoute.closure := by decide +kernel
