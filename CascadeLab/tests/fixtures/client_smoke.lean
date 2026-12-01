import Cascade.Public
open Cascade
/-! Lab smoke client (outside N): N's own README example input, asked through the public entry. -/
def demoInput : Input :=
  { nDesc := 1, cands := [[some 0]], org := ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩,
    reports := [], policy := [], constraints := [.attrIs 0 (.d 0) true], laws := [] }
#eval IO.println ("LAB " ++ match ask (.polar ⟨demoInput, ⟨.denotes (.d 0), .attrIs 0 (.d 0) true⟩⟩) with
  | .polar (.answered v r) => "{\"verdict\": \"" ++ reprStr v ++ "\", \"route\": \"" ++ r.label ++ "\"}"
  | _ => "{\"refused\": true}")
