import Cascade.Syntax

/-!
# CE-22 fixed timing inputs (experimenter-2)

Self-contained: only `Cascade.Syntax` (the module declaring `Cascade.Input`, `Cascade.Fml`).
`fanOrg K`: a whole `0` over atomic blobs `1 … K`; blob `i+1` holds bearer `i`
(the same term as `Cascade.Answer.Examples.fanOrg`).  Each test is `(I, κ, p)`.
-/

namespace CE22.Inputs
open Cascade

def fanOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

/-- `N` descriptions, each referring to nothing or to one of `K` shared bearers. -/
def freeFan (N K : Nat) : Input :=
  ⟨N, List.replicate N (none :: (List.range K).map some), fanOrg K, [], [], [], []⟩

/-- The same family with one constraint: descriptions 0 and 1 do not co-refer. -/
def coupledFan (N K : Nat) : Input :=
  { freeFan N K with constraints := [.not (.coref (.d 0) (.d 1))] }

/-- T1: mixed statuses; "which descriptions are in blob 1?" with d0 forced in blob 1 and d2 forced
to refer to nothing. -/
def T1 : Input × Fml × Fml :=
  ({ freeFan 3 2 with constraints := [.constituent 1 (.d 0), .not (.denotes (.d 2))] },
   .tt, .constituent 1 (.v 0))
/-- T2: coupled family; "which descriptions co-refer with description 0?" -/
def T2 : Input × Fml × Fml := (coupledFan 4 3, .tt, .coref (.v 0) (.d 0))
/-- T3: qualified; "which referring descriptions are in blob 2?", d1 forced to refer to nothing. -/
def T3 : Input × Fml × Fml :=
  ({ freeFan 8 4 with constraints := [.not (.denotes (.d 1))] }, .denotes (.v 0), .constituent 2 (.v 0))
/-- T4: larger coupled family. -/
def T4 : Input × Fml × Fml := (coupledFan 12 6, .tt, .constituent 1 (.v 0))
/-- T5: inconsistent constraints (empty admissible family). -/
def T5 : Input × Fml × Fml := ({ freeFan 3 2 with constraints := [.ff] }, .tt, .constituent 1 (.v 0))
/-- P1 (probe, not scored for time): out of the `which` scope (unbound `v 3`); `Cascade.ask`
refuses it by validation. -/
def P1 : Input × Fml × Fml := (freeFan 2 2, .tt, .constituent 1 (.v 3))

def all : List (String × (Input × Fml × Fml)) :=
  [("T1", T1), ("T2", T2), ("T3", T3), ("T4", T4), ("T5", T5), ("P1", P1)]

end CE22.Inputs
