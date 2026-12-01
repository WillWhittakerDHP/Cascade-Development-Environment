-- A Mathlib module OUTSIDE N's import closure (checked against runtime/Closure.lean output), used together with N.
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Cascade.Ask

theorem gamma_one_via_runtime : Real.Gamma 1 = 1 := Real.Gamma_one
#print axioms gamma_one_via_runtime
