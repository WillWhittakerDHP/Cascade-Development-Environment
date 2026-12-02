import ASIMath.Optional

/-!
# ASIMath.OptionalAssembly — the admission event between arbitrary presents of an optional-member whole

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Core Lean only; generic over an `Opt3Spec` (no physics).

`Opt3Spec.attach_event_iff` characterizes the admission event between presents written in the plain-data form
`P.pres`.  The consumers of `ASIMath.Trace` need the event between presents whose installed data *differ* from
those of a given event (a transferred event keeps the retained value but not the member data), written
with the arbitrary dependent assignments of `OPres`.  `attach_event_iff'` is that characterization: an
admission event from organization `false` to `true` is exactly two formed presents, the reference kept,
members `0` and `1` keeping their installed data, and member `2` entering with an installed datum meeting
the supplied admission premise `ini`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

namespace Opt3Spec

variable (P : Opt3Spec)

theorem not_mem_false_two : ¬ P.whole.mem false 2 := by
  show ¬ memb false 2
  intro h
  rcases h with h | h
  · exact h rfl
  · exact absurd h (by decide)

/-- **The admission event between arbitrary presents, exactly.** -/
theorem attach_event_iff' (ini : P.D → Prop) (x x' : P.X) (σ σ' : P.S)
    (a : Asg P.whole.St (P.whole.mem false)) (r : ∀ b, P.whole.mem false b → P.whole.V b)
    (a' : Asg P.whole.St (P.whole.mem true)) (r' : ∀ b, P.whole.mem true b → P.whole.V b) :
    OEvent (P.attachAllowed ini) (⟨false, x, a, σ, r⟩ : OPres P.whole) ⟨true, x', a', σ', r'⟩ ↔
      OPres.Valid (W := P.whole) ⟨false, x, a, σ, r⟩ ∧
      OPres.Valid (W := P.whole) ⟨true, x', a', σ', r'⟩ ∧ x' = x ∧
      a' 0 (memb_true 0) = a 0 (Or.inl fin3_ne_02) ∧ a' 1 (memb_true 1) = a 1 (Or.inl fin3_ne_12) ∧
      ini (a' 2 (memb_true 2)) := by
  constructor
  · rintro ⟨hp, hq, hx, m, ⟨_, _, hchg, hini⟩, t⟩
    refine ⟨hp, hq, hx, ?_, ?_, ?_⟩
    · exact ((hchg 0 _ _).1 (t.1 0 (Or.inl fin3_ne_02) (memb_true 0))).symm
    · exact ((hchg 1 _ _).1 (t.1 1 (Or.inl fin3_ne_12) (memb_true 1))).symm
    · exact (hini 2 _).1 (t.2 2 (memb_true 2) P.not_mem_false_two)
  · rintro ⟨hp, hq, hx, h0, h1, hi⟩
    refine ⟨hp, hq, hx, P.attachMv ini, ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
    · intro b hG hH
      exact fin3_cases (fun b => ∀ (hG : P.whole.mem false b) (hH : P.whole.mem true b),
          a b hG = a' b hH) (fun _ _ => h0.symm) (fun _ _ => h1.symm)
        (fun hG _ => absurd rfl ((memb_false_iff 2).1 hG)) b hG hH
    · intro b hH hn
      have hb2 : b = 2 := by
        by_cases h : b = 2
        · exact h
        · exact absurd ((memb_false_iff b).2 h) hn
      subst hb2
      exact hi

end Opt3Spec

end ASIMath
