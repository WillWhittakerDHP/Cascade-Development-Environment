import Cascade.Alternatives
import Inquiry.Countermodels

/-!
# Cascade.Examples.Alternatives — unknown nesting and an undecomposed bearer, through the general core

1. **Concealed splice (unknown nesting and member count).**  Description `0` is "the splice";
   its bearer token is `0`.  Blob `0` is the wall cavity `X` (the single port).  Three
   alternative organizations differ in blob count and nesting: in `OA` the splice's junction box
   is inside `X`; in `OB` the box is elsewhere and `X` has no recorded content; in `OC` the
   splice sits in a box nested in a second box inside `X` (three blobs).  The base input that
   records `X` with an empty decomposition (`OB` alone) answers "no" — **empty is not unknown**.
2. **Undecomposed motor.**  The motor example `Inquiry.Examples.Ifan` (in
   `Inquiry.Countermodels`) uses the empty organization `O0`.  For its organization-free question
   `qE` the kernel-checked theorem `motor_undecomposed` shows that the listed decompositions give
   the same answer: the empty organization is harmless for that question (organization-freeness is a sufficient condition;
   an organizational question about the motor would need its decomposition).

Concrete verdicts of `runF` on these inputs are not kernel-checked in this module; `runF_eq`
makes them the semantic answers whenever the alternatives pass `checkWF`/`checkQ`.
-/

namespace Cascade.Examples.Alternatives
open Cascade Cascade.Alternatives

/-- Build a higraph from a sub-list table (all orthogonal labels 0, no blob edges). -/
def hg (n : Nat) (sub : Nat → List Nat) : Cascade.FinHigraph n :=
  ⟨fun x => (sub x.val).filterMap (fun y => if h : y < n then some ⟨y, h⟩ else none),
   fun _ _ => 0, []⟩

/-- `X ⊃ J ∋ splice`. -/
def OA : Org := ⟨2, hg 2 (fun x => if x = 0 then [1] else []),
  fun x => if x.val = 1 then [0] else []⟩
/-- `X` empty; the box `J` (holding the splice) is elsewhere. -/
def OB : Org := ⟨2, hg 2 (fun _ => []), fun x => if x.val = 1 then [0] else []⟩
/-- `X ⊃ J1 ⊃ J2 ∋ splice` (one more member). -/
def OC : Org := ⟨3, hg 3 (fun x => if x = 0 then [1] else if x = 1 then [2] else []),
  fun x => if x.val = 2 then [0] else []⟩

/-- The base input: one description with the single candidate bearer `0`; a strict report that
the splice is energized (attribute `0`). -/
def I0 : Input where
  nDesc := 1
  cands := [[some 0]]
  org := OB
  reports := [⟨0, 0, 0, true⟩]
  policy := [(0, .strict)]
  constraints := []
  laws := []

abbrev d0 : Tm := .d 0
/-- "Is the splice inside the wall cavity?" (organizational). -/
def qIn : Question := ⟨.denotes d0, .constituent 0 d0⟩
/-- "Is the splice energized?" (organization-free). -/
def qEn : Question := ⟨.denotes d0, .attrIs 0 d0 true⟩

theorem I0_orgFree : InputOrgFree I0 := ⟨fun _ h => by simp [I0] at h, fun _ h => by simp [I0] at h⟩
theorem qEn_orgFree : QOrgFree qEn := ⟨rfl, rfl⟩

/-- **Kernel-checked**: the energized question is answered identically by every family of
alternative organizations, without shaping the splice's surroundings. -/
theorem splice_energized_unshaped (Os : List Org) (hne : Os ≠ []) :
    semanticAnswerF I0 Os qEn = semanticAnswer I0 qEn :=
  orgFree_family I0 Os hne I0_orgFree qEn qEn_orgFree

/-! ### The motor example -/

/-- A decomposed alternative for the motor: housing `0` containing winding `1` and bearing `2`. -/
def Omotor : Org := ⟨3, hg 3 (fun x => if x = 0 then [1, 2] else []),
  fun x => if x.val = 1 then [0] else []⟩

theorem Ifan_orgFree : InputOrgFree Inquiry.Examples.Ifan :=
  ⟨fun _ h => by simp [Inquiry.Examples.Ifan, Inquiry.Examples.fx1] at h,
   fun c h => by
    simp only [Inquiry.Examples.Ifan, Inquiry.Examples.fx1, List.mem_singleton] at h
    subst h; rfl⟩

/-- **Kernel-checked**: the motor question `qE` ("is the blower motor energized?") has the same
semantic answer whether the motor is left undecomposed or given any alternative decompositions. -/
theorem motor_undecomposed :
    semanticAnswerF Inquiry.Examples.Ifan [Inquiry.Examples.O0, Omotor] Inquiry.Examples.qE =
      semanticAnswer Inquiry.Examples.Ifan Inquiry.Examples.qE :=
  orgFree_family _ _ (by simp) Ifan_orgFree _ ⟨rfl, rfl⟩

/-- But an organizational question is not organization-free (the guard is exact syntax). -/
example : OrgFree qIn.body = false := rfl

end Cascade.Examples.Alternatives
