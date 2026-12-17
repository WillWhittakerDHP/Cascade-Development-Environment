import Cascade.AskScoped

/-!
# B012 — every account of R₈ is realized under ScopeCollision's shared scope report

Research Lean (not adopted), commission B012, participant formalizer-2.

Setting: `VersionNRecovery.ScopeCollision` (RECOVERIES/RR-11/ScopeCollision.lean @ exp:9e32001a).
Its definitions `arity`, `atom`, `row`, `mk`, `one`, `two`, `allAdded`, `yesOn` are restated
verbatim below (same names, same namespace-relative bodies) so this file is self-contained; the
statements `same_scope_report` and `different_support_profiles` of the original are re-derived
here as the cases `s = 7` and `s = 0`.

Retained premise sets `K ⊆ {0,1,2}` are coded by bitmasks `m < 8` (premise `j` kept iff
`m.testBit j`), exactly as in the original `yesOn`.  An R₈ account is coded by `s < 8`, the set of
singleton premises that suffice: `inR8 s m` is `false` at `m = 0`, `s.testBit j` at `m = 2^j`, and
`true` at every mask with at least two bits.

`witness s` keeps the same tables, target and constant sorts (it is `mk` applied to three premises):
premise `j` is `atom 0` when `s.testBit j`, and `atom 0 ∨ atom (j+1)` otherwise.  So
`witness 7 = one` and `witness 0 = two`.
-/

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace B012.ScopeCollisionR8
open Cascade Cascade.Answer Cascade.Language

/-! ## The model, verbatim from ScopeCollision -/

def arity : Nat → List Nat := fun _ => [0]

def atom (i : Nat) : Formula (codedSig arity) := .rel i [.const 0]

def row (i : Nat) : Table (codedSig arity) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none,
    (fun (symbol : Nat) => if symbol = i then [[0]] else [])⟩

def mk (cs : List (Formula (codedSig arity))) : RelationalAsk :=
  ⟨arity, fun c => if c = 0 then some 0 else none,
    .listed ⟨[row 0, row 1, row 2, row 3], cs⟩, ⟨.tt, atom 0⟩⟩

def one : RelationalAsk := mk [atom 0, atom 0, atom 0]
def two : RelationalAsk := mk [ .or (atom 0) (atom 1), .or (atom 0) (atom 2), .or (atom 0) (atom 3)]
def allAdded : List Status := [.hypothetical, .hypothetical, .hypothetical]

def yesOn (a : RelationalAsk) (mask : Nat) : Bool :=
  match (askRelationalScoped (a.keepPremises (fun j => mask.testBit j)) []).reply with
  | .answered (.determined .yes) _ => true
  | _ => false

/-! ## R₈, coded by singleton bits -/

/-- The R₈ account with singleton bits `s`, as a predicate on retained-set masks `m < 8`. -/
def inR8 (s m : Nat) : Bool :=
  match m with
  | 0 => false
  | 1 => s.testBit 0
  | 2 => s.testBit 1
  | 4 => s.testBit 2
  | _ => true

/-- **R₈ is exactly the eight `inR8 s`.** A family of subsets of `{0,1,2}` is coded by `n < 256`
(mask `m` is a member iff `n.testBit m`).  It is upward closed, omits `∅` and contains the three
pairs (masks 3, 5, 6) iff it is `inR8 s` for some `s < 8`. -/
theorem r8_eq : ∀ n < 256,
    ((∀ m < 8, ∀ m' < 8, m &&& m' = m → n.testBit m = true → n.testBit m' = true) ∧
      n.testBit 0 = false ∧ n.testBit 3 = true ∧ n.testBit 5 = true ∧ n.testBit 6 = true) ↔
      ∃ s < 8, ∀ m < 8, n.testBit m = inR8 s m := by
  decide

/-- `inR8 7` is U₁ (nonempty sets); `inR8 0` is U₂ (at least two elements). -/
theorem inR8_extremes :
    (∀ m < 8, inR8 7 m = decide (m ≠ 0)) ∧
    (∀ m < 8, inR8 0 m = decide (2 ≤ (m.testBit 0).toNat + (m.testBit 1).toNat
      + (m.testBit 2).toNat)) := by
  decide

/-! ## Witnesses -/

/-- Premise `j` of the witness for singleton bits `s`. -/
def prem (s j : Nat) : Formula (codedSig arity) :=
  if s.testBit j then atom 0 else .or (atom 0) (atom (j + 1))

/-- The witness inquiry for the R₈ account with singleton bits `s`. -/
def witness (s : Nat) : RelationalAsk := mk [prem s 0, prem s 1, prem s 2]

theorem witness_seven : witness 7 = one := rfl
theorem witness_zero : witness 0 = two := rfl

/-- **Same complete scope report** (reply with route, scope, and all three single-deletion
ablations) as `one` (hence as `two`), for every choice of singleton bits. -/
theorem witness_report : ∀ s < 8,
    askRelationalScoped (witness s) allAdded = askRelationalScoped one allAdded := by
  decide

/-- **The yes-determining family of `witness s` is the R₈ account `inR8 s`**, on all 8 masks. -/
theorem witness_family : ∀ s < 8, ∀ m < 8, yesOn (witness s) m = inR8 s m := by
  decide

/-- `one` realizes U₁ (every nonempty retained set) and `two` realizes U₂ (size ≥ 2). -/
theorem one_family : ∀ m < 8, yesOn one m = decide (m ≠ 0) := by decide
theorem two_family : ∀ m < 8, yesOn two m =
    decide (2 ≤ (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat) := by decide

/-- The original collision, re-derived. -/
theorem same_scope_report : askRelationalScoped one allAdded = askRelationalScoped two allAdded :=
  (witness_report 0 (by decide)).symm

/-- **Main result.** Every one of the eight R₈ accounts is the yes-determining family of a listed
relational inquiry with the same tables, constant sorts, target and three hypothetical premises as
`one`, and the same complete scope report as `one` and `two`. -/
theorem every_r8_account_realized : ∀ s < 8, ∃ a : RelationalAsk,
    askRelationalScoped a allAdded = askRelationalScoped one allAdded ∧
    ∀ m < 8, yesOn a m = inR8 s m :=
  fun s hs => ⟨witness s, witness_report s hs, witness_family s hs⟩

/-- A mixed witness spelled out: only the first singleton suffices. -/
def onlyFirst : RelationalAsk := mk [atom 0, .or (atom 0) (atom 2), .or (atom 0) (atom 3)]

theorem onlyFirst_eq : onlyFirst = witness 1 := rfl

theorem onlyFirst_profile :
    askRelationalScoped onlyFirst allAdded = askRelationalScoped two allAdded ∧
    (List.range 8).map (yesOn onlyFirst) = [false, true, false, true, false, true, true, true] := by
  decide

end B012.ScopeCollisionR8
