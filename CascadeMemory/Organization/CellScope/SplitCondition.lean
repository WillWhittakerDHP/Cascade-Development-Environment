import Cascade.AskScoped
import CascadeMemory.Organization.CellScope.Examples.MoveOpenClasses
import CascadeMemory.Organization.CellScope.SignedCoverage

/-!
# Splitting perspectives so that `listed` certifies no open membership

A specification meets `SplitOK` for a record when, in each perspective and for every bearer, the record either decides
every class of that perspective or places the bearer in none of them.  Then an open membership in a perspective
read prevents `listed`: a candidate left open in a class is in no class of its perspective (`open_not_inPersp`), and
under a `listed` marker the record decides every class of every perspective read, for every candidate
(`listed_decides`).  The condition does not preserve the record (`SplitLimits.lean`).

The signed encoding with one perspective for each class and an explicit "not" class (`SignedCoverage.signed n n id`)
encodes every record and meets the condition (`perClass_encodes`, `perClass_split`).

The record of `Examples/MoveOpenClasses.lean` has unequal, overlapping open sets.  The layout `SM` encodes it, violates
the condition, and marks 21's open membership in C2 as a `listed` no.  The signed layout `SP` flags both open
memberships in C2 and 20's open C1, answers "is 21 in C1?" with a `listed` yes, and answers the decided negative
"is 20 in C0?" with a `listed` no, which `SM` marks unclassified.
-/

open Cascade.Organization.CellScope.Examples.MoveOpenClasses (SM clsM inBlob no vs)
open Cascade.Organization.CellScope.Listing (single)
open Cascade.Organization.CellScope.SignedCoverage (Record signed)

open Cascade Cascade.Answer Organization.CellGen

namespace Cascade.Organization.CellScope.SplitCondition

/-- `S` encodes `r`: a class contains a bearer exactly when the record decides that it is in. -/
def Encodes (S : Spec) (r : Record) : Prop := ∀ k b, S.cls k b = (r k b == some true)

/-- The split condition: in every perspective, for every bearer, the record decides every class of that perspective,
or places the bearer in none of them. -/
def SplitOK (S : Spec) (r : Record) : Prop :=
  ∀ p b, (∀ k, k < S.K → S.ks.getD k 0 = p → r k b ≠ none) ∨
         (∀ k, k < S.K → S.ks.getD k 0 = p → r k b ≠ some true)

theorem open_not_inPersp {S : Spec} {r : Record} (he : Encodes S r) (hs : SplitOK S r) {p b k : Nat}
    (hk : k < S.K) (hkp : S.ks.getD k 0 = p) (ho : r k b = none) : S.inPersp p b = «false» := by
  rcases hs p b with h | h
  · exact absurd ho (h k hk hkp)
  · unfold Spec.inPersp
    rw [List.any_eq_false]
    intro j hj
    have hj' : j < S.K := List.mem_range.1 hj
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hjp hin
    rw [he] at hin
    exact h j hj' hjp (by simpa using hin)

theorem listed_decides {S : Spec} {r : Record} (he : Encodes S r) (hs : SplitOK S r) {I : Input} {q : Question}
    (h : S.cellScope I q = .listed) :
    ∀ p ∈ S.readPersps I q, ∀ b ∈ I.toA.candBearers, ∀ k, k < S.K → S.ks.getD k 0 = p → r k b ≠ none := by
  intro p hp b hb k hk hkp ho
  have hc := S.cellScope_listed_covered h p hp b hb
  rw [open_not_inPersp he hs hk hkp ho] at hc
  cases hc

/-! ## The per-class construction -/

/-- The record of the split organization: class `2j` is "in `C j`", class `2j+1` is "not in `C j`". -/
def splitRec (r : Record) : Record := fun k b => if k % 2 = 0 then r (k / 2) b else (r (k / 2) b).map (!·)

theorem perClass_encodes (n : Nat) (bs : List Nat) (r : Record) : Encodes (signed n n id bs r) (splitRec r) := by
  intro k b
  simp only [signed, splitRec]
  split
  · rfl
  · cases r (k / 2) b with
    | none => rfl
    | some v => cases v <;> rfl

theorem perClass_split (n : Nat) (bs : List Nat) (r : Record) : SplitOK (signed n n id bs r) (splitRec r) := by
  intro p b
  have hks : ∀ k, k < (signed n n id bs r).K → (signed n n id bs r).ks.getD k 0 = k / 2 := by
    intro k hk
    simp only [Spec.K, signed, List.length_map, List.length_range] at hk
    simp [signed, List.getD_eq_getElem?_getD, hk]
  cases hr : r p b with
  | none =>
    right; intro k hk hkp
    rw [hks k hk] at hkp
    simp only [splitRec, hkp, hr]; split <;> simp
  | some v =>
    left; intro k hk hkp
    rw [hks k hk] at hkp
    simp only [splitRec, hkp, hr]; split <;> simp

/-! ## Unequal, overlapping open sets -/

/-- Classes C0 atmospheric, C1 power-vented, C2 sealed.  Bearer 20: not C0, C1 and C2 open.  Bearer 21: not C0,
in C1, C2 open. -/
def rec : Record
  | 0, 20 => some false | 1, 20 => none | 2, 20 => none
  | 0, 21 => some false | 1, 21 => some true | 2, 21 => none
  | _, _ => some false

theorem SM_encodes : Encodes SM rec := by
  intro k b
  simp only [SM, clsM, rec]
  rcases k with _ | _ | _ | k <;> rcases b with _ | b <;> simp <;>
    (try (split <;> simp_all))

theorem SM_not_split : ¬ SplitOK SM rec := by
  intro h
  rcases h 1 21 with h | h
  · exact h 2 (by decide) (by decide) rfl
  · exact h 1 (by decide) (by decide) rfl

def yes : Verdict := .determined .yes

-- SM encodes the record, violates the condition, and marks 21's open membership in C2 (blob 5) `listed`
#guard vs (askCellScoped SM (single SM 21) (inBlob 5)) == some (no, .listed)

/-- The per-class layout: perspectives p_j = {C j, not C j}; class blobs 4 + k: C0 4, ¬C0 5, C1 6, ¬C1 7, C2 8, ¬C2 9.
-/
def SP : Spec := signed 3 3 id [20, 21] rec

#guard SP.np == 3 && SP.ks == [0, 0, 1, 1, 2, 2]
-- open memberships are flagged along the perspective of their class, for both bearers
#guard vs (askCellScoped SP (single SP 21) (inBlob 8)) == some (no, .unclassifiedAlong [(2, [21])])
#guard vs (askCellScoped SP (single SP 20) (inBlob 8)) == some (no, .unclassifiedAlong [(2, [20])])
#guard vs (askCellScoped SP (single SP 20) (inBlob 6)) == some (no, .unclassifiedAlong [(1, [20])])
-- a decided membership: listed yes
#guard vs (askCellScoped SP (single SP 21) (inBlob 6)) == some (yes, .listed)
-- a decided negative: listed no (SM marks it unclassified)
#guard vs (askCellScoped SP (single SP 20) (inBlob 4)) == some (no, .listed)
#guard vs (askCellScoped SP (single SP 20) (inBlob 5)) == some (yes, .listed)
-- the "not" class of an open membership is flagged too
#guard vs (askCellScoped SP (single SP 21) (inBlob 9)) == some (no, .unclassifiedAlong [(2, [21])])

-- on SP, every `listed` marker certifies decided memberships only
example : SplitOK SP (splitRec rec) := perClass_split _ _ _
example : Encodes SP (splitRec rec) := perClass_encodes _ _ _

end Cascade.Organization.CellScope.SplitCondition
