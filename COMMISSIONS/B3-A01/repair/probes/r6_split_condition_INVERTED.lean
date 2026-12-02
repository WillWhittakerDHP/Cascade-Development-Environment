/-
Probe r6_split_condition — B3-A01 repair of N, finding C1 (Book II §3.3, "What a classification asserts").

The repaired sentence (N-r2, after the commissioner's review of N-r1): splitting a record's perspectives so that, in each
new perspective and for EVERY bearer, the record either decides every class of that perspective or places the bearer in
none of them PROTECTS a `listed` answer — an open membership in a perspective read prevents `listed` (this file, (1)–(2)).
It does not preserve the record; see r7_two_records.lean.  The signed per-class construction (one perspective per class,
with an explicit "not" class) meets the condition and also preserves every yes, no and open entry ((3) here; r7 (2)–(3)).

This file is detached evidence, not native.  It uses only N's definitions (`Spec`, `Spec.inPersp`, `Spec.cellScope`,
`Spec.cellScope_listed_covered`) and proves, for any record and any specification encoding it:
  (1) `open_not_inPersp`: under the split condition a candidate left open in a class is in no class of that
      class's perspective;
  (2) `listed_decides`: under the split condition, a `listed` marker certifies that the record decides every class of
      every perspective read, for every candidate — the marker cannot certify an open membership;
  (3) `perClass_encodes`, `perClass_split`: the per-class construction with "not" classes encodes the record and meets
      the condition, for every record.
It then replays the r5 counterexample (unequal, overlapping open sets) and checks the construction on it:
  (4) the r5 layout SM encodes the record, violates the condition, and certifies 21's open membership in C2 as a
      `listed` no (the defect);
  (5) the per-class layout flags both open memberships in C2 and 20's open C1, answers 21 ∈ C1 `listed` yes, and
      answers the decided negative "20 ∈ C0" `listed` no (r5's SM over-marked it, guard (d)).

Run: lake env lean <absolute path to this file>   (in the built project)
-/
import Cascade.AskScoped

open Cascade Cascade.Answer Organization.CellGen

namespace R6SplitCondition

/-- A record over classes `k` and bearers `b`: `some true` decided in, `some false` decided not in, `none` open. -/
abbrev Record := Nat → Nat → Option Bool

/-- `S` encodes `r`: a class contains a bearer exactly when the record decides that it is in. -/
def Encodes (S : Spec) (r : Record) : Prop := ∀ k b, S.cls k b = (r k b == some true)

/-- The split condition: in every perspective, for every bearer, the record decides every class of that perspective,
or places the bearer in none of them. -/
def SplitOK (S : Spec) (r : Record) : Prop :=
  ∀ p b, (∀ k, k < S.K → S.ks.getD k 0 = p → r k b ≠ none) ∨
         (∀ k, k < S.K → S.ks.getD k 0 = p → r k b ≠ some true)

theorem open_not_inPersp {S : Spec} {r : Record} (he : Encodes S r) (hs : SplitOK S r) {p b k : Nat}
    (hk : k < S.K) (hkp : S.ks.getD k 0 = p) (ho : r k b = none) : S.inPersp p b = false := by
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

/-- One perspective per class `j < n`, holding "in `C j`" (class `2j`) and "not in `C j`" (class `2j+1`). -/
def perClass (n : Nat) (bs : List Nat) (r : Record) : Spec :=
  ⟨n, (List.range (2 * n)).map (· / 2), bs,
   fun k b => if k % 2 = 0 then r (k / 2) b == some true else r (k / 2) b == some false⟩

theorem perClass_encodes (n : Nat) (bs : List Nat) (r : Record) : Encodes (perClass n bs r) (splitRec r) := by
  intro k b
  simp only [perClass, splitRec]
  split
  · rfl
  · cases r (k / 2) b with
    | none => rfl
    | some v => cases v <;> rfl

theorem perClass_split (n : Nat) (bs : List Nat) (r : Record) : SplitOK (perClass n bs r) (splitRec r) := by
  intro p b
  have hks : ∀ k, k < (perClass n bs r).K → (perClass n bs r).ks.getD k 0 = k / 2 := by
    intro k hk
    simp only [Spec.K, perClass, List.length_map, List.length_range] at hk
    simp [perClass, List.getD_eq_getElem?_getD, hk]
  cases hr : r p b with
  | none =>
    right; intro k hk hkp
    rw [hks k hk] at hkp
    simp only [splitRec, hkp, hr]; split <;> simp
  | some v =>
    left; intro k hk hkp
    rw [hks k hk] at hkp
    simp only [splitRec, hkp, hr]; split <;> simp

/-! ## The r5 counterexample, replayed against the condition -/

/-- Classes C0 atmospheric, C1 power-vented, C2 sealed.  Bearer 20: not C0, C1 and C2 open.  Bearer 21: not C0,
in C1, C2 open — overlapping but unequal open sets. -/
def rec : Record
  | 0, 20 => some false | 1, 20 => none | 2, 20 => none
  | 0, 21 => some false | 1, 21 => some true | 2, 21 => none
  | _, _ => some false

/-- r5's layout SM: bearer 20's open classes {C1, C2} moved into a perspective of their own. -/
def SM : Spec := ⟨2, [0, 1, 1], [20, 21], fun k b => k == 1 && b == 21⟩

theorem SM_encodes : Encodes SM rec := by
  intro k b
  simp only [SM, rec]
  rcases k with _ | _ | _ | k <;> rcases b with _ | b <;> simp <;>
    (try (split <;> simp_all))

theorem SM_not_split : ¬ SplitOK SM rec := by
  intro h
  rcases h 1 21 with h | h
  · exact h 2 (by decide) (by decide) rfl
  · exact h 1 (by decide) (by decide) rfl

def Iw (S : Spec) (b : ℕ) : Input := ⟨1, [[some b]], S.org, [], [], [], []⟩
def inBlob (X : ℕ) : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩
def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none
def yes : Verdict := .determined .yes
def no : Verdict := .determined .no

-- (4) the defect: SM encodes the record, violates the condition, and certifies 21's OPEN membership in C2 (blob 5)
#guard vs (askCellScoped SM (Iw SM 21) (inBlob 5)) == some (no, .listed)

/-- The per-class layout: perspectives p_j = {C j, not C j}; class blobs 4 + k: C0 4, ¬C0 5, C1 6, ¬C1 7, C2 8, ¬C2 9. -/
def SP : Spec := perClass 3 [20, 21] rec

#guard SP.np == 3 && SP.ks == [0, 0, 1, 1, 2, 2]
-- (5) open memberships are flagged along the perspective of their class, for both bearers
#guard vs (askCellScoped SP (Iw SP 21) (inBlob 8)) == some (no, .listed)  -- INVERTED CONTROL: must fail
#guard vs (askCellScoped SP (Iw SP 20) (inBlob 8)) == some (no, .unclassifiedAlong [(2, [20])])
#guard vs (askCellScoped SP (Iw SP 20) (inBlob 6)) == some (no, .unclassifiedAlong [(1, [20])])
-- a decided membership: listed yes
#guard vs (askCellScoped SP (Iw SP 21) (inBlob 6)) == some (yes, .listed)
-- a decided negative: listed no (r5's SM marked it unclassified, guard (d))
#guard vs (askCellScoped SP (Iw SP 20) (inBlob 4)) == some (no, .listed)
#guard vs (askCellScoped SP (Iw SP 20) (inBlob 5)) == some (yes, .listed)
-- the "not" class of an open membership is flagged too
#guard vs (askCellScoped SP (Iw SP 21) (inBlob 9)) == some (no, .unclassifiedAlong [(2, [21])])

-- (2) applied: on SP, every `listed` marker certifies decided memberships only
example : SplitOK SP (splitRec rec) := perClass_split _ _ _
example : Encodes SP (splitRec rec) := perClass_encodes _ _ _

end R6SplitCondition
