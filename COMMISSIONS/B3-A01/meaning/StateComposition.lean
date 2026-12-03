import Cascade.Assembly
import Cascade.Observation

namespace CascadeResearch.StateComposition

open Cascade.Observation

/-- Possibility of a whole value requires a compatible decomposition. With unrestricted
compatibility and an additive law this is the support-level sum of two sets of values. -/
theorem whole_value_iff {X Y V : Type} (xs : Set X) (ys : Set Y) (K : X → Y → Prop)
    (combine : X → Y → V) (v : V) :
    v ∈ Cascade.Answer.Field (Cascade.Assembly.join xs ys K) (fun p => combine p.1 p.2) ↔
      ∃ x ∈ xs, ∃ y ∈ ys, K x y ∧ combine x y = v := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hk⟩, hv⟩
    exact ⟨x, hx, y, hy, hk, hv⟩
  · rintro ⟨x, hx, y, hy, hk, hv⟩
    exact ⟨(x, y), ⟨hx, hy, hk⟩, hv⟩

/-- Can a summary replace a detailed case before composition? Each context returns either
an inadmissible combination or a labelled answer. This is N-r2's factorization theorem
applied to all the contexts together. -/
theorem factors_iff_contexts_agree {X S C V : Type} (cases : Set X) (summary : X → S)
    (compose : X → C → Option V) :
    (∃ run : S → C → Option V, ∀ x ∈ cases, ∀ c, run (summary x) c = compose x c) ↔
    (∀ x ∈ cases, ∀ y ∈ cases, summary x = summary y → ∀ c, compose x c = compose y c) := by
  constructor
  · rintro ⟨run, hr⟩ x hx y hy he c
    rw [← hr x hx c, ← hr y hy c, he]
  · intro agree
    have resolves : Resolves cases summary compose := by
      intro x hx y hy he
      exact funext (agree x hx y hy he)
    obtain ⟨run, hr⟩ := (resolves_iff_factor.mp resolves)
    exact ⟨run, fun x hx c => congrFun (hr x hx).symm c⟩

/-- A and B are installed binary channels of a single assembly at the same occasion. -/
abbrev PairState := Bool × Bool

def countOn (x : PairState) : Nat := x.1.toNat + x.2.toNat

/-- With no coupling to C, all product combinations are admitted. -/
def freeJoin (x : PairState) (c : Bool) : Option Nat := some (countOn x + c.toNat)

theorem count_suffices_for_free_join :
    ∃ run : Nat → Bool → Option Nat, ∀ x c, run (countOn x) c = freeJoin x c :=
  ⟨fun n c => some (n + c.toNat), fun _ _ => rfl⟩

theorem free_join_agreement_iff (x y : PairState) :
    freeJoin x = freeJoin y ↔ countOn x = countOn y := by
  constructor
  · intro h
    simpa [freeJoin] using congrFun h false
  · intro h
    funext c
    simp [freeJoin, h]

/-- Alternative supplied law on the same assembly: C mirrors A at this occasion.
The component families are both unrestricted. Compatibility constrains their joint family. -/
def admitted : Set (PairState × Bool) := Cascade.Assembly.join Set.univ Set.univ
  (fun x c => c = x.1)

def mirrorJoin (x : PairState) (c : Bool) : Option Nat :=
  if c = x.1 then some (countOn x + c.toNat) else none

theorem mirrorJoin_admitted (x : PairState) (c : Bool) :
    (mirrorJoin x c).isSome = true ↔ (x, c) ∈ admitted := by
  cases x with
  | mk a b => cases a <;> cases b <;> cases c <;> simp [mirrorJoin, admitted, Cascade.Assembly.join]

/-- With C known on, the two pair states with count one differ even in admissibility. -/
theorem count_loses_compatibility :
    ¬ ∃ run : Nat → Bool → Option Nat, ∀ x c, run (countOn x) c = mirrorJoin x c := by
  rintro ⟨run, hr⟩
  have left := hr (true, false) true
  have right := hr (false, true) true
  change run 1 true = some 2 at left
  change run 1 true = none at right
  rw [left] at right
  contradiction

/-- Each detailed pair has exactly one compatible C. Its whole count differs between the
two pairs even when the value of C has not been separately observed. -/
theorem two_possible_whole_counts :
    mirrorJoin (true, false) true = some 2 ∧ mirrorJoin (false, true) false = some 1 := by decide

theorem keeping_A_and_count_suffices :
    ∃ run : (Bool × Nat) → Bool → Option Nat,
      ∀ x c, run (x.1, countOn x) c = mirrorJoin x c :=
  ⟨fun s c => if c = s.1 then some (s.2 + c.toNat) else none, fun _ _ => rfl⟩

/-- Holding on to acceptance and the total for each offered value of C distinguishes
all four pair states. Under this law every adequate deterministic summary is injective
on the four cases. -/
theorem mirror_responses_injective : Function.Injective mirrorJoin := by
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  have off := congrFun h false
  have on := congrFun h true
  cases a <;> cases b <;> cases d <;> cases e <;> simp_all [mirrorJoin, countOn]

theorem adequate_mirror_summary_injective {S : Type} (summary : PairState → S)
    (run : S → Bool → Option Nat) (h : ∀ x c, run (summary x) c = mirrorJoin x c) :
    Function.Injective summary := by
  intro x y same
  apply mirror_responses_injective
  funext c
  rw [← h x c, ← h y c, same]

end CascadeResearch.StateComposition
