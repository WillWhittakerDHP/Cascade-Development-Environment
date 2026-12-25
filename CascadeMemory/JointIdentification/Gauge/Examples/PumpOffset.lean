import Mathlib

/-!
# Pump example: joint identification of (pump, offset)

Two pumps `P`, `Q`; integer clock offsets.  In round `i`, A's log gives the start time
`a i p` of pump `p`, and B's clock gives the reading `b i`.  A hypothesis `(p, δ)` fits
round `i` when `b i = a i p + δ`.  The joint fit set is the set of hypotheses fitting
every round.

The rounds `r1` and `r2` have no joint fit (`fitSet_r1_r2`).  Letting the offset change between them restores a fit, and
so does letting the pump change; no pair of start times is admitted by both (`repairs_disagree`).  The rounds `r1` and
`r2'` jointly fix `(P, 10)`, while each alone leaves both pumps and two offsets open (`joint_identification_only`).
-/

namespace Cascade.JointIdentification.Gauge.Examples.PumpOffset

inductive Pump | P | Q
  deriving DecidableEq, Repr

open Pump

/-- One round of data: A's start time for each pump, and B's reading.  Readings are exact. -/
structure Round where
  a : Pump → ℤ
  b : ℤ

/-- `(p, δ)` fits round `r`: B's reading is A's start of pump `p` shifted by `δ`. -/
def Fits (r : Round) (p : Pump) (δ : ℤ) : Prop := r.b = r.a p + δ

/-- Fit set of one round. -/
def roundFit (r : Round) : Set (Pump × ℤ) := {x | Fits r x.1 x.2}

/-- Joint fit set of a family of rounds: one pump and one offset for all rounds. -/
def fitSet {ι : Type*} (R : ι → Round) : Set (Pump × ℤ) := {x | ∀ i, Fits (R i) x.1 x.2}

def r1 : Round := ⟨fun | P => 0 | Q => 1, 10⟩
def r2 : Round := ⟨fun | P => 21 | Q => 20, 30⟩
/-- The second round of part (b). -/
def r2' : Round := ⟨fun | P => 20 | Q => 22, 30⟩

/-! ## (a) Each round alone fits, the two together do not -/

theorem roundFit_r1 : roundFit r1 = {(P, 10), (Q, 9)} := by
  ext ⟨p, δ⟩; cases p <;> simp [roundFit, Fits, r1] <;> omega

theorem roundFit_r2 : roundFit r2 = {(P, 9), (Q, 10)} := by
  ext ⟨p, δ⟩; cases p <;> simp [roundFit, Fits, r2] <;> omega

theorem fitSet_r1_r2 : fitSet ![r1, r2] = ∅ := by
  ext ⟨p, δ⟩
  cases p <;> simp [fitSet, Fits, Fin.forall_fin_two, r1, r2] <;> omega

/-- The pump is fixed, the offset may change between rounds. -/
def driftFit : Set (Pump × ℤ × ℤ) := {x | Fits r1 x.1 x.2.1 ∧ Fits r2 x.1 x.2.2}

/-- The offset is fixed, the pump may change between rounds. -/
def switchFit : Set (Pump × Pump × ℤ) := {x | Fits r1 x.1 x.2.2 ∧ Fits r2 x.2.1 x.2.2}

theorem driftFit_eq : driftFit = {(P, 10, 9), (Q, 9, 10)} := by
  ext ⟨p, δ₁, δ₂⟩; cases p <;> simp [driftFit, Fits, r1, r2] <;> omega

theorem switchFit_eq : switchFit = {(P, Q, 10), (Q, P, 9)} := by
  ext ⟨p₁, p₂, δ⟩; cases p₁ <;> cases p₂ <;> simp [switchFit, Fits, r1, r2] <;> omega

/-- The pairs of A-start times (round 1, round 2) that B recorded according to `driftFit`. -/
def driftStarts : Set (ℤ × ℤ) := (fun x : Pump × ℤ × ℤ => (r1.a x.1, r2.a x.1)) '' driftFit

/-- The pairs of A-start times (round 1, round 2) that B recorded according to `switchFit`. -/
def switchStarts : Set (ℤ × ℤ) := (fun x : Pump × Pump × ℤ => (r1.a x.1, r2.a x.2.1)) '' switchFit

theorem driftStarts_eq : driftStarts = {(0, 21), (1, 20)} := by
  rw [driftStarts, driftFit_eq, Set.image_pair]; rfl

theorem switchStarts_eq : switchStarts = {(0, 20), (1, 21)} := by
  rw [switchStarts, switchFit_eq, Set.image_pair]; rfl

theorem repairs_disagree :
    driftFit.Nonempty ∧ switchFit.Nonempty ∧ Disjoint driftStarts switchStarts ∧
    (∀ x ∈ driftFit, x.2.1 ≠ x.2.2) ∧ (∀ x ∈ switchFit, x.1 ≠ x.2.1) := by
  refine ⟨⟨(P, 10, 9), by simp [driftFit_eq]⟩, ⟨(P, Q, 10), by simp [switchFit_eq]⟩, ?_, ?_, ?_⟩
  · rw [driftStarts_eq, switchStarts_eq]
    simp [Set.disjoint_iff, Set.ext_iff]
  · rw [driftFit_eq]; rintro x (rfl | rfl) <;> decide
  · rw [switchFit_eq]; rintro x (rfl | rfl) <;> decide

/-! ## (b) Joint identification that no single round provides -/

theorem roundFit_r2' : roundFit r2' = {(P, 10), (Q, 8)} := by
  ext ⟨p, δ⟩; cases p <;> simp [roundFit, Fits, r2'] <;> omega

theorem fitSet_r1_r2' : fitSet ![r1, r2'] = {(P, 10)} := by
  ext ⟨p, δ⟩
  cases p <;> simp [fitSet, Fits, Fin.forall_fin_two, r1, r2'] <;> omega

theorem pumps_r1 : Prod.fst '' roundFit r1 = Set.univ := by
  rw [roundFit_r1, Set.image_pair]; ext p; cases p <;> simp

theorem pumps_r2' : Prod.fst '' roundFit r2' = Set.univ := by
  rw [roundFit_r2', Set.image_pair]; ext p; cases p <;> simp

theorem offsets_r1 : Prod.snd '' roundFit r1 = {10, 9} := by
  rw [roundFit_r1, Set.image_pair]

theorem offsets_r2' : Prod.snd '' roundFit r2' = {10, 8} := by
  rw [roundFit_r2', Set.image_pair]

theorem joint_identification_only :
    fitSet ![r1, r2'] = {(P, 10)} ∧
    (roundFit r1).ncard = 2 ∧ (roundFit r2').ncard = 2 ∧
    Prod.fst '' roundFit r1 = Set.univ ∧ Prod.fst '' roundFit r2' = Set.univ ∧
    (Prod.snd '' roundFit r1).ncard = 2 ∧ (Prod.snd '' roundFit r2').ncard = 2 := by
  refine ⟨fitSet_r1_r2', ?_, ?_, pumps_r1, pumps_r2', ?_, ?_⟩
  · rw [roundFit_r1, Set.ncard_pair]; decide
  · rw [roundFit_r2', Set.ncard_pair]; decide
  · rw [offsets_r1, Set.ncard_pair]; decide
  · rw [offsets_r2', Set.ncard_pair]; decide

end Cascade.JointIdentification.Gauge.Examples.PumpOffset
