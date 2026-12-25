import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# Follow-ups about a referent: three valves, and the No side

* A follow-up `Q a = R(·, f a)` reads whether the referent `f a` is warranted and whether it is excluded, not whether
  the reply is (`referent_yes_iff`, `referent_no_iff`).
* With two valves the verdict after a withdrawal is a function of the warranted set and the reply's own warrant
  (`Limits.Referent.valve_followup_function_of_set_and_own_bit`).  With three valves, each reply followed by a question
  about the next valve, it is not: two replies agree in the families, the warranted sets and their own warrants before
  and after a withdrawal, and differ in the follow-up (`Examples.ThreeValves.separation`).  On the family left by the
  withdrawal alone the verdict is not a function of the family, its warranted set and the reply's own warrant
  (`Limits.static_not_function`).
* A withdrawal can move a follow-up from No to open while the reply stays warranted (`Examples.NoSide.no_to_open`).
-/

namespace Cascade.Withdrawal.FollowUps.Referent

open _root_.Organization.Incidence Cascade.Support Support.Grounds

/-! ## Referent form -/

section RefForm
variable {M A B : Type} (R : M → B → Prop) (f : A → B)

theorem referent_yes_iff (a : A) (Γ : Set M) :
    (verdict (fun m => R m (f a)) Γ).1 ↔ f a ∈ up R Γ := Iff.rfl

theorem referent_no_iff (a : A) (Γ : Set M) :
    (verdict (fun m => R m (f a)) Γ).2 ↔ f a ∈ up (fun m c => ¬ R m c) Γ := Iff.rfl

end RefForm

/-! ## Three valves -/

end Cascade.Withdrawal.FollowUps.Referent
namespace Cascade.Withdrawal.FollowUps.Examples.ThreeValves
open _root_.Organization.Incidence Cascade.Support Cascade.Support.Grounds

inductive V | A | B | C
  deriving DecidableEq

/-- A situation says which valves work (any combination, including none). -/
abbrev St := V → Bool

/-- Premise `t x` ("valve `x` works"), indexed by the valve. -/
def prem : V → St → Prop := fun x m => m x = true

/-- Reply `a` ("valve `a` works") is acceptable at `m`. -/
def R : St → V → Prop := fun m a => m a = true

def next : V → V
  | .A => .B
  | .B => .C
  | .C => .A

/-- The follow-up after reply `a`: "does the next valve work?" -/
def Q : V → St → Prop := fun a m => R m (next a)

abbrev Γ (S : Set V) : Set St := fam Set.univ prem S

/-- The catalogue after withdrawing `tC`. -/
abbrev W : Set V := Set.univ \ {V.C}

open Classical in
theorem up_iff (S : Set V) (a : V) : a ∈ up R (Γ S) ↔ a ∈ S := by
  constructor
  · intro h
    have hm : (fun x => if x ∈ S then true else false) ∈ Γ S :=
      ⟨trivial, fun p hp => by simp [prem, hp]⟩
    have h' : (if a ∈ S then true else false) = «true» := h hm
    by_contra hn
    rw [if_neg hn] at h'
    exact Bool.false_ne_true h'
  · intro h m hm
    exact hm.2 a h

theorem allTrue_mem (S : Set V) : (fun _ => true : St) ∈ Γ S :=
  ⟨trivial, fun _ _ => rfl⟩

theorem not_excluded (S : Set V) (a : V) : a ∉ up (fun m c => ¬ R m c) (Γ S) :=
  fun h => h (allTrue_mem S) rfl

theorem up_univ : up R (Γ Set.univ) = Set.univ :=
  Set.ext fun a => (up_iff _ a).trans (iff_of_true trivial trivial)

theorem up_W : up R (Γ W) = W := Set.ext fun a => up_iff W a

theorem A_mem_W : V.A ∈ W := ⟨trivial, by simp⟩
theorem B_mem_W : V.B ∈ W := ⟨trivial, by simp⟩
theorem C_not_mem_W : V.C ∉ W := fun h => h.2 rfl

theorem separation :
    (V.A ∈ up R (Γ Set.univ) ∧ V.A ∈ up R (Γ W)) ∧
    (V.B ∈ up R (Γ Set.univ) ∧ V.B ∈ up R (Γ W)) ∧
    up R (Γ Set.univ) = Set.univ ∧ up R (Γ W) = W ∧
    (Referent.verdict (Q .A) (Γ W)).1 ∧
    (¬ (Referent.verdict (Q .B) (Γ W)).1 ∧ ¬ (Referent.verdict (Q .B) (Γ W)).2) := by
  refine ⟨⟨(up_iff _ _).2 trivial, (up_iff _ _).2 A_mem_W⟩,
    ⟨(up_iff _ _).2 trivial, (up_iff _ _).2 B_mem_W⟩, up_univ, up_W,
    (up_iff W .B).2 B_mem_W, fun h => C_not_mem_W ((up_iff W .C).1 h),
    not_excluded W .C⟩

end Cascade.Withdrawal.FollowUps.Examples.ThreeValves

namespace Cascade.Withdrawal.FollowUps.Limits
open _root_.Organization.Incidence Cascade.Support FollowUps.Referent Examples.ThreeValves

theorem static_not_function :
    ¬ ∃ F : Set St → Set V → Prop → Prop × Prop,
      ∀ a ∈ up R (Γ W), verdict (Q a) (Γ W) = F (Γ W) (up R (Γ W)) (a ∈ up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨-, hA'⟩, ⟨-, hB'⟩, -, -, hyA, hnB, -⟩ := separation
  have h1 := hF _ hA'
  have h2 := hF _ hB'
  rw [eq_true hA'] at h1
  rw [eq_true hB'] at h2
  exact hnB (cast (congrArg Prod.fst (h1.trans h2.symm)) hyA)

end Cascade.Withdrawal.FollowUps.Limits

/-! ## The No side -/

namespace Cascade.Withdrawal.FollowUps.Examples.NoSide
open _root_.Organization.Incidence Cascade.Support Cascade.Support.Grounds

open Valve (Side other)

/-- A situation says which of the two valves work (any combination). -/
abbrev St := Side → Bool

/-- `tL`: "Left works"; `nR`: "Right does not work". -/
inductive Prem | tL | nR
  deriving DecidableEq

def prem : Prem → St → Prop
  | .tL, m => m .left = true
  | .nR, m => m .right = false

def R : St → Side → Prop := fun m a => m a = true

/-- The follow-up after reply `a`: "does the other one work?" -/
def Q : Side → St → Prop := fun a m => R m (other a)

abbrev Γ (S : Set Prem) : Set St := fam Set.univ prem S

abbrev W : Set Prem := Set.univ \ {Prem.nR}

/-- Left works, Right fails. -/
def mLR : St | .left => true | .right => false
/-- Both work. -/
def mBoth : St := fun _ => true

theorem mLR_mem_W : mLR ∈ Γ W :=
  ⟨trivial, fun p _ => by cases p <;> rfl⟩

theorem mBoth_mem_W : mBoth ∈ Γ W :=
  ⟨trivial, fun p hp => by
    cases p with
    | tL => rfl
    | nR => exact absurd rfl hp.2⟩

theorem no_to_open :
    (Valve.Side.left ∈ up R (Γ Set.univ) ∧ (Referent.verdict (Q .left) (Γ Set.univ)).2 ∧
      ¬ (Referent.verdict (Q .left) (Γ Set.univ)).1) ∧
    (Valve.Side.left ∈ up R (Γ W) ∧ ¬ (Referent.verdict (Q .left) (Γ W)).1 ∧
      ¬ (Referent.verdict (Q .left) (Γ W)).2) := by
  have hl : ∀ S : Set Prem, Prem.tL ∈ S → Valve.Side.left ∈ up R (Γ S) :=
    fun S h m hm => hm.2 .tL h
  have hno : (Referent.verdict (Q .left) (Γ Set.univ)).2 := fun m hm h => by
    have h' : m .right = «false» := hm.2 .nR trivial
    simp only [Q, R, other] at h
    rw [h'] at h
    exact Bool.false_ne_true h
  refine ⟨⟨hl _ trivial, hno, fun h => hno mLR ⟨trivial, fun p _ => by cases p <;> rfl⟩
      (h mLR ⟨trivial, fun p _ => by cases p <;> rfl⟩)⟩,
    ⟨hl _ ⟨trivial, by simp⟩, fun h => Bool.false_ne_true (h mLR mLR_mem_W),
      fun h => h mBoth mBoth_mem_W rfl⟩⟩

end Cascade.Withdrawal.FollowUps.Examples.NoSide
