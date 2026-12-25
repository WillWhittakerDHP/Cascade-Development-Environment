import Cascade.Assembly
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Basic

/-!
# Conditions on the members of varying organizations

Participants `b : B` carry heterogeneous condition types `St b`.  An organization supplies a membership `m : Set B`; a
*borne condition* of it is a dependent assignment `Asg St m := ∀ b, b ∈ m → St b`, without a coordinate for a
non-member.

* `sigma_equiv_padded`: pairs of an organization and a condition, `Σ m, Asg St m`, are in bijection with option-padded
  total assignments `∀ b, Option (St b)`, the support of the padding being the membership.
* `Flatten.membership_open`: when a condition type itself has a value for absence
  (`St b = Option V`), flattening `Option (Option V)` to `Option V` identifies a non-member with a member that reports
  nothing, and membership is unsettled (`Field.Underdetermined`) among configurations with the same flattened value.
* `regroup`: a total assignment over participants is equivalent to an assignment, to each group, of an assignment over
  its members.
-/

set_option autoImplicit false

namespace Cascade.Organization.Sections

open Cascade.Answer

variable {B : Type} (St : B → Type)

/-- A borne condition of membership `m`: members only. -/
def Asg (m : Set B) : Type := ∀ b, b ∈ m → St b

/-- Option-padded total assignment. -/
def Padded : Type := ∀ b, Option (St b)

open Classical in
/-- Pad a borne condition with `none` outside its membership. -/
noncomputable def pad {m : Set B} (a : Asg St m) : Padded St :=
  fun b => if h : b ∈ m then some (a b h) else none

/-- Read membership and condition back from a padding. -/
def unpad (p : Padded St) : Σ m : Set B, Asg St m :=
  ⟨{b | (p b).isSome}, fun b h => (p b).get h⟩

theorem sigma_eq {m m' : Set B} (e : m' = m) (a' : Asg St m') (a : Asg St m)
    (h : ∀ b (hb : b ∈ m'), a' b hb = a b (e ▸ hb)) : (⟨m', a'⟩ : Σ m : Set B, Asg St m) = ⟨m, a⟩ := by
  subst e
  congr
  funext b hb
  exact h b hb

open Classical in
/-- An organization with a condition as a padded assignment: `none` exactly outside the membership. -/
noncomputable def sigma_equiv_padded : (Σ m : Set B, Asg St m) ≃ Padded St where
  toFun x := pad St x.2
  invFun := unpad St
  left_inv := by
    rintro ⟨m, a⟩
    have hm : {b | (pad St a b).isSome} = m := by
      ext b; by_cases h : b ∈ m <;> simp [pad, h]
    refine sigma_eq St hm _ _ fun b hb => ?_
    have hbm : b ∈ m := hm ▸ hb
    simp only [pad, dif_pos hbm, Option.get_some]
  right_inv := by
    intro p
    funext b
    change pad St (unpad St p).2 b = p b
    unfold pad unpad
    split
    next h => exact Option.some_get h
    next h => exact (Option.not_isSome_iff_eq_none.1 h).symm

/-! ## Absence of a coordinate versus absence of a reading -/

namespace Flatten

/-- One participant whose condition is itself optional (a reading that may be missing). -/
abbrev Reading := Option Bool

/-- Configurations: is the participant a member, and if so, its reading. -/
abbrev Cfg := Option Reading

/-- Flattening the two `Option` layers. -/
def flat : Cfg → Option Bool := Option.join

def nonMember : Cfg := none
def silentMember : Cfg := some none

theorem membership_open :
    Field.Underdetermined {c : Cfg | flat c = none} (fun c => c.isSome) :=
  ⟨nonMember, rfl, silentMember, rfl, by simp [nonMember, silentMember]⟩

end Flatten

/-! ## Regrouping -/

/-- Participants grouped by `g`: an assignment to all participants is an assignment, to each group, of an assignment to
its members. -/
def regroup {G : Type} (g : B → G) : (∀ b, St b) ≃ ∀ k : G, ∀ b : {b // g b = k}, St b where
  toFun x k b := x b
  invFun y b := y (g b) ⟨b, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext k ⟨b, hb⟩
    subst hb
    rfl

end Cascade.Organization.Sections
