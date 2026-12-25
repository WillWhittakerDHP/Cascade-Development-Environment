import Mathlib

/-!
# Admitted-only messages need not compose

Two Boolean parts, admitted family `Γ = {(0,0),(1,1)}`, verdict `Q (a,b) = a`.
Beside the full state of the other part, each part may send a constant message (`const_left_adequate`,
`const_right_adequate`).  Yet no decoder from the pair of constant messages gives the verdict on `Γ`
(`const_pair_not_adequate`).  With inadmissibility kept as a distinct outcome the two states of a part have
different profiles (`markedProfile_injective`).
-/

namespace Cascade.Form.Splits.PromiseCut

def Γ (a b : Bool) : Prop := a = b

def Q (a _b : Bool) : Bool := a

/-- A message for the first part is adequate on admitted pairs when some decoder reading
the message and the full partner state recovers `Q` on `Γ`. -/
def AdequateLeft {M : Type} (m : Bool → M) : Prop :=
  ∃ d : M → Bool → Bool, ∀ a b, Γ a b → d (m a) b = Q a b

def AdequateRight {M : Type} (m : Bool → M) : Prop :=
  ∃ d : Bool → M → Bool, ∀ a b, Γ a b → d a (m b) = Q a b

theorem const_left_adequate : AdequateLeft (fun _ : Bool => ()) :=
  ⟨fun _ b => b, by intro a b h; simp [Γ, Q] at *; exact h.symm⟩

theorem const_right_adequate : AdequateRight (fun _ : Bool => ()) :=
  ⟨fun a _ => a, by intro a b h; simp [Q]⟩

theorem const_pair_not_adequate :
    ¬ ∃ d : Unit → Unit → Bool, ∀ a b, Γ a b → d () () = Q a b := by
  rintro ⟨d, hd⟩
  have h0 := hd false false rfl
  have h1 := hd true true rfl
  simp [Q] at h0 h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- The response profile of `a` with inadmissibility as a distinct outcome (`none`). -/
def markedProfile (a : Bool) : Bool → Option Bool :=
  fun b => if a = b then some (Q a b) else none

theorem markedProfile_injective : Function.Injective markedProfile := by
  intro a a' h
  have := congrFun h a
  cases a <;> cases a' <;> simp_all [markedProfile]

end Cascade.Form.Splits.PromiseCut
