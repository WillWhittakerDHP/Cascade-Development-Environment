import Mathlib

/-!
# B035: admitted-only messages need not compose

Two Boolean parts, admitted family `Γ = {(0,0),(1,1)}`, verdict `Q (a,b) = a`.
Each part alone may send a constant message: against every admitted partner, its two
states never need to be told apart (no exterior admits both).  Yet no decoder from the
pair of constant messages gives the verdict on `Γ`.  With inadmissibility kept as a
distinct outcome the two states of each part have different profiles, and the constant
message is not adequate.
-/

namespace B035.PromiseCut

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

/-- The two individually adequate constant messages do not jointly decide `Q` on `Γ`. -/
theorem const_pair_not_adequate :
    ¬ ∃ d : Unit → Unit → Bool, ∀ a b, Γ a b → d () () = Q a b := by
  rintro ⟨d, hd⟩
  have h0 := hd false false rfl
  have h1 := hd true true rfl
  simp [Q] at h0 h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- Marked profile: inadmissibility as a distinct outcome (`none`). -/
def markedProfile (a : Bool) : Bool → Option Bool :=
  fun b => if a = b then some (Q a b) else none

theorem markedProfile_injective : Function.Injective markedProfile := by
  intro a a' h
  have := congrFun h a
  cases a <;> cases a' <;> simp_all [markedProfile]

end B035.PromiseCut
