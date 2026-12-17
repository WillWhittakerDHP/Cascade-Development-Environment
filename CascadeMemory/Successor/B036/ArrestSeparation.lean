import Mathlib

/-!
# Intervention-equivalent accounts that disagree about which barrier did the work

Two barriers on a route, each closed (`true`) or released (`false`). A cart enters and stops at
the first closed barrier it reaches. The two accounts differ only in the order of the barriers.
If all we observe in each fresh trial is whether the cart stops, the two accounts agree under
every choice of settings (every intervention on the barriers). With both barriers closed they
assign the arrest to different barriers. Hence no attribution computed from the stop profile
alone can track which barrier arrested the cart.
-/

namespace B036.ArrestSeparation

/-- The order in which the cart meets the barriers. -/
inductive Order | firstThenSecond | secondThenFirst
  deriving DecidableEq

/-- Barrier settings: `s 0`, `s 1`; `true` = closed. -/
abbrev Settings := Fin 2 → Bool

/-- Whether the cart stops: in either order, exactly when some barrier is closed. -/
def stops : Order → Settings → Bool
  | .firstThenSecond, s => s 0 || s 1
  | .secondThenFirst, s => s 1 || s 0

/-- Which barrier arrests the cart: the first closed barrier in route order. -/
def arrester : Order → Settings → Option (Fin 2)
  | .firstThenSecond, s => if s 0 then some 0 else if s 1 then some 1 else none
  | .secondThenFirst, s => if s 1 then some 1 else if s 0 then some 0 else none

/-- The stop profile of an account: its observable answer under every intervention. -/
def profile (o : Order) : Settings → Bool := stops o

theorem profile_eq : profile .firstThenSecond = profile .secondThenFirst := by
  funext s; simp [profile, stops, Bool.or_comm]

def bothClosed : Settings := fun _ => true

theorem arrester_differs :
    arrester .firstThenSecond bothClosed = some 0 ∧
    arrester .secondThenFirst bothClosed = some 1 := by
  decide

/-- No attribution read off the stop profile (whatever further function of the settings it uses)
agrees with the arresting barrier in both accounts. -/
theorem no_profile_attribution
    (crit : (Settings → Bool) → Settings → Option (Fin 2)) :
    ¬ (∀ o s, crit (profile o) s = arrester o s) := by
  intro h
  have h1 := h .firstThenSecond bothClosed
  have h2 := h .secondThenFirst bothClosed
  rw [profile_eq] at h1
  rw [h1] at h2
  have := arrester_differs
  rw [this.1, this.2] at h2
  exact absurd h2 (by decide)

/-- The disagreement is confined to occasions with both barriers closed: whenever at most one
barrier is closed, the two accounts name the same arrester. -/
theorem arrester_agree_unless_both (s : Settings) (h : ¬ (s 0 = true ∧ s 1 = true)) :
    arrester .firstThenSecond s = arrester .secondThenFirst s := by
  unfold arrester
  cases h0 : s 0 <;> cases h1 : s 1 <;> simp_all

end B036.ArrestSeparation
