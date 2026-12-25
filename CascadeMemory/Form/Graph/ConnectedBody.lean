import CascadeMemory.Form.LeafClaim.SupportOverTime
import Form.JointLimits
import Form.LeafClaimCases

/-!
# A route through a body whose bearers are not identified

If the installed bearers of one body are joined through installed bearers and all installed bearers belong to one body,
then an arrival at some bearer and a departure from some bearer give a route through (`Installation.route`).  They leave
open whether the arriving bearer is also the departing one, which bearer joins, and whether there is only one
(`Installation.bearers_open`).  With only one of the two premises the route can be missing
(`Installation.premises_needed`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph

open Relation

/-- Steps between points, the points at which a bearer is installed, and the body each belongs to. -/
structure Installation (V B : Type*) where
  step : V → V → Prop
  installed : V → Prop
  body : V → B

namespace Installation

variable {V B : Type*} (r : Installation V B)

/-- Any two installed bearers of one body are joined by a path, possibly of length zero, through installed bearers. -/
def PartLaw : Prop := ∀ b b', r.installed b → r.installed b' → r.body b = r.body b' →
  ReflTransGen (fun x y => r.step x y ∧ r.installed y) b b'

/-- All installed bearers belong to one body. -/
def OneBody : Prop := ∀ b b', r.installed b → r.installed b' → r.body b = r.body b'

/-- Some installed bearer is entered from `s`, and some installed bearer leads to `t`. -/
def Ends (s t : V) : Prop := (∃ b, r.installed b ∧ r.step s b) ∧ ∃ b, r.installed b ∧ r.step b t

variable {r}

theorem route {s t : V} (law : r.PartLaw) (one : r.OneBody) (h : r.Ends s t) : TransGen r.step s t := by
  obtain ⟨⟨b, hb, e⟩, b', hb', e'⟩ := h
  exact .tail' (.head e (ReflTransGen.mono (fun _ _ h => h.1) _ _ (law b b' hb hb' (one b b' hb hb')))) e'

/-- Ends `0` and `3`, possible bearers `1` and `2`. -/
private def ex (es : List (Fin 4 × Fin 4)) (bs : List (Fin 4)) (body : Fin 4 → Bool) : Installation (Fin 4) Bool :=
  ⟨fun x y => (x, y) ∈ es, (· ∈ bs), body⟩

private theorem ex_law {es bs body} (h : ∀ b ∈ bs, ∀ b' ∈ bs, body b = body b' → b = b' ∨ (b, b') ∈ es) :
    (ex es bs body).PartLaw := fun b b' hb hb' e =>
  (h b hb b' hb' e).elim (fun h => h ▸ .refl) fun h => .single ⟨h, hb'⟩

theorem bearers_open :
    let F : Set (Installation (Fin 4) Bool) := {r | r.PartLaw ∧ r.OneBody ∧ r.Ends 0 3}
    let Mixed := fun φ : Installation (Fin 4) Bool → Prop => (∃ r ∈ F, φ r) ∧ ∃ r ∈ F, ¬ φ r
    Mixed (fun r => ∃ b, r.installed b ∧ r.step 0 b ∧ r.step b 3) ∧
      Mixed (fun r => r.installed 1 ∧ r.step 0 1 ∧ r.step 1 3) ∧
      Mixed (fun r => ∃ b, ∀ b', r.installed b' ↔ b' = b) := by
  intro F Mixed
  have h1 : ex [(0, 1), (1, 3)] [1] (fun _ => true) ∈ F :=
    ⟨ex_law (by decide), fun _ _ _ _ => rfl, by unfold Ends ex; decide⟩
  have h2 : ex [(0, 2), (2, 3)] [2] (fun _ => true) ∈ F :=
    ⟨ex_law (by decide), fun _ _ _ _ => rfl, by unfold Ends ex; decide⟩
  have h3 : ex [(0, 2), (2, 1), (1, 2), (1, 3)] [1, 2] (fun _ => true) ∈ F :=
    ⟨ex_law (by decide), fun _ _ _ _ => rfl, by unfold Ends ex; decide⟩
  refine ⟨⟨⟨_, h1, ?_⟩, _, h3, ?_⟩, ⟨⟨_, h1, ?_⟩, _, h2, ?_⟩, ⟨_, h1, ?_⟩, _, h3, ?_⟩ <;> dsimp only [ex] <;> decide

theorem premises_needed :
    (∃ r : Installation (Fin 4) Bool, r.OneBody ∧ r.Ends 0 3 ∧ ¬ TransGen r.step 0 3) ∧
      ∃ r : Installation (Fin 4) Bool, r.PartLaw ∧ r.Ends 0 3 ∧ ¬ TransGen r.step 0 3 := by
  have no body : ¬ TransGen (ex [(0, 1), (2, 3)] [1, 2] body).step 0 3 := fun h => by
    suffices ∀ y, TransGen (ex [(0, 1), (2, 3)] [1, 2] body).step 0 y → y = 1 from absurd (this 3 h) (by decide)
    intro y h
    induction h with
    | single h => simpa [ex] using h
    | tail _ h ih => subst ih; simp [ex] at h
  exact ⟨⟨_, fun _ _ _ _ => rfl, by unfold Ends ex; decide, no fun _ => true⟩,
    _, ex_law (by decide), by unfold Ends ex; decide, no (· == 1)⟩

end Installation
end Cascade.Form.Graph
