import Cascade.Answer.Contract
import Form.Distance
import Form.Generated
import Cascade.Language.Identifications
import Cascade.Assembly

/-!
# Separating inferences for the senses of "route agreement" (lexicographer trial)

Sense A: `Cascade.Answer.Route.agree` (one procedure is sound for `Correct` under `Pre`).
Sense B: `Cascade.Agreement.Agree (Form.Pres.routeObs P) G H` (two completions answer every
bounded route question alike).
Sense C: `Cascade.Assembly.route_agree` (a listed computation agrees with `Cascade.Listed.eval`
on the joint list, up to `Cascade.Listed.Agree`).
-/

open Cascade.Answer

namespace LexTrial

/-! ## A1. Sense A does not give agreement between two routes when `Correct` is not functional -/

/-- A non-functional correctness relation: any answer at most the question is correct. -/
def LeC (q a : Nat) : Prop := a ≤ q

def r0 : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .answer 0
  agree := fun q a _ h => by cases h; exact Nat.zero_le q

def rSelf : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => .answer q
  agree := fun q a _ h => by cases h; exact Nat.le_refl q

/-- Both routes carry a proof of "route agreement" (sense A), yet they answer the same
question differently. -/
theorem senseA_not_crossRoute :
    r0.exec 1 = .answer 0 ∧ rSelf.exec 1 = .answer 1 ∧ (0 : Nat) ≠ 1 :=
  ⟨rfl, rfl, by decide⟩

/-- With a functional relation the cross-route step is valid: it is `answers_agree`, and it
needs the functionality hypothesis, not route agreement alone. -/
theorem senseA_crossRoute_of_functional {ι Q α : Type} {C : Q → α → Prop}
    (hfun : ∀ q a b, C q a → C q b → a = b) {r r' : Route ι Q α C} {q : Q} {a b : α}
    (hc : r.cls q = true) (h : r.exec q = .answer a)
    (hc' : r'.cls q = true) (h' : r'.exec q = .answer b) : a = b :=
  hfun q a b (r.sound hc h) (r'.sound hc' h')

/-! ## A2. Sense A does not give that the route answers -/

/-- A route that always declines carries a (vacuous) proof of route agreement. -/
def rDecline : Route Unit Nat Nat (fun _ _ => False) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .decline (.outsideClass "never answers")
  agree := fun _ _ _ h => by cases h

theorem senseA_not_answers : ∀ q a, rDecline.exec q ≠ .answer a := by
  intro q a h; cases h

/-! ## B. Sense B is an equivalence on completions, stops at route questions -/

/-- Transitivity: valid under sense B (a relation between completions); sense A is a property of
one route and has no such step. -/
theorem senseB_trans {P : Form.Pres} {G H K : Form.Comp}
    (h₁ : Cascade.Agreement.Agree (Form.Pres.routeObs P) G H)
    (h₂ : Cascade.Agreement.Agree (Form.Pres.routeObs P) H K) :
    Cascade.Agreement.Agree (Form.Pres.routeObs P) G K :=
  (Cascade.Agreement.agree_equivalence _).trans h₁ h₂

/-- What sense B licenses: substituting one completion for the other in any bounded route
question. -/
theorem senseB_substitute {P : Form.Pres} {G H : Form.Comp}
    (h : Cascade.Agreement.Agree (Form.Pres.routeObs P) G H) (S T : List Nat) (ℓ : Nat) :
    P.Ans G S T ℓ ↔ P.Ans H S T ℓ :=
  Form.Pres.agree_route_iff.1 h S T ℓ

/-- What sense B does not license: homomorphic equivalence, nor the generated identification. -/
theorem senseB_not_identity :
    (∃ (P : Form.Pres) (G H : Form.Comp), Cascade.Agreement.Agree (Form.Pres.routeObs P) G H ∧
        ¬ Cascade.Language.Completions.HomEq P G H) ∧
    (∃ (P : Form.Pres) (G H : Form.Comp), Cascade.Agreement.Agree (Form.Pres.routeObs P) G H ∧
        ¬ P.Generated G H) :=
  ⟨⟨_, _, _, Cascade.Language.Completions.Middle.route_agree_not_homEq⟩,
   ⟨_, _, _, Form.Pres.TwoLoops.route_agree_not_generated⟩⟩

/-! ## Correspondence: the sense-B decider packaged as a sense-A route -/

/-- Questions: pairs of structures for a fixed presentation. Correct answer: `b = true` iff the
two route-agree (sense B). -/
def RouteAgreeCorrect (P : Form.Pres) (q : Form.Comp × Form.Comp) (b : Bool) : Prop :=
  (b = true ↔ Cascade.Agreement.Agree (Form.Pres.routeObs P) q.1 q.2)

/-- `Form.Pres.routeAgree?` as a certified route: its sense-A "route agreement" field is exactly
the correctness of the sense-B decider (`routeAgree?_eq_some`). -/
def routeAgreeRoute (P : Form.Pres) : Route Unit (Form.Comp × Form.Comp) Bool (RouteAgreeCorrect P) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => match P.routeAgree? q.1 q.2 with
    | some b => .answer b
    | none => .decline (.outsideClass "containment unsound or not completions")
  agree := fun q a _ h => by
    split at h
    · next b hb =>
      cases h
      exact ((Form.Pres.routeAgree?_eq_some (P := P)).1 hb).2.2.2
    · cases h

/-- The correspondence preserves what passages use from sense B: an answer `true` of this route
is route agreement of the two completions, so `senseB_substitute` applies to it. -/
theorem routeAgreeRoute_true {P : Form.Pres} {G H : Form.Comp}
    (h : (routeAgreeRoute P).exec (G, H) = .answer true) :
    Cascade.Agreement.Agree (Form.Pres.routeObs P) G H :=
  ((routeAgreeRoute P).sound rfl h).1 rfl

/-! ## C. Sense C is total and exact against the listed evaluator, with no hypothesis -/

theorem senseC_total {X Y I A : Type} [DecidableEq I] [DecidableEq A]
    (xs : List X) (ys : List Y) (ι : X → I) (κ : Y → I) (i : X → Bool) (o : Y → Bool) (q : X → A) :
    Cascade.Listed.Agree (Cascade.Assembly.route xs ys ι κ i o q)
      (Cascade.Listed.eval (Cascade.Assembly.jointList xs ys ι κ i o) (fun p => q p.1)) :=
  Cascade.Assembly.route_agree xs ys ι κ i o q

end LexTrial
