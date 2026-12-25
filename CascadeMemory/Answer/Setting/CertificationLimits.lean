import Cascade.Answer.Setting

/-!
# What a route's certificate and a covering claim leave open

A correctness relation that ignores part of an answer certifies any value of that part.  A route that declines every
question at an allowance covers every question, so coverage does not imply that any question is answered.
-/

set_option autoImplicit false

namespace Cascade.Answer

theorem exists_route_of_same_part {ι Q α β : Type} {C : Q → α → Prop} (r : Route ι Q α C) (π : α → β)
    (hC : ∀ q a a', π a = π a' → (C q a ↔ C q a')) (e : Q → RouteOut α)
    (he : ∀ q a, e q = .answer a → ∃ b, r.exec q = .answer b ∧ π b = π a) :
    ∃ r' : Route ι Q α C, r'.id = r.id ∧ r'.Pre = r.Pre ∧ r'.cls = r.cls ∧ r'.exec = e :=
  ⟨{ r with
      exec := e
      agree := fun q a hp h =>
        let ⟨b, hb, hπ⟩ := he q a h
        (hC q b a hπ).1 (r.agree q b hp hb) }, rfl, rfl, rfl, rfl⟩

theorem exists_covered_never_answered : ∃ (S : Setting) (r : S.Id), Nonempty S.Q ∧ S.routes = [r] ∧
    (∀ p q, S.CoversAt p r q) ∧ (∀ p q a r', S.askWith p q ≠ .answered a r') ∧
    ∀ q p r', ¬ S.AnswersAt p r' q := by
  let R : Route Unit Nat Bool fun _ _ => True :=
    ⟨(), fun _ => True, fun _ => true, fun _ _ => trivial, fun _ => .decline (.resource "nothing" 0),
      fun _ _ _ _ => trivial⟩
  let S : Setting :=
    { name := "never", Q := Nat, A := Bool, Correct := fun _ _ => True, Id := Unit, routes := [()]
      routes_complete := fun _ => by simp
      info := fun _ => ⟨"", "", ``Nat, ``Nat, "", "", "", false⟩
      Policy := Unit, default := (), validate := fun _ => none, registry := fun _ => [R]
      distinct := fun _ => by simp }
  have hn : ∀ p q a r', S.askWith p q ≠ .answered a r' := by
    rintro p q a r' h
    cases h
  refine ⟨S, (), ⟨(0 : Nat)⟩, rfl, fun p q => ⟨rfl, R, by simp [S], rfl, rfl, fun d hd => ?_⟩, hn, fun q p r' h => ?_⟩
  · cases hd; rfl
  · obtain ⟨a, n, e⟩ := h.reply
    exact hn _ _ _ _ e

end Cascade.Answer
