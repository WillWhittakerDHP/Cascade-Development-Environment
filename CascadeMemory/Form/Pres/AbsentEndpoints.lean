import Form.Witness

/-!
# Routes and existence

A route question answered yes has an existing referent at each end, so in a situation where every referent at one end
is absent the question, asked without a presupposition, is answered no.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P : Pres} {G : Comp} {S T : List ℕ} {ℓ : ℕ}

theorem exists_of_ans (hG : P.Completes G) (h : P.Ans G S T ℓ) :
    (∃ x ∈ S, P.Exists G x) ∧ ∃ y ∈ T, P.Exists G y := by
  obtain ⟨a, c, -, ⟨⟨x, hx, ha⟩, hla⟩, ⟨⟨y, hy, hc⟩, hlc⟩, -⟩ := (RouteP.restrict hG.edges).1 h
  exact ⟨⟨x, hx, a, hla, ha⟩, y, hy, c, hlc, hc⟩

theorem qAns_route_of_absent (hG : P.Completes G) (v : Val)
    (h : (∀ x ∈ S, ¬ P.Exists G x) ∨ ∀ y ∈ T, ¬ P.Exists G y) :
    P.qAns G v .tt (.atom (.route S T ℓ)) = .no := by
  have : ¬ P.Ans G S T ℓ := fun ha => by
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := exists_of_ans hG ha
    exact h.elim (fun h => h x hx hx') fun h => h y hy hy'
  simp [qAns, Lf.holds, AHolds, this]

end Cascade.Form.Pres
