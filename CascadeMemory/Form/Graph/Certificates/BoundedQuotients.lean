import CascadeMemory.Form.Graph.Certificates.QuotientWalks
import Cascade.Relational

/-!
# When a quotient network keeps bounded reachability

Identifying vertices along `f` keeps walks and their lengths (`QuotientWalks.nreach_zoom`), so it can only add bounded
verdicts. It adds none between classes exactly when every walk followed by an edge from the class it ends in can be
replaced, class to class, by a walk no longer than the two together (`push_reachLe_exact_iff`). This is
`Cascade.Relational.push_tc_exact_iff` with lengths. Between classes means that some members realize the route; for
every pair of members see `QuotientWalks.zoom_reachLe_exact_iff`.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

variable {V W : Type} (f : V → W) (E : V → V → Prop)

theorem push_reachLe_exact_iff :
    (∀ x y n, ReachLe (Relational.push f E) (f x) (f y) n →
        ∃ x' y', f x' = f x ∧ f y' = f y ∧ ReachLe E x' y' n) ↔
      ∀ m x y y' z, NReach E m x y → f y = f y' → E y' z →
        ∃ x' z', f x' = f x ∧ f z' = f z ∧ ReachLe E x' z' (m + 1) := by
  constructor
  · exact fun h m x y y' z hr hy e => h x z (m + 1)
      ⟨m + 1, le_rfl, nreach_succ_iff.2 ⟨f y, QuotientWalks.nreach_zoom hr, y', z, hy.symm, rfl, e⟩⟩
  · rintro h x y n ⟨k, hk, hr⟩
    suffices ∀ k c, NReach (Relational.push f E) k (f x) c → ∃ x' y', f x' = f x ∧ f y' = c ∧ ReachLe E x' y' k by
      obtain ⟨x', y', hx, hy, m, hm, hr⟩ := this k _ hr
      exact ⟨x', y', hx, hy, m, hm.trans hk, hr⟩
    intro k
    induction k with
    | zero => rintro _ rfl; exact ⟨x, x, rfl, rfl, 0, le_rfl, rfl⟩
    | succ k ih =>
      intro c hc
      obtain ⟨d, hd, y', z, hy', rfl, e⟩ := nreach_succ_iff.1 hc
      obtain ⟨x', y, hx, hy, m, hm, hr⟩ := ih d hd
      obtain ⟨x'', z', hx', hz, l, hl, hr⟩ := h m x' y y' z hr (hy.trans hy'.symm) e
      exact ⟨x'', z', hx'.trans hx, hz, l, by omega, hr⟩

end Cascade.Form.Graph.Certificates.TranslatedObservation
