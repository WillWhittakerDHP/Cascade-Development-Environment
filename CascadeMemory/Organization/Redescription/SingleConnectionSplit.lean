import CascadeMemory.Organization.Redescription.LeafSplit

/-!
# A split that keeps the list of connections can change an answer

Each completion of the coarse presentation has a fine one with the same answers, in which every pair of leaves that lie
over a connection is joined (`MultiSection.lift_cover` for `multiSection`). A fine completion whose connections
correspond one to one to the coarse ones cannot always do this (`no_list_exact_fine_partner`). With one connection, into
the only leaf of the whole that is split, every leaf of that whole has an incoming connection; after the split it has
two leaves, and one connection does not reach both.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.LeafSplit

open _root_.Form _root_.Form.Pres Form.LeafClaim.PortionFormulas

theorem no_list_exact_fine_partner : ∃ (G : Comp) (ψ : QF), P0.Completes G ∧ (∀ x ∈ ψ.names, x ∈ V0) ∧
    (∀ w, ψ.holds P0 G w) ∧ ∀ (H : Comp) (p : ℕ → ℕ) (w : LVal), P1.Completes H →
      H.E.map (fun e => (p e.1, p e.2)) = G.E → ¬ ψ.holds P1 H w := by
  refine ⟨oneConnector, .alls 3 (.inFrom 1), (P0.completesB_iff _).mp (by decide), by decide, fun w a ha hd => ?_,
    fun H p w hH he h => ?_⟩
  · have : ∀ z ∈ oneConnector.leaves, P0.denB oneConnector 3 z = true → z = 100 := by decide
    exact ⟨(1, 100), by decide, P0.denB_iff.1 (by decide), (this a ha (P0.denB_iff.2 hd)).symm⟩
  · obtain ⟨a, ha, hda, b, hb, hdb, hab⟩ := (atLeastTwo_iff _ _).1 (fine_needs_two hH)
    obtain ⟨e, hE⟩ := List.length_eq_one_iff.1 (by simpa [oneConnector] using congrArg List.length he)
    obtain ⟨f, hf, -, rfl⟩ := h a ha hda
    obtain ⟨g, hg, -, rfl⟩ := h b hb hdb
    simp_all

end Cascade.Organization.Redescription.LeafSplit
