import CascadeMemory.Inquiry.ChangeVersusRevision.Boundaries
import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency

/-!
# When the present determines the effect of a ground that may conflict

A ground about the past may be inconsistent with the histories admitted, and is then not admitted but put in their
place: the present becomes a fallback `F`.  Over histories with past in `A₀`, the present determines the effect of such
a ground iff the ground is constant on the `A₀`-predecessors of each state, as for grounds that are only admitted, or
the ground leaves one present state whatever was admitted and `F` is that state (`present_sufficient_fallback_iff`).
The second case occurs without the first: when every state steps to `false` alone, the ground `{false}` is not constant
on the predecessors of `false` and yet leaves only the present `{false}` (`single_present_not_constant`).
For `reviseFB`, which falls back on every history with the past described, lawful or not, constancy alone is the
criterion (`present_sufficient_reviseFB_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open _root_.Organization.Incidence (exImg)

variable {W : Type}

open Classical in
theorem present_sufficient_fallback_iff (τ : W → W → Prop) (A₀ ψ F : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ → present H = present H' →
        (if (H ∩ before ψ).Nonempty then present (H ∩ before ψ) else F) =
          if (H' ∩ before ψ).Nonempty then present (H' ∩ before ψ) else F) ↔
      (∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) ∨ ∃ w', F = {w'} ∧ exImg τ (A₀ ∩ ψ) = {w'} := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hc => ?_
    simp only [constant_on_iff, not_forall] at hc
    obtain ⟨w', a, ha, b, hb, hab⟩ := hc
    obtain ⟨w, hw, v, hv, hwψ, hvψ⟩ : ∃ w ∈ A₀ ∩ pred τ w', ∃ v ∈ A₀ ∩ pred τ w', w ∈ ψ ∧ v ∉ ψ := by
      by_cases haψ : a ∈ ψ
      · exact ⟨a, ha, b, hb, haψ, fun hbψ => hab (iff_of_true haψ hbψ)⟩
      · exact ⟨b, hb, a, ha, by tauto, haψ⟩
    have hF : F = {w'} := by
      have := h {(w, w')} {(v, w')} (by simpa using ⟨hw.2, hw.1⟩) (by simpa using ⟨hv.2, hv.1⟩) (by simp [present])
      simpa [before, present, hwψ, hvψ, Set.singleton_inter_of_mem, Set.singleton_inter_of_notMem] using this.symm
    refine ⟨w', hF, Set.eq_singleton_iff_unique_mem.2 ⟨⟨w, ⟨hw.1, hwψ⟩, hw.2⟩, ?_⟩⟩
    rintro x' ⟨x, ⟨hx, hxψ⟩, hxx⟩
    have := h {(w, w'), (x, x')} {(v, w'), (x, x')}
      (by rintro _ (rfl | rfl); exacts [⟨hw.2, hw.1⟩, ⟨hxx, hx⟩])
      (by rintro _ (rfl | rfl); exacts [⟨hv.2, hv.1⟩, ⟨hxx, hx⟩]) (by simp [present, Set.image_insert_eq])
    rw [if_pos ⟨(x, x'), .inr rfl, hxψ⟩, if_pos ⟨(x, x'), .inr rfl, hxψ⟩] at this
    obtain ⟨p, ⟨rfl | rfl, hp⟩, e⟩ := this.subset ⟨(w, w'), ⟨.inl rfl, hwψ⟩, rfl⟩
    exacts [(hvψ hp).elim, e]
  · rintro (hc | ⟨w', rfl, hp⟩) H H' hH hH' e
    · have := (present_sufficient_on_grounds_iff τ A₀ {ψ}).2 (by simpa using hc) H H' hH hH' e ψ rfl
      have hn : (H ∩ before ψ).Nonempty ↔ (H' ∩ before ψ).Nonempty := by
        rw [← Set.image_nonempty (f := Prod.snd), ← Set.image_nonempty (f := Prod.snd) (s := H' ∩ _)]
        exact iff_of_eq (congrArg _ this)
      simp only [hn, this]
    · have key (H : Set (W × W)) (hH : H ⊆ lawful τ ∩ before A₀) :
          (if (H ∩ before ψ).Nonempty then present (H ∩ before ψ) else {w'}) = {w'} := by
        split_ifs with hn
        · refine (hn.image _).subset_singleton_iff.1 ?_
          rintro _ ⟨x, hx, rfl⟩
          exact hp.subset ⟨x.1, ⟨(hH hx.1).2, hx.2⟩, (hH hx.1).1⟩
        · rfl
      rw [key H hH, key H' hH']

theorem single_present_not_constant :
    (¬ ∀ w', Set.univ ∩ pred (fun _ v : Bool => v = false) w' ⊆ {false} ∨
        Set.univ ∩ pred (fun _ v : Bool => v = false) w' ∩ {false} = ∅) ∧
      exImg (fun _ v : Bool => v = false) (Set.univ ∩ {false}) = {false} := by
  refine ⟨fun h => ?_, by ext v; simp [exImg]⟩
  rcases h false with h | h
  · exact absurd (h ⟨trivial, rfl⟩ : true ∈ ({false} : Set Bool)) (by simp)
  · exact h.subset ⟨⟨trivial, rfl⟩, rfl⟩

theorem present_sufficient_reviseFB_iff (τ : W → W → Prop) (A₀ ψ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ → present H = present H' →
        present (reviseFB H (before ψ)) = present (reviseFB H' (before ψ))) ↔
      ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅ := by
  classical
  simp only [reviseFB, apply_ite present]
  refine (present_sufficient_fallback_iff τ A₀ ψ _).trans (or_iff_left_of_imp ?_)
  rintro ⟨w', hF, hp⟩ u
  obtain ⟨w, ⟨-, hw⟩, -⟩ := hp.superset rfl
  have (x : W) : x = w' := hF.subset ⟨(w, x), hw, rfl⟩
  exact .inl fun x _ => (this x).trans (this w).symm ▸ hw

end Cascade.Inquiry.ChangeVersusRevision
