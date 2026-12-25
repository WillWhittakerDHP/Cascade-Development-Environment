import CascadeMemory.Agreement.ProfileTests.ClosedFamilies

/-!
# When an answer passes to the limit of the horizons

The profile of a state records which horizons of a decreasing sequence it lies in.  The family of profiles of
a set of states is closed, that is, contains every profile finitely matched in it, exactly when the set, if it meets
every horizon, contains a state in all of them (`isClosed_profiles_iff`).  So the image of the limit is the
intersection of the images of the horizons exactly when the profiles of each fibre are closed (`image_iInter_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.AnswerProfiles

open Set Agreement.ProfileTests Agreement.Rejoining.Reconstruction

open Classical in
theorem isClosed_profiles_iff {S : Type} {F : ℕ → Set S} (hF : Antitone F) (K : Set S) :
    IsClosed ((fun s n => decide (s ∈ F n)) '' K) ↔
      ((∀ n, (K ∩ F n).Nonempty) → (K ∩ ⋂ n, F n).Nonempty) := by
  rw [← closure_subset_iff_isClosed, ← hull_finite_eq_closure]
  constructor
  · intro h hn
    obtain ⟨s, hs, e⟩ := h (a := fun _ => true) fun u => by
      obtain ⟨s, hs, hu⟩ := hn (u.sup id)
      exact ⟨_, ⟨s, hs, rfl⟩, fun i hi => by simpa using hF (Finset.le_sup (f := id) hi) hu⟩
    exact ⟨s, hs, mem_iInter.2 fun n => by simpa using congrFun e n⟩
  · intro h p hp
    by_cases ht : ∀ n, p n = true
    · obtain ⟨s, hs, hL⟩ := h fun n => by
        obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hp {n}
        exact ⟨s, hs, by simpa [ht] using e n (by simp)⟩
      exact ⟨s, hs, funext fun n => by simpa [ht] using mem_iInter.1 hL n⟩
    · push Not at ht
      obtain ⟨n, hn⟩ := ht
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hp (Finset.range (n + 1))
      refine ⟨s, hs, funext fun m => ?_⟩
      obtain hm | hm := le_total m n
      · exact (e m (by simp; omega)).symm
      · obtain ⟨_, ⟨t, -, rfl⟩, e'⟩ := hp {n, m}
        have h1 := e n (by simp)
        have h2 := e' n (by simp)
        have h3 := e' m (by simp)
        have h4 := @hF n m hm s
        have h5 := @hF n m hm t
        simp_all

open Classical in
theorem image_iInter_eq_iff {S A : Type} {F : ℕ → Set S} (hF : Antitone F) (q : S → A) :
    q '' ⋂ n, F n = ⋂ n, q '' F n ↔ ∀ a, IsClosed ((fun s n => decide (s ∈ F n)) '' (q ⁻¹' {a})) := by
  have h (K : Set S) (a : A) : a ∈ q '' K ↔ (q ⁻¹' {a} ∩ K).Nonempty := by
    simp [Set.Nonempty, and_comm]
  simp only [isClosed_profiles_iff hF, ← h]
  exact ⟨fun e a ha => e ▸ mem_iInter.2 ha, fun e =>
    (image_iInter_subset _ _).antisymm fun a ha => e a (mem_iInter.1 ha)⟩

end Cascade.Inquiry.Horizons.AnswerProfiles
