import CascadeMemory.Histories.JointReturns.UnavoidableCuts

/-!
# When every letter is shared

If every letter of the two words lies in both alphabets, as in a composition run by one clock, and the words agree on
their shared letters, they are equal and the only joint word realizing them is that word (`realizes_iff_of_all_shared`).
The four grades of a joint return then coincide: each holds exactly when the two state sequences repeat at the same two
positions (`grades_tfae_of_all_shared`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

variable {L X Y : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B] {u v : List L}

theorem realizes_iff_of_all_shared (hu : ∀ a ∈ u, A a ∧ B a) (hv : ∀ b ∈ v, A b ∧ B b)
    (hj : proj B u = proj A v) : u = v ∧ ∀ w, Realizes A B w u v ↔ w = u := by
  rw [proj_of_all B fun a h => (hu a h).2, proj_of_all A fun a h => (hv a h).1] at hj
  subst hj
  refine ⟨rfl, fun w => ⟨fun ⟨hw, h1, h2⟩ => ?_, ?_⟩⟩
  · have hA : ∀ a ∈ w, A a := fun a ha => (hw a ha).elim id fun hb =>
      (hv a (h2 ▸ (mem_proj B).2 ⟨ha, hb⟩)).1
    rw [← h1, proj_of_all A hA]
  · rintro rfl
    exact ⟨fun a h => .inl (hu a h).1, proj_of_all A fun a h => (hu a h).1, proj_of_all B fun a h => (hu a h).2⟩

theorem grades_tfae_of_all_shared (hu : ∀ a ∈ u, A a ∧ B a) (hv : ∀ b ∈ v, A b ∧ B b)
    (hj : proj B u = proj A v) (sA : ℕ → X) (sB : ℕ → Y) :
    [PossibleReturn A B u v sA sB, CertainReturn A B u v sA sB, CertainState A B u v sA sB,
      IdentifiedReturn A B u v sA sB, ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ u.length ∧ sA k₁ = sA k₂ ∧ sB k₁ = sB k₂].TFAE := by
  obtain ⟨rfl, hw⟩ := realizes_iff_of_all_shared A B hu hv hj
  have tA : ∀ k, proj A (u.take k) = u.take k := fun k => proj_of_all A fun a h => (hu a (List.mem_of_mem_take h)).1
  have tB : ∀ k, proj B (u.take k) = u.take k := fun k => proj_of_all B fun a h => (hu a (List.mem_of_mem_take h)).2
  have js : ∀ k ≤ u.length, jointState A B sA sB u k = (sA k, sB k) := fun k hk => by
    simp [jointState, tA, tB, hk]
  obtain ⟨g1, g2, g3⟩ := grades_chain A B (fun a h => (hu a h).1) (fun a h => (hu a h).2) rfl sA sB
  tfae_have 4 → 3 := g1
  tfae_have 3 → 2 := g2
  tfae_have 2 → 1 := g3
  tfae_have 1 → 5 := by
    rintro ⟨w, h, k₁, k₂, h12, hk, e⟩
    rw [(hw w).1 h] at hk e
    rw [js k₁ (by omega), js k₂ hk, Prod.mk.injEq] at e
    exact ⟨k₁, k₂, h12, hk, e⟩
  tfae_have 5 → 4 := by
    rintro ⟨k₁, k₂, h12, hk, eA, eB⟩
    refine ⟨(k₁, k₁), (k₂, k₂), Prod.lt_iff.2 (.inl ⟨h12, h12.le⟩), ⟨by omega, by omega⟩, ⟨hk, hk⟩, eA, eB,
      fun w h => ?_⟩
    rw [(hw w).1 h]
    exact ⟨⟨k₁, by omega, tA k₁, tB k₁⟩, ⟨k₂, hk, tA k₂, tB k₂⟩⟩
  tfae_finish

end Cascade.Histories.JointReturns.UnavoidableCuts
