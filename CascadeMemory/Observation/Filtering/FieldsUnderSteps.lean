import Cascade.Answer.Field
import CascadeMemory.Observation.Filtering.SetMembership

/-!
# How a field changes under unobserved steps

For every family drawn from `D`, a step gains no value of `q` exactly when no step from `D` changes `q`
(`field_post_subset_iff`), and loses none exactly when every state of `D` has a successor with its own value
(`field_subset_post_iff`).  With one family the values after any number of steps stay in `S` exactly when some set
containing the family and closed under the steps has its values in `S` (`fields_subset_iff_invariant`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open Cascade.Answer
open _root_.Organization.Incidence (exImg img_gc)

variable {M A : Type} {R : M → M → Prop} {q : M → A} {D : Set M}

theorem field_post_subset_iff :
    (∀ Γ ⊆ D, Field (exImg R Γ) q ⊆ Field Γ q) ↔ ∀ m ∈ D, ∀ m', R m m' → q m' = q m := by
  constructor
  · intro h m hm m' hr
    obtain ⟨_, rfl, e⟩ := h {m} (Set.singleton_subset_iff.2 hm) ⟨m', ⟨m, rfl, hr⟩, rfl⟩
    exact e.symm
  · rintro h Γ hΓ _ ⟨m', ⟨m, hm, hr⟩, rfl⟩
    exact ⟨m, hm, (h m (hΓ hm) m' hr).symm⟩

theorem field_subset_post_iff :
    (∀ Γ ⊆ D, Field Γ q ⊆ Field (exImg R Γ) q) ↔ ∀ m ∈ D, ∃ m', R m m' ∧ q m' = q m := by
  constructor
  · intro h m hm
    obtain ⟨m', ⟨_, rfl, hr⟩, e⟩ := h {m} (Set.singleton_subset_iff.2 hm) ⟨m, rfl, rfl⟩
    exact ⟨m', hr, e⟩
  · rintro h Γ hΓ _ ⟨m, hm, rfl⟩
    obtain ⟨m', hr, e⟩ := h m (hΓ hm)
    exact ⟨m', ⟨m, hm, hr⟩, e⟩

theorem fields_subset_iff_invariant {Γ : Set M} {S : Set A} :
    (∀ n, Field ((exImg R)^[n] Γ) q ⊆ S) ↔ ∃ I, Γ ⊆ I ∧ exImg R I ⊆ I ∧ Field I q ⊆ S := by
  constructor
  · refine fun h => ⟨⋃ n, (exImg R)^[n] Γ, Set.subset_iUnion (fun n => (exImg R)^[n] Γ) 0, ?_, ?_⟩
    · rintro m' ⟨m, hm, hr⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hm
      exact Set.mem_iUnion.2 ⟨n + 1, by rw [Function.iterate_succ_apply']; exact ⟨m, hn, hr⟩⟩
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hm
      exact h n ⟨m, hn, rfl⟩
  · rintro ⟨I, hΓ, hI, hS⟩ n
    refine (Field.mono (?_ : _ ⊆ I) q).trans hS
    induction n with
    | zero => exact hΓ
    | succ n ih => rw [Function.iterate_succ_apply']; exact ((img_gc R).monotone_l ih).trans hI

end Cascade.Observation.Filtering
