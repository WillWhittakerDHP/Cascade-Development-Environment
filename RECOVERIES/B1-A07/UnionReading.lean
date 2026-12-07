import Cascade.Answer.Readings

/-!
# B1-A07: the union reading of §8.1 inside a reading space

Research Lean over Cascade 1.0.1 (not adopted).

The "union reading" pools every meaning within the contract at every stratum member; its field is,
by definition, the set of possible answers. Then:

* `possible_eq_iUnion`: when every stratum member has some meaning within its contract, the possible
  answers are exactly the union of the fields of the completion-relative readings (each possible answer
  is realized by a reading that uses its witness meaning at its witness member).
* `relative_eq_union_iff`: every completion-relative reading has the union reading's field iff the
  space is invariant. So the §8.1 failure of the union reading is exactly a failure of the §8.2
  criterion, and under invariance the union reading is harmless.
-/

namespace B1A07U
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

theorem possible_eq_iUnion {S : Space X Sig A} (hne : ∀ x, S.base x → ∃ σ, S.within x σ) :
    {a | S.Possible a} = ⋃ (M : X → Sig) (_ : S.Relative M), S.field M := by
  classical
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨x₀, hb₀, σ₀, hw₀, hc₀, he₀⟩
    let M : X → Sig := fun x =>
      if h : x = x₀ then σ₀ else if hb : S.base x then Classical.choose (hne x hb) else σ₀
    have hM : S.Relative M := by
      intro x hb
      by_cases h : x = x₀
      · subst h; simp only [M, dif_pos rfl]; exact hw₀
      · simp only [M, dif_neg h, dif_pos hb]; exact Classical.choose_spec (hne x hb)
    refine ⟨M, hM, ?_⟩
    rw [field_mem_iff]
    refine ⟨x₀, hb₀, ?_, ?_⟩
    · simp only [M, dif_pos rfl]; exact hc₀
    · simp only [M, dif_pos rfl]; exact he₀
  · rintro ⟨M, hM, ha⟩
    exact possible_of_mem hM ha

theorem relative_eq_union_iff {S : Space X Sig A} :
    (∀ M, S.Relative M → S.field M = {a | S.Possible a}) ↔ S.Invariant := by
  constructor
  · intro h M M' hM hM'
    rw [h M hM, h M' hM']
  · intro hi M hM
    exact field_eq_possible hi hM

end B1A07U
