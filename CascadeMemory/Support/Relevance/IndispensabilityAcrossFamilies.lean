import Cascade.Support
import Cascade.Substitution

/-!
# Indispensability as the family, the question and the laws vary

`Cascade.Substitution` settles one deletion `Γ ⊆ Rest` whose `Γ` determines the question.  Here:

* without determinacy, a nonempty `Γ` is indispensable for the full grammar iff it leaves the question open or
  there is a witness (`indispensable_univ_iff_or`); `Undetermined.indispensable` has no witness;
* when every `Γ i` of a class determines its question `q i`, one fact replaces all the deletions iff no situation
  of a `Rest i` shares its view with a member of any `Γ j` and answers `q i` otherwise than `Γ i` does
  (`replaced_across_iff`);
* for a family given by laws, a premise indispensable among the laws `C` stays so, in every grammar, when other
  laws are dropped (`indispensable_of_fewer_laws`); if `C` determines the question, it is indispensable for
  the full grammar iff the other laws of `C` all hold at both members of one witness pair, one member of
  which satisfies the premise too (`indispensable_law_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance
open Cascade.Answer Cascade.Substitution

variable {M V A P : Type} {v : M → V} {q : M → A}

theorem indispensable_univ_iff_or {Γ Rest : Set M} (hΓ : Γ ⊆ Rest) (hne : Γ.Nonempty) :
    Indispensable Set.univ Γ Rest v q ↔
      Field.Underdetermined Γ q ∨ ∃ s ∈ Rest, ∃ t ∈ Γ, v s = v t ∧ q s ≠ q t := by
  constructor
  · intro h
    by_cases hd : ∃ a, Field.Determined Γ q a
    · exact .inr ((indispensable_univ_iff hΓ hd.choose_spec).1 h)
    · obtain ⟨m, hm⟩ := hne
      refine .inl (by_contra fun hu => hd ⟨q m, ⟨m, hm⟩, fun s hs => by_contra fun e => hu ?_⟩)
      exact ⟨s, hs, m, hm, e⟩
  · rintro (hu | ⟨s, hs, t, ht, e, hq⟩)
    · refine (indispensable_iff hΓ hne).2 fun h => ?_
      obtain ⟨_, _, a, ha, _⟩ := h.answer
      exact Field.determined_not_underdetermined ha hu
    · exact indispensable_of_witness hΓ hs ht e hq

theorem Undetermined.indispensable (G : Set (Bool → Prop)) :
    Indispensable G (Set.univ : Set Bool) Set.univ id id ∧
      ¬ ∃ s ∈ (Set.univ : Set Bool), ∃ t ∈ (Set.univ : Set Bool), id s = id t ∧ id s ≠ id t :=
  ⟨indispensable_mono ((indispensable_univ_iff_or subset_rfl ⟨true, trivial⟩).2
    (.inl ⟨true, trivial, false, trivial, by decide⟩)), fun ⟨_, _, _, _, e, h⟩ => h e⟩

theorem replaced_across_iff {ι : Type} {B : ι → Type} {Γ Rest : ι → Set M} {q : ∀ i, M → B i}
    {a : ∀ i, B i} (hΓ : ∀ i, Γ i ⊆ Rest i) (hd : ∀ i, Field.Determined (Γ i) (q i) (a i)) :
    (∃ φ : V → Prop, ∀ i, (∀ t ∈ Γ i, φ (v t)) ∧ Field.Determined (withFact (Rest i) v φ) (q i) (a i)) ↔
      ∀ i j, ∀ s ∈ Rest i, ∀ t ∈ Γ j, v s = v t → q i s = a i := by
  constructor
  · rintro ⟨φ, h⟩ i j s hs t ht e
    exact (h i).2.2 s ⟨hs, e ▸ (h j).1 t ht⟩
  · intro h
    refine ⟨fun w => ∃ j, ∃ t ∈ Γ j, w = v t, fun i => ⟨fun t ht => ⟨i, t, ht, rfl⟩, ?_, ?_⟩⟩
    · exact (hd i).1.mono fun t ht => ⟨hΓ i ht, i, t, ht, rfl⟩
    · rintro s ⟨hs, j, t, ht, e⟩
      exact h i j s hs t ht e

section Laws
variable {base : Set M} {prem : P → M → Prop} {C C' : Set P} {p : P}

theorem indispensable_of_fewer_laws {G : Set (V → Prop)} (hC : C' ⊆ C)
    (h : Indispensable G (fam base prem C) (fam base prem (C \ {p})) v q) :
    Indispensable G (fam base prem C') (fam base prem (C' \ {p})) v q := by
  have hs := fam_anti (base := base) (prem := prem) hC
  refine ⟨fam_anti Set.diff_subset, h.2.1.mono hs, fun ⟨φ, hφ, a, ha⟩ => h.2.2 ?_⟩
  have hφ' : φ ∈ Entailed G (fam base prem C) v := ⟨hφ.1, fun s m => hφ.2 s (hs m)⟩
  exact ⟨φ, hφ', a, determined_of_subset ha
    (fun s m => ⟨fam_anti (Set.diff_subset_diff_left hC) m.1, m.2⟩)
    (h.2.1.mono (subset_withFact h.1 hφ'.2))⟩

theorem indispensable_law_iff {a : A} (hp : p ∈ C) (hd : Field.Determined (fam base prem C) q a) :
    Indispensable Set.univ (fam base prem C) (fam base prem (C \ {p})) v q ↔
      ∃ s ∈ base, ∃ t ∈ base, v s = v t ∧ q s ≠ q t ∧ prem p t ∧
        C \ {p} ⊆ {r | prem r s ∧ prem r t} := by
  rw [indispensable_univ_iff (fam_anti Set.diff_subset) hd]
  constructor
  · rintro ⟨s, hs, t, ht, e, hq⟩
    exact ⟨s, hs.1, t, ht.1, e, hq, ht.2 p hp, fun r hr => ⟨hs.2 r hr, ht.2 r hr.1⟩⟩
  · rintro ⟨s, hs, t, ht, e, hq, hpt, h⟩
    refine ⟨s, ⟨hs, fun r hr => (h hr).1⟩, t, ⟨ht, fun r hr => ?_⟩, e, hq⟩
    by_cases hrp : r = p
    · exact hrp ▸ hpt
    · exact (h ⟨hr, hrp⟩).2

end Laws

end Cascade.Support.Relevance
