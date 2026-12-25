import CascadeMemory.Answer.Setting.SumScope
import CascadeMemory.Answer.Scope.Converse.PremiseFamilies

/-!
# Scope labels of a sum of settings locate the supports

If the catalogue of the question's summand is a premise-family catalogue, the scope label that the sum reports says
where the supports of the reply's exclusion lie, whenever the sum answers and no comparison run was refused, as in
`Cascade.Answer.Scope.Converse.label_iff`.  Nothing is asked of the catalogues of the other summands.
-/

set_option autoImplicit false

namespace Cascade.Answer.SettingSum

open Cascade.Answer.Scope.Converse

variable {ι : Type} [DecidableEq ι] {S : ι → Setting} [Repr ι] {name : String} {is : List ι}
  {complete : ∀ i, i ∈ is} {nodup : is.Nodup} [∀ i, DecidableEq (S i).A]

theorem sum_label_iff {C : ∀ i, Catalogue (S i)} {i : ι} (F : FamCat (S i) (C i)) {P : ∀ i, (S i).Policy}
    {q : (S i).Q} {tags : List Status} {a : Σ j, (S j).A} {r : Σ j, (S j).Id} {s : Scope (Σ j, (S j).Id) (Σ j, (S j).A)}
    (h : (sum S name is complete nodup).askWith P ⟨i, q⟩ = .answered a r)
    (hs : (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).scope = s)
    (hna : ∀ w, s ≠ .notAnalysed w) :
    ((s = .onlyWarranted ∨ s = .warranted) ↔ F.SuppIn q (warrantedSet tags)) ∧
      ((∃ b, s = .restsOnAdded b) ↔ ¬ F.SuppIn q (unaddedSet tags)) ∧
      ((∃ b, s = .dependsOnUnclassified b) ↔ ¬ F.SuppIn q (warrantedSet tags) ∧ F.SuppIn q (unaddedSet tags)) := by
  obtain ⟨a', r', h'⟩ : ∃ a' r', (S i).askWith (P i) q = .answered a' r' := by
    rw [sum_askWith] at h
    cases e : (S i).askWith (P i) q with
    | answered a' r' => exact ⟨a', r', rfl⟩
    | refused f => rw [e] at h; cases f <;> cases h
  have hl := sum_askScoped_scope (name := name) (complete := complete) (nodup := nodup) C P i q tags
  have key := label_iff F (tags := tags) h'
  rw [hs] at hl
  generalize (Setting.askScoped (C i) (P i) q tags).scope = s' at hl key
  cases hl with
  | notAnalysed w => exact absurd rfl (hna w)
  | _ => simpa using key (by simp)

end Cascade.Answer.SettingSum
