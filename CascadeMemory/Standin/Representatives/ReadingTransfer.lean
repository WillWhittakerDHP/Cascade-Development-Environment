import CascadeMemory.Standin.Representatives.WitnessFamilyLimits

/-!
# Witness families under strong and weak negation, and from a profile

A witness family for strong negation serves weak negation exactly when the inapplicable members make no new question
possible (`strong_witness_weak_iff`).  A witness family for weak negation serves strong negation exactly when the report
is false of all its members (`weak_witness_strong_iff`), and can fail to although the inapplicable members make no new
question possible (`weak_witness_not_strong`).  No function of the possibility profile alone yields a witness family of
every carrier with that profile (`no_witness_from_profile`).
-/

set_option autoImplicit false

namespace Cascade.Standin.Representatives.WitnessFamilies

open Set
open Cascade.Representatives (Poss)

section
variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q} {R : Report M} {G W : Set M}

theorem strong_witness_weak_iff (hW : Witness sat Qs (strongNeg R G) W) :
    Witness sat Qs (weakNeg R G) W ↔ ∀ q ∈ Qs, Poss sat (G ∩ R.un) q → Poss sat (strongNeg R G) q := by
  have hsub : strongNeg R G ⊆ weakNeg R G := inter_subset_inter_right _ subset_union_left
  rw [witness_iff (hW.1.trans hsub)]
  refine forall₂_congr fun q hq => ?_
  rw [hW.2 q hq]
  refine ⟨fun h ⟨x, hx, hxq⟩ => h ⟨x, ⟨hx.1, .inr hx.2⟩, hxq⟩, ?_⟩
  rintro h ⟨x, ⟨hG, hf | hu⟩, hxq⟩
  exacts [⟨x, ⟨hG, hf⟩, hxq⟩, h ⟨x, ⟨hG, hu⟩, hxq⟩]

theorem weak_witness_strong_iff (hW : Witness sat Qs (weakNeg R G) W) :
    Witness sat Qs (strongNeg R G) W ↔ W ⊆ R.fa :=
  ⟨fun h => h.1.trans inter_subset_right, fun h => (witness_iff (subset_inter (hW.1.trans inter_subset_left) h)).2
    fun q hq hp => (hW.2 q hq).2 (Poss.mono (inter_subset_inter_right _ subset_union_left) hp)⟩

end

/- One question, true of both members; `false` is reported false and `true` inapplicable. -/
theorem weak_witness_not_strong :
    let sat := fun (_ : Bool) (_ : Unit) => True
    ∃ R : Report Bool, (∀ q ∈ univ, Poss sat (univ ∩ R.un) q → Poss sat (strongNeg R univ) q) ∧
      Witness sat univ (weakNeg R univ) {true} ∧ ¬ Witness sat univ (strongNeg R univ) {true} := by
  refine ⟨⟨∅, {false}, {true}, by simp, by simp, by simp, by ext x; cases x <;> simp⟩,
    fun _ _ _ => ⟨false, by simp [strongNeg], trivial⟩, ?_, fun h => by simpa [strongNeg] using h.1 rfl⟩
  exact ⟨by simp [weakNeg], fun _ _ => ⟨fun _ => ⟨true, by simp [weakNeg], trivial⟩, fun _ => ⟨true, rfl, trivial⟩⟩⟩

open Examples.CapExample in
theorem no_witness_from_profile :
    ¬ ∃ f : (Fin 2 → Prop) → Set (Finset (Fin 2)), ∀ A, Witness sat univ A (f (Poss sat A)) := by
  rintro ⟨f, hf⟩
  have hp : Poss sat {{0, 1}} = Poss sat (G ∩ cap) := funext fun q => propext
    ((Limits.CapUndetermined.undetermined.1 q trivial).trans (cap_same_profile q trivial).symm)
  obtain ⟨x, hx, -⟩ := ((hf {{0, 1}}).2 0 trivial).2 ⟨_, rfl, by simp [sat]⟩
  have h2 := (hf (G ∩ cap)).1 (hp ▸ hx)
  exact top_not_in_cap ((hf {{0, 1}}).1 hx ▸ h2.2)

end Cascade.Standin.Representatives.WitnessFamilies
