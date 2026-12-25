import CascadeMemory.Organization.Occurrence.PairwiseShadow

/-!
# One leaf in a joint supply, and one occurrence

Asking that one leaf stand in a joint relation with `b` and `c` together is stronger than asking that one leaf stand in
it with `b`, and with `c`, in possibly different occurrences; that in turn is stronger than asking for a leaf with `b`
and a leaf with `c` (`Form.LeafClaim.holds_shared_imp_independent`).  The first two agree for the leaves of every holder
exactly when the companions of each leaf combine freely.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.PairwiseShadow

variable {A B C : Type}

theorem shared_leaf_suffices_iff (R : A → B → C → Prop) :
    (∀ (U : Set A) b c, (∃ a ∈ U, R a b c) ↔ ∃ a ∈ U, (shadow R).ab a b ∧ (shadow R).ac a c) ↔
      ∀ a b c, (shadow R).ab a b → (shadow R).ac a c → R a b c := by
  refine ⟨fun h a b c hb hc => ?_, fun h U b c => exists_congr fun a => and_congr_right fun _ =>
    ⟨fun r => ⟨⟨c, r⟩, ⟨b, r⟩⟩, fun r => h a b c r.1 r.2⟩⟩
  simpa using (h {a} b c).2 ⟨a, rfl, hb, hc⟩

theorem shared_leaf_not_joint : ∃ R : Unit → Bool → Bool → Prop,
    (∃ a, (shadow R).ab a false ∧ (shadow R).ac a true) ∧ ¬ ∃ a, R a false true :=
  ⟨fun _ b c => b = c, ⟨(), ⟨false, rfl⟩, ⟨true, rfl⟩⟩, by simp⟩

end Cascade.Organization.Occurrence.PairwiseShadow
