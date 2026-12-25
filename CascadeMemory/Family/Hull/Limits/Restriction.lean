import CascadeMemory.Family.Hull.ResponseSets

/-!
# The hull of a response field under restriction

With `exact_not_decided` and `decided_not_exact`, `exact_and_decided` and `not_exact_not_decided` show that all four
combinations of exact searches and decided restrictions occur.  Neither the hull of a family of response sets nor
its maximal members determine the same summary once a single situation is removed (`hull_does_not_update`,
`maxima_do_not_update`), nor does the hull determine whether some response then remains acceptable throughout.  For
the supports of a finite catalogue the hull does determine every single withdrawal
(`Cascade.Withdrawal.single_dies_iff`).
-/

set_option autoImplicit false

namespace Cascade.Family.Hull.Limits.Restriction
open _root_.Organization.Incidence _root_.Inquiry.Resolution ResponseSets

theorem exact_and_decided {M A : Type} (R : M → A → Prop) (m : M) :
    (up R {m} ∈ respField R {m} ∧ exImg R {m} ∈ respField R {m}) ∧ ((up R {m}).Nonempty ∨ exImg R {m} = ∅) := by
  have h : respField R {m} = {wholesOf R m} := Set.image_singleton
  rw [← sInter_respField, ← sUnion_respField, h]
  simpa using (Set.eq_empty_or_nonempty _).symm

theorem not_exact_not_decided :
    ¬ (up (Eq : Bool → Bool → Prop) Set.univ ∈ respField Eq Set.univ ∧
        exImg (Eq : Bool → Bool → Prop) Set.univ ∈ respField Eq Set.univ) ∧
      ¬ ((up (Eq : Bool → Bool → Prop) Set.univ).Nonempty ∨ exImg (Eq : Bool → Bool → Prop) Set.univ = ∅) := by
  have hu : up (Eq : Bool → Bool → Prop) Set.univ = ∅ := Set.eq_empty_of_forall_notMem fun a h =>
    Bool.not_ne_self a (h (Set.mem_univ (!a)))
  rw [hu]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, -, hm⟩ := h.1
    exact hm.subset (show m ∈ wholesOf Eq m from rfl)
  · rcases h with h | h
    · exact Set.not_nonempty_empty h
    · exact h.subset ⟨true, trivial, rfl⟩

theorem hull_does_not_update : ∃ F G : Set (Set Bool), hull F = hull G ∧
    F \ {{true}} ∈ mentionSome (fun S a => a ∈ S) ∧ G \ {{true}} ∉ mentionSome (fun S a => a ∈ S) ∧
    hull (F \ {{true}}) ≠ hull (G \ {{true}}) := by
  have hF : ({{false}, {true}} : Set (Set Bool)) \ {{true}} = {{false}} := by
    ext S; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, h ▸ by simp⟩⟩
  have h0 : (∅ : Set Bool) ∈ ({∅, {false}, {true}} : Set (Set Bool)) \ {{true}} :=
    ⟨by simp, (Set.singleton_ne_empty true).symm⟩
  refine ⟨{{false}, {true}}, {∅, {false}, {true}}, ?_, ?_, fun ⟨a, ha⟩ => ha ∅ h0, fun h => ?_⟩
  · refine Prod.ext (Set.ext fun b => ?_) (Set.ext fun b => ?_) <;> cases b <;> simp [hull]
  · rw [hF]; exact ⟨false, by simp⟩
  · have e : ⋂₀ (({{false}, {true}} : Set (Set Bool)) \ {{true}}) =
        ⋂₀ ({∅, {false}, {true}} \ {{true}}) := congrArg Prod.fst h
    rw [hF, Set.sInter_singleton] at e
    exact e.subset rfl ∅ h0

theorem maxima_do_not_update : ∃ F G : Set (Set Bool), {S | Maximal (· ∈ F) S} = {S | Maximal (· ∈ G) S} ∧
    {S | Maximal (· ∈ F \ {Set.univ}) S} ≠ {S | Maximal (· ∈ G \ {Set.univ}) S} := by
  have h0 : (∅ : Set Bool) ∉ ({Set.univ} : Set (Set Bool)) := Set.empty_ne_univ
  refine ⟨{Set.univ}, {Set.univ, ∅}, ?_, fun h => ?_⟩
  · have hm : ∀ F : Set (Set Bool), Set.univ ∈ F → {S | Maximal (· ∈ F) S} = {Set.univ} := fun F hF =>
      Set.ext fun S => ⟨fun h => Set.univ_subset_iff.1 (h.2 hF (Set.subset_univ S)),
        fun h => h ▸ ⟨hF, fun _ _ _ => Set.subset_univ _⟩⟩
    rw [hm _ rfl, hm _ (Set.mem_insert _ _)]
  · have : Maximal (· ∈ ({Set.univ} : Set (Set Bool)) \ {Set.univ}) ∅ := (Set.ext_iff.1 h ∅).2
      ⟨⟨.inr rfl, h0⟩, fun S hS _ => (hS.1.resolve_left hS.2).subset⟩
    exact this.1.2 this.1.1

end Cascade.Family.Hull.Limits.Restriction
