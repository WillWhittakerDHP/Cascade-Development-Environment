import CascadeMemory.Organization.Correspondence.JoinTranslation

/-!
# Where a universal law can fail after a translation

Let `h` send tuples to tuples and carry the conclusion of a law forward.  After the translation the law can fail only at
a *spurious* tuple of the new antecedent, one that no old antecedent tuple is sent to (`law_iff_at_spurious`).
`JoinTranslation.violation_spurious` is the case of the pair law and `edge_functional_image_iff` that of functionality.

* For a merge they are pairs of witnesses in one kernel class that no single witness completes
  (`push_join_eq_iff`), and for a composite they are pairs of middles sharing a coarse element
  (`Organization.Correspondence.transR_exact_iff_via`).
* For a graft, which adds leaves `k` below old nodes, `h` includes the old scheme.  The grafted scheme is not an
  image of the old one, yet the same criterion applies.  If no child lies in another source and a leaf is put below at
  most one node of each source, the common strict descendants of two nodes of one source that are not old are the leaves
  under an old node that is, or lies below, both nodes (`graft_common_descendant_iff`).

The criterion is about universal laws.  Merging two classes commutes with the join of membership with the total
relation, so that no tuple of that join is spurious, and can give a share of marked members that neither class had
(`pooling_shifts_rate`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.JoinTranslation
open Relation

theorem law_iff_at_spurious {T T' : Type*} {h : T → T'} {J : T → Prop} {J' C' : T' → Prop}
    (law : ∀ t, J t → C' (h t)) :
    (∀ t', J' t' → C' t') ↔ ∀ t', J' t' → (¬ ∃ t, h t = t' ∧ J t) → C' t' :=
  ⟨fun H t' hJ _ => H t' hJ,
    fun H t' hJ => by_contra fun hC => hC (H t' hJ fun ⟨t, e, ht⟩ => hC (e ▸ law t ht))⟩

/-- The child relation `child` with new leaves `k : K`, each put below the old nodes `a` with `att k a`. -/
def graft {N K : Type*} (child : N → N → Prop) (att : K → N → Prop) : N ⊕ K → N ⊕ K → Prop
  | .inl a, .inl b => child a b
  | .inl a, .inr k => att k a
  | .inr _, _ => False

section Graft
variable {N K S : Type*} {child : N → N → Prop} {att : K → N → Prop}

theorem tc_graft_iff {c : N} {x : N ⊕ K} : TransGen (graft child att) (.inl c) x ↔
    (∃ y, x = .inl y ∧ TransGen child c y) ∨ ∃ k a, x = .inr k ∧ att k a ∧ ReflTransGen child c a := by
  constructor
  · intro h
    induction h with
    | @single x h =>
      rcases x with y | k
      · exact .inl ⟨y, rfl, .single h⟩
      · exact .inr ⟨k, c, rfl, h, .refl⟩
    | @tail _ x _ h ih =>
      obtain ⟨y, rfl, hy⟩ | ⟨k, a, rfl, -⟩ := ih
      · rcases x with z | k
        · exact .inl ⟨z, rfl, hy.tail h⟩
        · exact .inr ⟨k, y, rfl, h, hy.to_reflTransGen⟩
      · exact h.elim
  · rintro (⟨y, rfl, h⟩ | ⟨k, a, rfl, ha, h⟩)
    · exact h.lift (p := graft child att) Sum.inl fun _ _ h => h
    · exact .tail' (h.lift (p := graft child att) Sum.inl fun _ _ h => h) ha

theorem graft_common_descendant_iff {src : N → S} (hs : ∀ a b, child a b → src a = src b)
    (hatt : ∀ k a b, att k a → att k b → src a = src b → a = b) {c d : N} (hcd : src c = src d) {x : N ⊕ K} :
    TransGen (graft child att) (.inl c) x ∧ TransGen (graft child att) (.inl d) x ↔
      (∃ y, x = .inl y ∧ TransGen child c y ∧ TransGen child d y) ∨
        ∃ k a, x = .inr k ∧ att k a ∧ ReflTransGen child c a ∧ ReflTransGen child d a := by
  have key : ∀ {a b}, ReflTransGen child a b → src a = src b := fun h => by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hs _ _ h)
  simp only [tc_graft_iff]
  constructor
  · rintro ⟨⟨y, rfl, h⟩ | ⟨k, a, rfl, ha, h⟩, ⟨y', e, h'⟩ | ⟨k', b, e, hb, h'⟩⟩ <;> cases e
    · exact .inl ⟨y, rfl, h, h'⟩
    · obtain rfl := hatt k a b ha hb ((key h).symm.trans (hcd.trans (key h')))
      exact .inr ⟨k, a, rfl, ha, h, h'⟩
  · rintro (⟨y, rfl, h, h'⟩ | ⟨k, a, rfl, ha, h, h'⟩)
    · exact ⟨.inl ⟨y, rfl, h⟩, .inl ⟨y, rfl, h'⟩⟩
    · exact ⟨.inr ⟨k, a, rfl, ha, h⟩, .inr ⟨k, a, rfl, ha, h'⟩⟩

end Graft

theorem pooling_shifts_rate :
    let I : Fin 4 → Bool → Prop := fun m t => t = decide (m = 0)
    let f : Bool → Unit := fun _ => ()
    let rate (E : Set (Fin 4)) : ℚ := ({0} ∩ E).ncard / E.ncard
    Exchange f I (fun (_ : Unit) _ => True) ∧ rate {m | I m true} = 1 ∧ rate {m | I m false} = 0 ∧
      rate {m | push f I m ()} = 1 / 4 := by
  intro I f rate
  have h1 : {m | I m true} = {0} := by ext m; simp [I]
  have h0 : {0} ∩ {m | I m false} = ∅ := by ext m; simp [I]
  have h2 : {m | push f I m ()} = Set.univ := by ext m; simp [push, I, f]
  refine ⟨fun _ _ t _ h _ _ => ⟨t, rfl, h, trivial⟩, ?_, ?_, ?_⟩
  · simp [rate, h1]
  · simp [rate, h0]
  · simp [rate, h2, Set.ncard_univ]

end Cascade.Organization.Correspondence.JoinTranslation
