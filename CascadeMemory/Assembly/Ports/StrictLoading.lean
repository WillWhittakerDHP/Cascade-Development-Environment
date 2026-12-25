import CascadeMemory.Assembly.Ports.MonotoneRelations

/-!
# Connecting a member lowers a positive value strictly

By `connected_value_le`, connecting further nondecreasing members that admit value and flow zero does not raise a
nonnegative value.  A positive value falls if the supply and the members connected before each admit one flow at it, and
one of the added members draws only positive flows there (`connected_value_lt`).  Without the first condition the value
can stay: a supply that holds one value admits every flow at it (`held_value_kept`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {V I κ : Type*} [LinearOrder V] [Zero V] [Fintype κ] [AddCommMonoid I] [LinearOrder I]
  [IsOrderedCancelAddMonoid I] {W : Set (V × I)} {S : κ → Set (V × I)} {s s' : Set κ} {m m' : V × (κ → I)}

theorem connected_value_lt (hW : Nonincreasing W) (hS : ∀ k, Nondecreasing (S k)) (h0 : ∀ k, (0, 0) ∈ S k)
    (h : W.InjOn Prod.snd ∨ ∃ k ∈ s, (S k).InjOn Prod.snd) (hs : s ⊆ s') (hm : m ∈ Junction W (connected S s))
    (hm' : m' ∈ Junction W (connected S s')) (hv : 0 < m.1) (hW₁ : {i | (m.1, i) ∈ W}.Subsingleton)
    (hS₁ : ∀ k ∈ s, {i | (m.1, i) ∈ S k}.Subsingleton) {j : κ} (hj : j ∈ s' \ s)
    (hpos : ∀ i, (m.1, i) ∈ S j → 0 < i) : m'.1 < m.1 := by
  refine (connected_value_le hW hS h0 h hs hm hm' hv.le).lt_of_ne fun he => ?_
  have hW' : (m.1, ∑ k, m'.2 k) ∈ W := he ▸ hm'.1
  have hS' (k) (hk : k ∈ s') : (m.1, m'.2 k) ∈ S k := he ▸ (hm'.2 k).1 hk
  refine (Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩).ne (hW₁ hm.1 hW')
  · by_cases hk : k ∈ s
    · exact (hS₁ k hk ((hm.2 k).1 hk) (hS' k (hs hk))).le
    · rw [show m.2 k = 0 from (hm.2 k).2 hk]
      by_cases hk' : k ∈ s'
      · exact hS k _ (h0 k) _ (hS' k hk') hv
      · exact ((hm'.2 k).2 hk').ge
  · rw [show m.2 j = 0 from (hm.2 j).2 hj.2]
    exact hpos _ (hS' j hj.1)

omit [LinearOrder V] [Zero V] [LinearOrder I] [IsOrderedCancelAddMonoid I] in
theorem held_value_kept (E : V) (f : κ → V → I) :
    Junction {p | p.1 = E} (fun k => {p | p.2 = f k p.1}) = {(E, fun k => f k E)} := by
  ext ⟨v, q⟩
  simp only [Junction, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

end Cascade.Assembly.Ports
