import CascadeMemory.Assembly.Ports.Junctions

/-!
# Junctions of monotone relations

Port laws here are relations between a value and a flow, with no functional or continuity hypothesis.  A law is
`Nondecreasing` when a larger value never comes with a smaller flow; equivalently its states form a chain in the product
order (`nondecreasing_iff_isChain`), so the notion is symmetric in value and flow (`nondecreasing_swap_iff`).  It passes
from members to what they draw together (`nondecreasing_port`).

Of two junctions, the second has no larger value than a state of the first if, above that state's value, its members
draw at least as much as before and its supply gives no more, one of these comparisons being strict
(`value_le_of_draw_more`).
Hence:
* a junction of nondecreasing members with a nonincreasing supply has at most one value, if the supply or one member has
  no two values at one flow (`junction_value_unique`);
* connecting further nondecreasing members that admit value and flow zero moves the value towards zero
  (`connected_value_le`, `le_connected_value`);
* a value at which nothing is drawn in total lies between two of the references about which the members change sign
  (`exists_references`).
Some strictness is needed: laws that allow every value at zero flow leave the value free (`value_not_unique`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {V I κ : Type*} [LinearOrder V]

/-- A larger value never comes with a smaller flow. -/
def Nondecreasing [LE I] (S : Set (V × I)) : Prop := ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2

/-- A larger value never comes with a larger flow. -/
def Nonincreasing [LE I] (W : Set (V × I)) : Prop := ∀ p ∈ W, ∀ q ∈ W, p.1 < q.1 → q.2 ≤ p.2

theorem nondecreasing_iff_isChain [LinearOrder I] {S : Set (V × I)} : Nondecreasing S ↔ IsChain (· ≤ ·) S := by
  constructor
  · intro h p hp q hq _
    rcases lt_trichotomy p.1 q.1 with hv | hv | hv
    · exact .inl ⟨hv.le, h p hp q hq hv⟩
    · exact (le_total p.2 q.2).imp (fun hi => ⟨hv.le, hi⟩) fun hi => ⟨hv.ge, hi⟩
    · exact .inr ⟨hv.le, h q hq p hp hv⟩
  · intro h p hp q hq hv
    rcases h.total hp hq with hle | hle
    · exact hle.2
    · exact absurd hle.1 hv.not_ge

theorem nondecreasing_swap_iff [LinearOrder I] {S : Set (V × I)} :
    Nondecreasing (Prod.swap ⁻¹' S) ↔ Nondecreasing S := by
  constructor <;> intro h p hp q hq hv <;> by_contra! hi
  · exact (h q.swap hq p.swap hp hi).not_gt hv
  · exact (h q.swap hq p.swap hp hi).not_gt hv

variable [Fintype κ] [AddCommMonoid I]

theorem nondecreasing_port [PartialOrder I] [IsOrderedAddMonoid I] {S : κ → Set (V × I)}
    (hS : ∀ k, Nondecreasing (S k)) : Nondecreasing (port '' Junction Set.univ S) := by
  rintro _ ⟨m, ⟨-, hm⟩, rfl⟩ _ ⟨m', ⟨-, hm'⟩, rfl⟩ hv
  exact Finset.sum_le_sum fun k _ => hS k _ (hm k) _ (hm' k) hv

variable [LinearOrder I] [IsOrderedCancelAddMonoid I] {W W' : Set (V × I)} {S S' : κ → Set (V × I)}
  {m m' : V × (κ → I)}

theorem value_le_of_draw_more (hm' : m' ∈ Junction W' S')
    (hW : ∀ q ∈ W', m.1 < q.1 → q.2 ≤ ∑ k, m.2 k) (hS : ∀ k, ∀ q ∈ S' k, m.1 < q.1 → m.2 k ≤ q.2)
    (h : (∀ q ∈ W', m.1 < q.1 → q.2 ≠ ∑ k, m.2 k) ∨ ∃ k, ∀ q ∈ S' k, m.1 < q.1 → q.2 ≠ m.2 k) : m'.1 ≤ m.1 := by
  by_contra! hv
  have hle : ∀ k ∈ Finset.univ, m.2 k ≤ m'.2 k := fun k _ => hS k _ (hm'.2 k) hv
  have he : ∑ k, m.2 k = ∑ k, m'.2 k := (Finset.sum_le_sum hle).antisymm (hW _ hm'.1 hv)
  obtain h | ⟨k, h⟩ := h
  · exact h _ hm'.1 hv he.symm
  · exact h _ (hm'.2 k) hv ((Finset.sum_eq_sum_iff_of_le hle).1 he k (Finset.mem_univ k)).symm

theorem junction_value_unique (hW : Nonincreasing W) (hS : ∀ k, Nondecreasing (S k))
    (h : W.InjOn Prod.snd ∨ ∃ k, (S k).InjOn Prod.snd) (hm : m ∈ Junction W S) (hm' : m' ∈ Junction W S) :
    m.1 = m'.1 := by
  have key {m m'} (hm : m ∈ Junction W S) (hm' : m' ∈ Junction W S) : m'.1 ≤ m.1 :=
    value_le_of_draw_more hm' (fun q hq => hW _ hm.1 q hq) (fun k q hq => hS k _ (hm.2 k) q hq)
      (h.imp (fun h q hq hv e => hv.ne' (congrArg Prod.fst (h hq hm.1 e)))
        fun ⟨k, h⟩ => ⟨k, fun q hq hv e => hv.ne' (congrArg Prod.fst (h hq (hm.2 k) e))⟩)
  exact (key hm' hm).antisymm (key hm hm')

/-- The members in `s` keep their laws; the others draw nothing, whatever the value. -/
def connected (S : κ → Set (V × I)) (s : Set κ) (k : κ) : Set (V × I) := {p | (k ∈ s → p ∈ S k) ∧ (k ∉ s → p.2 = 0)}

section Connected
variable [Zero V] {s s' : Set κ}

theorem connected_value_le (hW : Nonincreasing W) (hS : ∀ k, Nondecreasing (S k)) (h0 : ∀ k, (0, 0) ∈ S k)
    (h : W.InjOn Prod.snd ∨ ∃ k ∈ s, (S k).InjOn Prod.snd) (hs : s ⊆ s') (hm : m ∈ Junction W (connected S s))
    (hm' : m' ∈ Junction W (connected S s')) (hv : 0 ≤ m.1) : m'.1 ≤ m.1 := by
  refine value_le_of_draw_more hm' (fun q hq => hW _ hm.1 q hq) (fun k q hq hlt => ?_)
    (h.imp (fun h q hq hv e => hv.ne' (congrArg Prod.fst (h hq hm.1 e)))
      fun ⟨k, hk, h⟩ => ⟨k, fun q hq hv e => hv.ne' (congrArg Prod.fst (h (hq.1 (hs hk)) ((hm.2 k).1 hk) e))⟩)
  by_cases hk : k ∈ s
  · exact hS k _ ((hm.2 k).1 hk) q (hq.1 (hs hk)) hlt
  · rw [show m.2 k = 0 from (hm.2 k).2 hk]
    by_cases hk' : k ∈ s'
    · exact hS k _ (h0 k) q (hq.1 hk') (hv.trans_lt hlt)
    · exact (hq.2 hk').ge

theorem le_connected_value (hW : Nonincreasing W) (hS : ∀ k, Nondecreasing (S k)) (h0 : ∀ k, (0, 0) ∈ S k)
    (h : W.InjOn Prod.snd ∨ ∃ k ∈ s, (S k).InjOn Prod.snd) (hs : s ⊆ s') (hm : m ∈ Junction W (connected S s))
    (hm' : m' ∈ Junction W (connected S s')) (hv : m.1 ≤ 0) : m.1 ≤ m'.1 :=
  connected_value_le (V := Vᵒᵈ) (I := Iᵒᵈ) (W := W) (S := S) (fun p hp q hq hlt => hW q hq p hp hlt)
    (fun k p hp q hq hlt => hS k q hq p hp hlt) h0 h hs hm hm' hv

end Connected

theorem exists_references [Nonempty κ] {r : κ → V}
    (hS : ∀ k, ∀ p ∈ S k, (r k < p.1 → 0 < p.2) ∧ (p.1 < r k → p.2 < 0)) (hm : m ∈ Junction {p | p.2 = 0} S) :
    ∃ i j, r i ≤ m.1 ∧ m.1 ≤ r j := by
  have h0 : ∑ k, m.2 k = 0 := hm.1
  have hi : ∃ i, r i ≤ m.1 := by
    by_contra! h
    exact (Finset.sum_neg (fun k _ => (hS k _ (hm.2 k)).2 (h k)) Finset.univ_nonempty).ne h0
  have hj : ∃ j, m.1 ≤ r j := by
    by_contra! h
    exact (Finset.sum_pos (fun k _ => (hS k _ (hm.2 k)).1 (h k)) Finset.univ_nonempty).ne' h0
  exact ⟨_, _, hi.choose_spec, hj.choose_spec⟩

omit [Fintype κ] [IsOrderedCancelAddMonoid I] in
theorem value_not_unique (v : V) :
    let W : Set (V × I) := {p | p.2 = 0}
    Nonincreasing W ∧ Nondecreasing W ∧ (v, fun _ : Unit => (0 : I)) ∈ Junction W fun _ => W :=
  ⟨fun _ hp _ hq _ => (hq.trans hp.symm).le, fun _ hp _ hq _ => (hp.trans hq.symm).le, by simp [Junction]⟩

end Cascade.Assembly.Ports
