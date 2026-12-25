import CascadeMemory.Abstraction.Bridges.Examples.HypothesisLimits
import Mathlib.Data.Fin.VecNotation

/-!
# Unmediated arcs, transitive reduction and strong components

The unmediated arcs between distinct vertices are the arcs common to all subrelations with the same reachability
(`adjUnmediated_iff_generating`). With the strong components as blocks every block is strong
(`blockStrong_of_components`), so `adjUnmediated_iff_coarse` applies to every arc between components. In a digraph with
cycles the unmediated arcs need not generate the reachability, neither between components (`components_twoCrossings`)
nor inside one: the complete digraph on three vertices has no unmediated arc (`triangle_not_adjUnmediated`), and a
3-cycle in it already generates its reachability (`cycle_generates_complete`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

variable {V β : Type*} {R : V → V → Prop} {u v : V}

theorem adjUnmediated_iff_generating (huv : u ≠ v) :
    AdjUnmediated R u v ↔ ∀ r ≤ R, ReflTransGen r = ReflTransGen R → r u v := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  constructor
  · rintro ⟨_, hR, h⟩ r hr he
    by_contra hn
    have h' : ReflTransGen r u v := he ▸ .single hR
    exact h (ReflTransGen.mono (fun a b hab => ⟨hr a b hab, by rintro ⟨rfl, rfl⟩; exact hn hab⟩) _ _ h')
  · refine fun H => ⟨huv, H R le_rfl rfl, fun h => (H (DelArc R u v) (fun _ _ h => h.1) ?_).2 ⟨rfl, rfl⟩⟩
    refine le_antisymm (ReflTransGen.mono fun _ _ h => h.1) (reflTransGen_closed fun a b hab => ?_)
    by_cases hd : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := hd; exact h
    · exact .single ⟨hab, hd⟩

theorem blockStrong_of_components {f : V → β}
    (hf : ∀ p q, f p = f q ↔ ReflTransGen R p q ∧ ReflTransGen R q p) (b : β) : BlockStrong R f b := by
  rintro p q rfl hq
  obtain ⟨hpq, hqp⟩ := (hf p q).1 hq.symm
  clear hq
  induction hpq with
  | refl => exact .refl
  | @tail a c hpa hac ih =>
    have hap := hqp.head hac
    exact (ih hap).tail ⟨hac, ((hf p a).2 ⟨hpa, hap⟩).symm, ((hf p c).2 ⟨hpa.tail hac, hqp⟩).symm⟩

theorem components_twoCrossings : let R : Fin 3 → Fin 3 → Prop := fun a b => a ≠ b ∧ a ≠ 2
    let f : Fin 3 → Fin 2 := ![0, 0, 1]
    (∀ p q, f p = f q ↔ ReflTransGen R p q ∧ ReflTransGen R q p) ∧ AdjUnmediated (Coarse R f) (f 0) (f 2) ∧
      ¬ AdjUnmediated R 0 2 ∧ ¬ AdjUnmediated R 1 2 ∧
      ∀ r ≤ R, ReflTransGen r = ReflTransGen R → r 0 2 ∨ r 1 2 := by
  intro R f
  have h2 : ∀ q, ReflTransGen R 2 q → q = 2 := fun q h => by
    obtain h | ⟨_, h, -⟩ := h.cases_head
    exacts [h.symm, absurd rfl h.2]
  refine ⟨fun p q => ⟨fun h => ?_, fun h => ?_⟩, adjUnmediated_of_no_third (by decide) (by decide) (by decide),
    not_adjUnmediated_of_steps (c := 1) (by decide) (by decide) (by decide),
    not_adjUnmediated_of_steps (c := 0) (by decide) (by decide) (by decide), fun r hr he => ?_⟩
  · have : p = q ∨ R p q ∧ R q p := by revert p q; decide
    obtain rfl | h := this
    exacts [⟨.refl, .refl⟩, ⟨.single h.1, .single h.2⟩]
  · by_cases hp : p = 2
    · subst hp; rw [h2 q h.1]
    · have hq : q ≠ 2 := by rintro rfl; exact hp (h2 p h.2)
      clear h; revert p q; decide
  · have h : ReflTransGen r 0 2 := he ▸ .single (by decide)
    obtain h | ⟨a, -, ha⟩ := h.cases_tail
    · exact absurd h (by decide)
    · have := hr a 2 ha
      fin_cases a
      exacts [.inl ha, .inr ha, absurd rfl this.1]

theorem cycle_generates_complete : ∀ a b : Fin 3, ReflTransGen (fun a b : Fin 3 => b = a + 1) a b := by
  intro a b
  have : b = a ∨ b = a + 1 ∨ b = a + 1 + 1 := by revert a b; decide
  obtain rfl | rfl | rfl := this
  exacts [.refl, .single rfl, .tail (.single rfl) rfl]

end Cascade.Abstraction.Bridges
