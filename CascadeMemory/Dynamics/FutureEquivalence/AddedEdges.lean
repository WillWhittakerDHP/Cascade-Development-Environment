import CascadeMemory.Dynamics.FutureEquivalence.ComponentPartitions
import CascadeMemory.Language.ConsequenceSystems.ClosedSets

/-!
# Reachability after edges are added among some vertices

An edge `ab` added to a graph joins `u` and `v` iff they were joined, or `a` and `b` were joined one to each of them
(`reachable_sup_edge_iff`).

Let edges be added only between vertices of `S`.  Two graphs give the same reachability on `S` after every such addition
iff they give the same reachability on `S` before (`reachable_sup_congr_iff`).  For two given vertices `u` and `v` of
`S`, they agree on whether `u` reaches `v` after every such addition iff `u` reaches `v` in both, or in neither and they
have the same reachability on `S` (`reachable_sup_congr_pair_iff`).  If only some of the edges between vertices of `S`
can be added, less can suffice, even when the edges of both graphs are among them (`Limits.FewEdges.same_answers`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.AddedEdges

open SimpleGraph
open EdgeDeletion (reachable_sup_iff reachableSetoid_sup reachableSetoid_fromRel)
open Language.ConsequenceSystems (setoid_sup_pair_iff)
open Language.Identifications.DistributiveEncoding (pairSetoid)

variable {V : Type} {G H K : SimpleGraph V} {S : Set V} {a b u v : V}

theorem reachable_sup_edge_iff : (G ⊔ edge a b).Reachable u v ↔
    G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨ (G.Reachable u b ∧ G.Reachable a v) := by
  have e : edge a b = fromRel (pairSetoid a b) := by
    ext x y
    rw [edge_adj, fromRel_adj]
    change _ ↔ x ≠ y ∧ ((x = y ∨ x = a ∧ y = b ∨ x = b ∧ y = a) ∨ (y = x ∨ y = a ∧ x = b ∨ y = b ∧ x = a))
    grind
  change (G ⊔ edge a b).reachableSetoid u v ↔ _
  rw [reachableSetoid_sup, e, reachableSetoid_fromRel, setoid_sup_pair_iff]
  rfl

private theorem sup_of_joined (hK : ∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, G.Reachable x y → H.Reachable x y) (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G ⊔ K).Reachable u v) : (H ⊔ K).Reachable u v := by
  rw [reachable_sup_iff] at hr
  obtain ⟨m, hm, h1, h2⟩ : ∃ m ∈ S, (H ⊔ K).Reachable u m ∧ G.Reachable m v := by
    clear hv
    induction hr with
    | refl => exact ⟨u, hu, .refl _, .refl _⟩
    | tail _ h' ih =>
      obtain ⟨m, hm, h1, h2⟩ := ih
      rcases h' with h' | h'
      · exact ⟨m, hm, h1, h2.trans h'⟩
      · obtain ⟨hx, hy⟩ := hK _ _ h'
        exact ⟨_, hy, (h1.trans ((h m hm _ hx h2).mono le_sup_left)).trans (Adj.reachable (.inr h')), .refl _⟩
  exact h1.trans ((h m hm v hv h2).mono le_sup_left)

theorem reachable_sup_congr_iff :
    (∀ K : SimpleGraph V, (∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S) → ∀ u ∈ S, ∀ v ∈ S,
      ((G ⊔ K).Reachable u v ↔ (H ⊔ K).Reachable u v)) ↔
      ∀ a ∈ S, ∀ b ∈ S, (G.Reachable a b ↔ H.Reachable a b) :=
  ⟨fun h a ha b hb => by simpa using h ⊥ (by simp) a ha b hb, fun h _ hK _ hu _ hv =>
    ⟨sup_of_joined hK (fun x hx y hy => (h x hx y hy).1) hu hv,
      sup_of_joined hK (fun x hx y hy => (h x hx y hy).2) hu hv⟩⟩

theorem reachable_sup_congr_pair_iff (hu : u ∈ S) (hv : v ∈ S) :
    (∀ K : SimpleGraph V, (∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S) →
      ((G ⊔ K).Reachable u v ↔ (H ⊔ K).Reachable u v)) ↔
      G.Reachable u v ∧ H.Reachable u v ∨ ¬ G.Reachable u v ∧ ¬ H.Reachable u v ∧
        ∀ a ∈ S, ∀ b ∈ S, (G.Reachable a b ↔ H.Reachable a b) := by
  constructor
  · intro h
    have h0 : G.Reachable u v ↔ H.Reachable u v := by simpa using h ⊥ (by simp)
    by_cases hG : G.Reachable u v
    · exact .inl ⟨hG, h0.1 hG⟩
    have key {G H : SimpleGraph V}
        (h : ∀ K : SimpleGraph V, (∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S) →
          (G ⊔ K).Reachable u v → (H ⊔ K).Reachable u v)
        (hH : ¬ H.Reachable u v) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hr : G.Reachable a b) : H.Reachable a b := by
      by_contra hn
      -- join `u` to `x` and `y` to `v`
      have step {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hr : G.Reachable x y) (hn : ¬ H.Reachable x y) :
          H.Reachable u y ∨ H.Reachable x v := by
        have h1 := h (edge u x ⊔ edge y v) (fun p q hpq => by
          rcases hpq with hpq | hpq <;> rcases (edge_adj ..).1 hpq with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;>
            constructor <;> assumption)
        simp only [← sup_assoc, reachable_sup_edge_iff, Reachable.refl, true_and, and_true] at h1
        tauto
      rcases step ha hb hr hn with h1 | h1 <;> rcases step hb ha hr.symm (fun h => hn h.symm) with h2 | h2
      · exact hn (h2.symm.trans h1)
      · exact hH (h1.trans h2)
      · exact hH (h2.trans h1)
      · exact hn (h1.trans h2.symm)
    exact .inr ⟨hG, mt h0.2 hG, fun a ha b hb => ⟨key (fun K hK => (h K hK).1) (mt h0.2 hG) ha hb,
      key (fun K hK => (h K hK).2) hG ha hb⟩⟩
  · rintro (⟨h, h'⟩ | ⟨-, -, h⟩) K hK
    · exact iff_of_true (h.mono le_sup_left) (h'.mono le_sup_left)
    · exact reachable_sup_congr_iff.2 h K hK u hu v hv

namespace Limits.FewEdges

theorem same_answers :
    (∀ K ≤ edge (0 : Fin 3) 1 ⊔ edge 1 2, ((edge 1 2 ⊔ K).Reachable 0 1 ↔ (⊥ ⊔ K).Reachable 0 1)) ∧
      ¬ (edge (1 : Fin 3) 2).Reachable 0 1 ∧ (edge (1 : Fin 3) 2).Reachable 1 2 ∧
        ¬ (⊥ : SimpleGraph (Fin 3)).Reachable 1 2 := by
  have e (u v : Fin 3) : (edge (1 : Fin 3) 2).Reachable u v ↔ u = v ∨ (u = 1 ∧ 2 = v) ∨ (u = 2 ∧ 1 = v) := by
    rw [← bot_sup_eq (edge (1 : Fin 3) 2), reachable_sup_edge_iff]
    simp only [reachable_bot]
  have n : ¬ (edge (1 : Fin 3) 2).Reachable 0 1 := by rw [e]; decide
  refine ⟨fun K hK => ?_, n, by rw [e]; decide, by simp⟩
  by_cases h : K.Adj 0 1
  · exact iff_of_true (Adj.reachable (.inr h)) (Adj.reachable (.inr h))
  · have hK : K ≤ edge 1 2 := fun x y hxy => (hK hxy).resolve_left fun h' => by
      rcases (edge_adj ..).1 h' with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      exacts [h hxy, h hxy.symm]
    exact iff_of_false (fun r => n (r.mono (sup_le le_rfl hK))) fun r => n (r.mono (sup_le bot_le hK))

end Limits.FewEdges

end Cascade.Dynamics.FutureEquivalence.AddedEdges
