import CascadeMemory.Form.Pres.ExposedParts

/-!
# A completion as a model of the organization of its presentation

A completion of a presentation assigns to each holder the leaves it owns (`leafModel`).  Under this assignment Harel's
meaning of the blob of a referent consists of the leaves of that referent (`means_leafModel_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres FinHigraph

/-- The leaves of `G` owned by a holder, assigned to the atomic blob that stands for the holder. -/
def leafModel (P : Pres) (G : Comp) : Fin (organization P).n → List ℕ := fun i =>
  if i.1 < P.refs.length then [] else G.leaves.filter fun a => G.owner a = some (P.refs.getD (i.1 - P.refs.length) 0)

theorem means_leafModel_iff {P : Pres} {G : Comp} (hG : P.Completes G) (X : Fin (organization P).n)
    (hX : X.1 < P.refs.length) (a : ℕ) :
    OrdMeans (organization P).H (leafModel P G) X (.atom a) ↔ a ∈ G.leaves ∧ P.den G (P.refs.getD X 0) a := by
  have flat : ∀ y, (organization P).H.partitioned y = false := fun y => by
    have : (organization P).H.labels y ⊆ [0] := fun c hc => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
      exact List.mem_singleton_self 0
    have h1 : ((organization P).H.labels y).length ≤ 1 := ((List.nodup_dedup _).subperm this).length_le
    exact decide_eq_false (by omega)
  rw [means_atom_iff_constituent_of_unpartitioned _ _ fun y _ => flat y]
  have key : ∀ Y : Fin (organization P).n, a ∈ leafModel P G Y ↔
      a ∈ G.leaves ∧ ∃ b, G.owner a = some b ∧ b ∈ (organization P).μ Y := fun Y => by
    by_cases h : Y.1 < P.refs.length <;> simp [leafModel, organization, h]
  constructor
  · rintro ⟨Y, hY, hs, ha⟩
    obtain ⟨hl, b, ho, hb⟩ := (key Y).1 ha
    have := (constituentOf_organization X b).1 ⟨Y, hY, hs, hb⟩
    rw [if_pos hX] at this
    exact ⟨hl, b, ho, this.2⟩
  · rintro ⟨hl, b, ho, hb⟩
    obtain ⟨Y, hY, hs, hm⟩ := (constituentOf_organization X b).2 (by rw [if_pos hX]; exact ⟨(hG.own a hl b ho).1, hb⟩)
    exact ⟨Y, hY, hs, (key Y).2 ⟨hl, b, ho, hm⟩⟩

end Cascade.Form.Pres
