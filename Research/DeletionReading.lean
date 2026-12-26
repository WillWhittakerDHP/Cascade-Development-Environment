import CascadeMemory.Family.UpperSets.MinimalMembers
import CascadeMemory.Form.Graph.FiniteEdits

set_option autoImplicit false

namespace DeletionReading

open Cascade.Family.UpperSets.MinimalMembers Cascade.Form.Graph.DirectedReach

theorem deletion_from_wellFounded {V : Type*} [Finite V] (G H : Graph V) :
    (∀ D, allConnected (keep G D) ↔ allConnected (keep H D)) ↔
      ∀ M, Minimal (fun M => M ≤ G ∧ allConnected M) M ↔ Minimal (fun M => M ≤ H ∧ allConnected M) M := by
  have mono : ∀ {M N : Graph V}, M ≤ N → allConnected M → allConnected N :=
    fun h hM u v => Relation.ReflTransGen.mono h _ _ (hM u v)
  have keep_le : ∀ {M N : Graph V}, M ≤ N → keep N M = M := fun h => by
    ext i j; exact ⟨And.right, fun hM => ⟨h i j hM, hM⟩⟩
  have up (G : Graph V) : IsUpperSet {D : Graph V | allConnected (keep G D)} :=
    fun _ _ h hD => mono (fun i j e => ⟨e.1, h i j e.2⟩) hD
  have e (G M : Graph V) : Minimal (· ∈ {D : Graph V | allConnected (keep G D)}) M ↔
      Minimal (fun M => M ≤ G ∧ allConnected M) M := by
    constructor
    · intro h
      have hk : allConnected (keep G (keep G M)) := mono (fun _ _ e => ⟨e.1, e⟩) h.prop
      have hG : M ≤ G := fun i j e => (h.le_of_le hk (fun _ _ e => e.2) i j e).1
      refine ⟨⟨hG, ?_⟩, fun N hN hle => h.le_of_le ?_ hle⟩
      · have := h.prop
        change allConnected (keep G M) at this
        rwa [keep_le hG] at this
      · change allConnected (keep G N)
        rw [keep_le hN.1]
        exact hN.2
    · intro h
      refine ⟨?_, fun N hN hle => ?_⟩
      · change allConnected (keep G M)
        rw [keep_le h.prop.1]
        exact h.prop.2
      · have hNG : N ≤ G := hle.trans h.prop.1
        change allConnected (keep G N) at hN
        rw [keep_le hNG] at hN
        exact h.le_of_le ⟨hNG, hN⟩ hle
  have : Finite (Graph V) := inferInstanceAs (Finite (V → V → Prop))
  have key := forall_mem_iff_iff_minimal (M := (Set.univ : Set (Graph V))) isLowerSet_univ
    wellFounded_lt.wellFoundedOn (up G) (up H)
  simp only [Set.mem_univ, true_imp_iff] at key
  exact key.trans (forall_congr' fun M => iff_congr (e G M) (e H M))

end DeletionReading
