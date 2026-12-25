import CascadeMemory.Organization.CellScope.CellBlobCriterion
import CascadeMemory.Organization.CellScope.ClassesRead

/-!
# Filling undecided entries when a question reads cells

On class blobs only the entries of candidates matter (`entries_stable_iff`).  Off them, filling the entry of a listed
bearer that is no candidate can renumber the cells and change the verdict (`filling_moves_cell`).  The exact criterion
lets the undecided entries of every listed bearer vary, and holds for every question and for the fillings whose realized
signatures satisfy any condition `P` (`fillings_stable_iff`); with `P = (S.sigs <+: ·)` these are the fillings that keep
the cells of `S` in place.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

theorem fillings_stable_iff (D : ℕ → ℕ → Prop) (P : List (List Bool) → Prop) (S : Spec) (I : Input) (q : Question) :
    (∀ S', Completion D S S' → S'.bs = S.bs → P S'.sigs →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ↔
    ∀ T ⊆ Finset.range S.K ×ˢ S.bs.toFinset, (∀ e ∈ T, ¬ D e.1 e.2) → P (changeEntries S T).sigs →
      semanticAnswer { I with org := (changeEntries S T).org } q = semanticAnswer { I with org := S.org } q := by
  refine ⟨fun h T _ hT => h _ ⟨rfl, rfl, fun _ hb => hb, fun k b _ hD => ?_⟩ rfl, fun h S' hS hbs hP => ?_⟩
  · have : (k, b) ∉ T := fun hm => hT _ hm hD
    simp [changeEntries, this]
  · let T := (Finset.range S.K ×ˢ S.bs.toFinset).filter fun e => S'.cls e.1 e.2 ≠ S.cls e.1 e.2
    have hK : S'.K = S.K := by simp [Spec.K, hS.ks_eq]
    have hc (b) (hb : b ∈ S.bs) (j) (hj : j < S.K) : S'.cls j b = (changeEntries S T).cls j b := by
      cases h : S'.cls j b <;> cases h' : S.cls j b <;> simp [changeEntries, T, hj, hb, h, h']
    have hs : S'.sigs = (changeEntries S T).sigs := by
      rw [Spec.sigs, hbs, List.map_congr_left fun b hb => sigOf_congr (T1 := changeEntries S T) hK (hc b hb)]; rfl
    rw [← h T (Finset.filter_subset _ _) (fun e he hD => ?_) (hs ▸ hP), Organization.Atoms.semanticAnswer_eq,
      Organization.Atoms.semanticAnswer_eq]
    · exact semanticAnswerA_congrC fun k _ b _ => holds_congr_sigs (S₁ := changeEntries S T) hS.np_eq hS.ks_eq hs k
        (by rw [hbs]; rfl) (hc b)
    · have he := Finset.mem_filter.1 he
      exact he.2 (hS.cls_eq _ _ (by simpa using (Finset.mem_product.1 he.1).2) hD)

theorem filling_moves_cell :
    let S := Counterexamples.S2
    let gap k b := S.inPersp (S.ks.getD k 0) b = false
    let q : Question := ⟨.denotes (.d 0), .constituent 4 (.d 0)⟩
    (∀ k, ¬ gap k 10) ∧ ∃ S', Completion (fun k b => ¬ gap k b) S S' ∧ S'.bs = S.bs ∧
      semanticAnswer (single S 10) q = .determined .yes ∧
      semanticAnswer { single S 10 with org := S'.org } q = .determined .no := by
  intro S gap q
  let S' : Spec := ⟨1, [0], [11, 10], fun k _ => k == 0⟩
  have hg (k) : S.ks.getD k 0 = 0 := by cases k <;> simp [S, Counterexamples.S2]
  refine ⟨fun k => by simp only [gap, hg]; decide, S', ⟨rfl, rfl, fun _ h => h, fun k b hb hD => ?_⟩, rfl, ?_, ?_⟩
  · simp only [gap, hg] at hD
    rcases List.mem_pair.1 hb with rfl | rfl
    · exact absurd (by decide) hD
    · simp [S, S', Counterexamples.S2]
  · exact (semanticAnswer_single S).trans (congrArg _ (if_pos
      ((constituent_cell_iff S (j := 1) (by decide) 10).2 (by decide))))
  · exact (semanticAnswer_single S').trans (congrArg _ (if_neg
      (not_holds_of_n_le S' (k := .constituent 4) (by decide) 10)))

end Cascade.Organization.CellScope.Listing
