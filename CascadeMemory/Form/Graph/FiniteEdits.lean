import CascadeMemory.Form.Graph.DirectedReach
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Finite words of edits, and what deletions reveal

On a finite carrier every overlay is a finite word of single additions and every mask a finite word of single
deletions (`exists_words`). There, two networks give the same answer to "is the whole strongly connected?" after every
deletion exactly when they have the same minimal strongly connected spanning subnetworks (`deletion_answers_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.DirectedReach

variable {V : Type*}

theorem run_eq_overlay (G : Graph V) (w : List (V × V)) : run G w = overlay G fun i j => (i, j) ∈ w := by
  induction w generalizing G with
  | nil => ext; simp [run, overlay]
  | cons e w ih => ext i j; simp [run, ih, overlay, add, or_assoc, Prod.ext_iff]

theorem exists_words [Finite V] (G K : Graph V) :
    (∃ w, run G w = overlay G K) ∧
      ∃ w : List (V × V), w.foldl (fun H e => keep H fun i j => (i, j) ≠ e) G = keep G K := by
  have fin : ∀ s : Set (V × V), ∃ w : List (V × V), ∀ e, e ∈ w ↔ e ∈ s := fun s =>
    ⟨s.toFinite.toFinset.toList, by simp⟩
  constructor
  · obtain ⟨w, hw⟩ := fin {e | K e.1 e.2}
    exact ⟨w, by simp [run_eq_overlay, hw]⟩
  · obtain ⟨w, hw⟩ := fin {e | ¬ K e.1 e.2}
    have : ∀ (w : List (V × V)) (G : Graph V),
        w.foldl (fun H e => keep H fun i j => (i, j) ≠ e) G = keep G fun i j => (i, j) ∉ w := by
      intro w
      induction w with
      | nil => intro G; ext; simp [keep]
      | cons e w ih => intro G; ext i j; simp [ih, keep, and_assoc]
    exact ⟨w, by simp [this, hw]⟩

theorem deletion_answers_iff [Finite V] (G H : Graph V) :
    (∀ D, allConnected (keep G D) ↔ allConnected (keep H D)) ↔
      ∀ M, Minimal (fun M => M ≤ G ∧ allConnected M) M ↔ Minimal (fun M => M ≤ H ∧ allConnected M) M := by
  have mono : ∀ {M N : Graph V}, M ≤ N → allConnected M → allConnected N :=
    fun h hM u v => Relation.ReflTransGen.mono h _ _ (hM u v)
  have keep_le : ∀ {M N : Graph V}, M ≤ N → keep N M = M := fun h => by
    ext i j; exact ⟨And.right, fun hM => ⟨h i j hM, hM⟩⟩
  constructor
  · have key : ∀ {G H : Graph V}, (∀ D, allConnected (keep G D) ↔ allConnected (keep H D)) → ∀ M,
        Minimal (fun M => M ≤ G ∧ allConnected M) M → M ≤ H ∧ allConnected M := fun {G H} h M hM => by
      have h1 : allConnected (keep H M) := (h M).1 ((keep_le hM.prop.1).symm ▸ hM.prop.2)
      have h2 : allConnected (keep G (keep H M)) := (h _).2 (mono (fun _ _ e => ⟨e.1, e⟩) h1)
      exact ⟨fun i j e => (hM.le_of_le ⟨fun _ _ e => e.1, h2⟩ (fun _ _ e => e.2.2) i j e).2.1, hM.prop.2⟩
    have key' : ∀ {G H : Graph V}, (∀ D, allConnected (keep G D) ↔ allConnected (keep H D)) → ∀ M,
        Minimal (fun M => M ≤ G ∧ allConnected M) M → Minimal (fun M => M ≤ H ∧ allConnected M) M :=
      fun {G H} h M hM => ⟨key h M hM, fun N hN hle => hM.le_of_le ⟨hle.trans hM.prop.1, hN.2⟩ hle⟩
    exact fun h M => ⟨key' h M, key' (fun D => (h D).symm) M⟩
  · have key : ∀ {G H : Graph V}, (∀ M, Minimal (fun M => M ≤ G ∧ allConnected M) M →
        Minimal (fun M => M ≤ H ∧ allConnected M) M) → ∀ D, allConnected (keep G D) → allConnected (keep H D) :=
      fun {G H} h D hD => by
        obtain ⟨M, hle, hM⟩ := (Set.toFinite {M : Graph V | M ≤ G ∧ allConnected M}).exists_le_minimal
          ⟨fun _ _ e => e.1, hD⟩
        exact mono (fun i j e => ⟨(h M hM).prop.1 i j e, (hle i j e).2⟩) hM.prop.2
    exact fun h D => ⟨key (fun M => (h M).1) D, key (fun M => (h M).2) D⟩

end Cascade.Form.Graph.DirectedReach
