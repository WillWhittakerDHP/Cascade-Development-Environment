import Cascade.Support
import CascadeMemory.Correspondence.Presentations.Transfer

/-!
# Withdrawing a document as deleting its items

A document constrains the points as all its items together do (`hobs_itemsOf`).  Withdrawing it, translated as deleting
its items one after another, commutes with passing from documents to items when no two documents share an item
(`hstrong_itemsOf`).  When two documents list the same item it need not, even weakly (`not_hweak_shared_item`): the
item is deleted although the other document still lists it.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Presentations.Transfer

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons)

variable {Doc Tok M : Type} (items : Doc → List Tok)

/-- The items listed by some document in `A`. -/
def itemsOf (A : Set Doc) : Set Tok := {t | ∃ d ∈ A, t ∈ items d}

theorem hobs_itemsOf (B : Set M) (c : Tok → M → Prop) :
    HObs (fun A m => m ∈ Support.fam B (fun d m => ∀ t ∈ items d, c t m) A)
      (fun E m => m ∈ Support.fam B c E) id id (itemsOf items) := fun A m => by
  simp only [Support.fam, itemsOf, Set.mem_ofPred_eq, id_eq, forall_exists_index, and_imp, eq_iff_iff]
  exact and_congr_right fun _ => ⟨fun h d hd t ht => h t d hd ht, fun h t d hd ht => h d hd t ht⟩

theorem hstrong_itemsOf (hd : Pairwise fun d d' => (items d).Disjoint (items d')) :
    HStrong (fun A d => A \ {d}) (fun E t => E \ {t}) items (itemsOf items) := by
  have run : ∀ (l : List Tok) (E : Set Tok), runOps (fun E t => E \ {t}) E l = E \ {t | t ∈ l} := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro E; rw [runOps_cons, ih]; ext; simp [and_assoc]
  intro A d
  ext t
  simp only [run, itemsOf, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨d', ⟨hA, hne⟩, ht⟩ => ⟨⟨d', hA, ht⟩, hd hne ht⟩,
    fun ⟨⟨d', hA, ht⟩, hn⟩ => ⟨d', ⟨hA, fun h => hn (h ▸ ht)⟩, ht⟩⟩

theorem not_hweak_shared_item :
    ¬ HWeak (fun (A : Set Bool) d => A \ {d}) (fun (E : Set Unit) t => E \ {t})
      (fun E (m : Unit) => m ∈ Support.fam Set.univ (fun _ _ => False) E) id (fun _ => [()])
      (itemsOf fun _ => [()]) := fun h => by
  simpa [Support.fam, itemsOf] using h Set.univ true [] ()

end Cascade.Correspondence.Presentations.Transfer
