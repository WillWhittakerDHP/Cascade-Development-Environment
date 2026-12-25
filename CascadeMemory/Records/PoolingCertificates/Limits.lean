import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Path cells are sufficient, not necessary; the mark is needed

* `readThenName_order1`: a plan that reads one bay and names another is preserved at order 1, though its path has two
  bays.
* `Mark.no_bay_plan`: without the mark, no adaptive plan of two single-bay reads
  names the survivor in the four-bay exactly-one background.
-/

namespace Cascade.Records.PoolingCertificates

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
universe u v

section
variable {I : Type u} {V : Type v}

/-- Read bay `a`, ignore the reply, name bay `b`. -/
def readThenName (a b : I) : Tree I V I := .ask a fun _ => .done b

theorem readThenName_within (a b : I) : (readThenName a b : Tree I V I).Within Set.univ 1 := ⟨trivial, fun _ => trivial⟩

theorem readThenName_order1 (a b : I) (good : V → Prop) (B : Family I V) :
    LocallyRefutable 1 B (Succeeds good bay (readThenName a b)) := by
  classical
  intro x _ hx
  refine ⟨{b}, by simp, fun y _ hy ha => hx ?_⟩
  simp only [Succeeds, readThenName, run, Tree.run] at hy ⊢
  rw [ha b (by simp)]
  exact hy

end

namespace Mark

theorem no_bay_plan {p : Tree (Fin 4) Bool (Fin 4)} (hp : p.Within Set.univ 2) : ¬ Wins bay p ExactlyOne := by
  classical
  intro hw
  obtain ⟨s, hs, hmem, cert⟩ := path_certificate hp (fun _ => false)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ∉ s := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset (Fin 4)) ⊆ s := fun i _ => hall i
    have := Finset.card_le_card this
    simp at this
    omega
  have ha : ∀ i ∈ s, (fun _ => false : Case (Fin 4) Bool) i = e j i := by
    intro i hi
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [e, this]
  have hr := cert (e j) ha
  have hwin := hw (e j) (exactlyOne_e j)
  simp only [Succeeds, hr, e, decide_eq_true_eq] at hwin
  exact hj (hwin ▸ hmem)

end Mark

end Cascade.Records.PoolingCertificates
