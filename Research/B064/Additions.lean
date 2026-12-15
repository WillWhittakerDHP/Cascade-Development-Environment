import Research.B064.PoolingCertificates

/-!
# Additions: path cells are sufficient, not necessary; the mark is needed

* `readThenName_order1`: a plan whose path cell has two bays is nevertheless
  preserved at order 1, so "every path cell is a record cell" is sufficient for
  preservation but not necessary; the exact condition is `LocallyRefutable`
  (covering of the failure set by record cells), by `invariant_certain_iff`.
* `Mark.no_bay_plan`: without the mark, no adaptive plan of two single-bay reads
  names the survivor in the four-bay exactly-one background.
-/

namespace PoolingCertificates

universe u v

section
variable {I : Type u} {V : Type v}

/-- Read bay `a`, ignore the reply, name bay `b`. -/
def readThenName (a b : I) : Plan I V 1 := .read a fun _ => .name b

theorem readThenName_order1 (a b : I) (good : V → Prop) (B : Family I V) :
    LocallyRefutable 1 B (Succeeds good (readThenName a b)) := by
  classical
  intro x _ hx
  refine ⟨{b}, by simp, fun y _ hy ha => hx ?_⟩
  simp only [Succeeds, readThenName, run] at hy ⊢
  rw [ha b (by simp)]
  exact hy

theorem readThenName_wins_order1 {a b : I} {B F G : Family I Bool} (hF : F ≤ B)
    (hG : G ≤ B) (h : Same 1 F G) :
    Wins (readThenName a b) F ↔ Wins (readThenName a b) G :=
  (invariant_certain_iff 1 B _).mpr (readThenName_order1 a b _ B) F G hF hG h

end

namespace Mark

/-- With single-bay reads only, two adaptive reads cannot name the survivor. -/
theorem no_bay_plan (p : Plan (Fin 4) Bool 2) : ¬ Wins p ExactlyOne := by
  classical
  intro hw
  obtain ⟨s, hs, hmem, cert⟩ := path_certificate p (fun _ => false)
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

end PoolingCertificates
