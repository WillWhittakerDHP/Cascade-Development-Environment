import Research.B1B90.Relevance

/-!
# critic-2 probe (B1-B90): graft-closedness is not necessary, even for a non-constant question

D = {00, 01, 11} (x 0 → x 1) is not graft-closed, f = first bit, yet Essential = Relevant at every
coordinate and the flip set {0} determines f and lies in every determining set.
-/

namespace B1B90.Critic2
open B1B90.Relevance

def DD : Set (Fin 2 → Bool) := {x | x 0 = true → x 1 = true}
def ff : (Fin 2 → Bool) → Bool := fun x => x 0

theorem not_graftClosed : ¬ GraftClosed DD := by
  intro h
  have := h ![false, false] (by simp [DD]) ![true, true] (by simp [DD]) 0
  simp [DD, Function.update] at this

theorem flip0 : Flip DD ff 0 :=
  ⟨![false, true], by simp [DD], ![true, true], by simp [DD],
    fun j hj => by fin_cases j <;> simp_all, by decide⟩

theorem det0 : Determines DD ff {0} := fun x _ y _ h => h 0 rfl

theorem not_flip1 : ¬ Flip DD ff 1 := by
  rintro ⟨x, -, y, -, hag, hne⟩
  exact hne (hag 0 (by decide))

theorem not_det1 : ¬ Determines DD ff {1} := by
  intro h
  have := h ![false, true] (by simp [DD]) ![true, true] (by simp [DD])
    (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; rfl)
  simp [ff] at this

/-- Essential = Relevant at every coordinate although `DD` is not graft-closed. -/
theorem essential_iff_relevant (i : Fin 2) : PEssential DD ff i ↔ PRelevant DD ff i := by
  constructor
  · intro h
    exact pRelevant_of_pEssential (Finset.univ) (by rw [Finset.coe_univ]; exact determines_univ) h
  · intro h
    obtain ⟨S, hS, hiS⟩ := (pRelevant_iff_minDet i).1 h
    rw [pEssential_iff_flip]
    -- S is minimal determining; {0} determines, so S must be {0}
    have h0S : (0 : Fin 2) ∈ S := flip_mem_of_determines hS.1 flip0
    have hS0 : S = {0} := by
      by_contra hne
      exact hS.2 {0} ⟨by simpa using h0S, fun hsub => hne
        (Set.Subset.antisymm hsub (by simpa using h0S))⟩ det0
    subst hS0
    rw [Set.mem_singleton_iff.1 hiS]; exact flip0

/-- The flip set is the least determining set. -/
theorem flip_least :
    Determines DD ff {i | Flip DD ff i} ∧ ∀ E, Determines DD ff E → {i | Flip DD ff i} ⊆ E := by
  have e : {i | Flip DD ff i} = {0} := by
    ext i; fin_cases i
    · simp [flip0]
    · simp [not_flip1]
  rw [e]
  exact ⟨det0, fun E hE i hi => by rw [Set.mem_singleton_iff.1 hi]; exact flip_mem_of_determines hE flip0⟩

end B1B90.Critic2
