import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# Explanations that never win

With finitely many explanations, one that is never cheapest, at any prices, can be discarded without changing any
answer field (`Field.F_keep`).  It can still be the cheapest explanation of its own answer, so two accounts with the
same field at all prices need not have least costs that differ by an amount common to all answers
(`IdleExplanation.same_field`, `IdleExplanation.least_costs`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing

variable {ι E α : Type*}

/-- The account with only the explanations in `s`. -/
def Field.keep (P : Repricing.Field ι E α) (s : Set E) : Repricing.Field ι s α :=
  ⟨fun e => P.c e, fun e => P.D e, fun e => P.q e⟩

theorem Field.F_keep [Finite E] (P : Repricing.Field ι E α) {s : Set E}
    (h : ∀ w, ∀ e, P.K w e < ⊤ → (∀ f, P.K w e ≤ P.K w f) → e ∈ s) (w : ι → ℕ∞) : (P.keep s).F w = P.F w := by
  ext x
  constructor
  · rintro ⟨e, ⟨ht, hle⟩, rfl⟩
    have : Nonempty E := ⟨e⟩
    obtain ⟨g, hg⟩ := Finite.exists_min (P.K w)
    exact ⟨e, ⟨ht, fun f => (hle ⟨g, h w g ((hg e).trans_lt ht) hg⟩).trans (hg f)⟩, rfl⟩
  · rintro ⟨e, ⟨ht, hle⟩, rfl⟩
    exact ⟨⟨e, h w e ht hle⟩, ⟨ht, fun f => hle f⟩, rfl⟩

namespace IdleExplanation

/-- One report.  The answer `true` is explained at the report's price, or at the fixed cost 2; the answer `false` at the
fixed cost 1. -/
def account : Repricing.Field Unit (Fin 3) Bool := ⟨![0, 1, 2], ![{()}, ∅, ∅], ![true, false, true]⟩

theorem same_field (w : Unit → ℕ∞) : (account.keep {2}ᶜ).F w = account.F w := by
  refine account.F_keep (fun w e _ hle => ?_) w
  rintro rfl
  have := hle 1
  simp [Field.K, account] at this

open Classical in
theorem least_costs (t : ℕ∞) :
    (account.keep {2}ᶜ).M (fun _ => t) true = t ∧ account.M (fun _ => t) true = min t 2 ∧
      (account.keep {2}ᶜ).M (fun _ => t) false = 1 ∧ account.M (fun _ => t) false = 1 := by
  have least {E : Type} [Fintype E] (P : Repricing.Field Unit E Bool) (e : E)
      (h : ∀ f, P.q f = P.q e → P.K (fun _ => t) e ≤ P.K (fun _ => t) f) :
      P.M (fun _ => t) (P.q e) = P.K (fun _ => t) e :=
    le_antisymm (Finset.inf_le (by simp)) (Finset.le_inf fun f hf => h f (by simpa using hf))
  refine ⟨(least (account.keep {2}ᶜ) ⟨0, by simp⟩ ?_).trans ?_, ?_,
    (least (account.keep {2}ᶜ) ⟨1, by simp⟩ ?_).trans ?_, (least account 1 ?_).trans ?_⟩
  · rintro ⟨e, he⟩ hq; fin_cases e <;> first | exact absurd rfl he | simp_all [Field.keep, Field.K, account]
  · simp [Field.keep, Field.K, account]
  · rcases le_total t 2 with h | h
    · refine (least account 0 fun e _ => ?_).trans ?_
      · fin_cases e <;> simp_all [Field.K, account]
      · simp [Field.K, account, h]
    · refine (least account 2 fun e _ => ?_).trans ?_
      · fin_cases e <;> simp_all [Field.K, account]
      · simp [Field.K, account, h]
  · rintro ⟨e, he⟩ hq; fin_cases e <;> first | exact absurd rfl he | simp_all [Field.keep, Field.K, account]
  · simp [Field.keep, Field.K, account]
  · intro e; fin_cases e <;> simp [Field.K, account]
  · simp [Field.K, account]

end IdleExplanation
end Cascade.Answer.Field.Repricing
