import CascadeMemory.Language.ConsequenceSystems.Exchange

/-!
# Exchange and anti-exchange together

A consequence system has both exactly when one further fact brings only itself (`exchange_and_antiExchange_iff`).  Then
nothing follows from a finite set but its members and what follows from nothing, and the same holds of any set each of
whose consequences follows from a finite part of it (`cl_eq_union_of_exchange_antiExchange`; a finite set is its own
finite part, so it needs no assumption).  If that is so of every set, the system is free but for the facts of `cl ∅`.
Without that finiteness infinite sets can have further consequences (`exchange_antiExchange_not_free`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set

variable {E : Type*} {cl : Set E → Set E}

theorem exchange_and_antiExchange_iff (hcl : IsConsequence cl) :
    Exchange cl ∧ AntiExchange cl ↔ ∀ e S, cl (insert e S) = insert e (cl S) := by
  constructor
  · rintro ⟨hx, ha⟩ e S
    refine Subset.antisymm (fun f hf => ?_)
      (insert_subset (hcl.ext _ (mem_insert e S)) (hcl.mono (subset_insert e S)))
    by_contra hn
    obtain ⟨hne, hfS⟩ := not_or.1 hn
    refine ha S e f (Ne.symm hne) (fun he => hfS ?_) hfS hf (hx S e f hf hfS)
    exact hcl.idem S ▸ hcl.mono (insert_subset he (hcl.ext S)) hf
  · intro h
    have key {S e f} (hf : f ∈ cl (insert e S)) (hfS : f ∉ cl S) : f = e := (h e S ▸ hf).resolve_right hfS
    exact ⟨fun S e f hf hfS => key hf hfS ▸ hcl.ext _ (mem_insert _ _),
      fun S e f hne _ hfS hf => absurd (key hf hfS).symm hne⟩

theorem cl_eq_union_of_exchange_antiExchange (hcl : IsConsequence cl) (hx : Exchange cl) (ha : AntiExchange cl)
    (S : Set E) (hfin : ∀ e ∈ cl S, ∃ T ⊆ S, T.Finite ∧ e ∈ cl T) : cl S = S ∪ cl ∅ := by
  refine Subset.antisymm (fun e he => ?_) (union_subset (hcl.ext S) (hcl.mono (empty_subset S)))
  obtain ⟨T, hTS, hT, he⟩ := hfin e he
  have : cl T = T ∪ cl ∅ := by
    clear hTS he
    induction T, hT using Set.Finite.induction_on with
    | empty => simp
    | insert _ _ ih => rw [(exchange_and_antiExchange_iff hcl).1 ⟨hx, ha⟩, ih, insert_union]
  exact union_subset_union_left _ hTS (this ▸ he)

open Classical in
theorem exchange_antiExchange_not_free : ∃ cl : Set ℕ → Set ℕ, IsConsequence cl ∧ Exchange cl ∧ AntiExchange cl ∧
    ∃ S, cl S ≠ S ∪ cl ∅ := by
  let cl : Set ℕ → Set ℕ := fun S => if S.Finite then S else univ
  have hcl : IsConsequence cl := by
    refine ⟨fun S => ?_, fun {S T} h => ?_, fun S => ?_⟩
    · by_cases hS : S.Finite <;> simp [cl, hS]
    · by_cases hT : T.Finite
      · simpa [cl, hT, hT.subset h]
      · simp [cl, hT]
    · by_cases hS : S.Finite <;> simp [cl, hS]
  obtain ⟨hx, ha⟩ := (exchange_and_antiExchange_iff hcl).2 fun e S => by
    by_cases hS : S.Finite <;> simp [cl, hS]
  refine ⟨cl, hcl, hx, ha, Ioi 0, fun h => ?_⟩
  have : (0 : ℕ) ∈ Ioi 0 ∪ cl ∅ := h ▸ (by simp [cl, Ioi_infinite] : (0 : ℕ) ∈ cl (Ioi 0))
  simp [cl] at this

end Cascade.Language.ConsequenceSystems
