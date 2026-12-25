import Cascade.Standin.Refine

/-!
# When refinement by observations determines the answer

Each observation that `investigate` requests removes the edge asked about from the relevant unknown edges, and adds none
(`relevant_observe_sub`).  So, if every relevant unknown edge can be asked about, the question is one that `ask`
supports, and the observations are those of a completion of the stand-in, then the loop determines the answer once its
fuel is at least the number of relevant unknown edges (`investigate_determined`).
-/

set_option autoImplicit false

namespace Cascade.Standin.Refine

open Cascade Prep Reduce Combined Cascade.Standin

variable {n : ℕ} {S T : List (Fin n)} {ℓ : ℕ}

theorem mem_possible_of_relevant {p : Standin n} {e : GEdge} (he : e ∈ p.relevant S T ℓ) : e ∈ p.possible := by
  simp only [Standin.relevant, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at he
  have := tcone_sub _ _ _ _ e he.1
  simp only [Standin.hiN, List.mem_filter, List.mem_append] at this
  exact this.1.resolve_left he.2

theorem relevant_observe_sub {p : Standin n} {e : GEdge} (he : e ∈ p.relevant S T ℓ) (b : Bool) :
    ∀ f ∈ (observe p e b).relevant S T ℓ, f ∈ p.relevant S T ℓ ∧ f ≠ e := by
  cases b
  · refine fun f hf => ⟨relevant_supplyAbsent_sub p e f hf, ?_⟩
    exact ((mem_hiN_supplyAbsent p e f).1 (tcone_sub _ _ _ _ f (List.mem_filter.1 hf).1)).2
  · exact relevant_supplyPresent_sub p (mem_possible_of_relevant he)

theorem ask_supported_iff {p : Standin n} : (∀ why, ask p S T ℓ ≠ .unsupported why) ↔
    p.nameable S T = true ∧ p.endpointsPresent S T = true ∧ p.ungated = true := by
  unfold ask askUngated
  cases h1 : p.nameable S T <;> cases h2 : p.endpointsPresent S T <;> cases h3 : p.ungated <;> simp [h1, h2, h3]
  intro why
  split <;> simp

theorem investigate_determined (c : List (Fin n) × List GEdge) (fuel : ℕ) (p : Standin n) (hc : c ∈ p.Γ)
    (hs : ∀ why, ask p S T ℓ ≠ .unsupported why) (hi : ∀ e ∈ p.relevant S T ℓ, identifiable p e = true)
    (hf : (p.relevant S T ℓ).toFinset.card ≤ fuel) :
    ∃ b, (investigate p S T ℓ (fun e => c.2.contains e) fuel).2 = .determined b := by
  have hrel {p : Standin n} (hc : c ∈ p.Γ) (hs : ∀ why, ask p S T ℓ ≠ .unsupported why) :
      (∃ b, ask p S T ℓ = .determined b) ∨ (∃ y z, ask p S T ℓ = .underdetermined y z) ∧ p.relevant S T ℓ ≠ [] := by
    cases h : ask p S T ℓ with
    | unsupported why => exact (hs why h).elim
    | noAdmissible => exact ((askUngated_noAdmissible h).subset ⟨p, by simp, hc⟩).elim
    | refused b =>
      exfalso
      unfold ask askUngated at h
      split_ifs at h with h1 h2 h3 h4
      · simp at h4
      · split at h <;> cases h
    | inconclusive => exact (askUngated_cases _ _ _ _ _ h).elim
    | determined b => exact .inl ⟨b, rfl⟩
    | underdetermined y z =>
      refine .inr ⟨⟨y, z, rfl⟩, fun hr => relevant_nil_not_under p hr ?_ y z h⟩
      exact ((edges_family p c.2).1 ⟨c.1, hc⟩).1
  induction fuel generalizing p with
  | zero =>
    obtain h | ⟨-, h⟩ := hrel hc hs
    · exact h
    · exact (h (by simpa using hf)).elim
  | succ fuel ih =>
    obtain ⟨b, h⟩ | ⟨⟨y, z, h⟩, hr⟩ := hrel hc hs
    · exact ⟨b, by simp [investigate, h]⟩
    have hask : askable p S T ℓ = p.relevant S T ℓ := List.filter_eq_self.2 hi
    obtain ⟨e, he, her⟩ : ∃ e, nextSupply p S T ℓ = some e ∧ e ∈ p.relevant S T ℓ := by
      unfold nextSupply
      rw [hask]
      split
      · next e he => exact ⟨e, rfl, List.mem_of_find?_eq_some he⟩
      · exact ⟨_, List.head?_eq_some_head hr, List.head_mem hr⟩
    have hsub := relevant_observe_sub her (c.2.contains e)
    simp only [investigate, h, he]
    refine ih _ ?_ ?_ (fun f hf => ?_) ?_
    · unfold observe
      split
      · next hce =>
        rw [supplyPresent_family p (nextSupply_mem he)]
        exact ⟨hc, by simpa using hce⟩
      · next hce =>
        rw [supplyAbsent_family]
        exact ⟨hc, by simpa using hce⟩
    · obtain ⟨h1, h2, h3⟩ := ask_supported_iff.1 hs
      refine ask_supported_iff.2 ?_
      unfold observe
      split
      · refine ⟨h1, h2, ?_⟩
        simp only [Standin.ungated, Standin.supplyPresent, List.cons_append, List.all_cons, Bool.and_eq_true] at h3 ⊢
        exact ⟨List.all_eq_true.1 h3 e (List.mem_append_right _ (mem_possible_of_relevant her)), h3⟩
      · exact ⟨h1, h2, h3⟩
    · have := hi f (hsub f hf).1
      unfold observe
      split <;> exact this
    · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hf)
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun f hf => by simpa using (hsub f (by simpa using hf)).1, fun h => ?_⟩
      have : e ∈ (p.relevant S T ℓ).toFinset := by simpa using her
      rw [← h] at this
      exact (hsub e (by simpa using this)).2 rfl

end Cascade.Standin.Refine
