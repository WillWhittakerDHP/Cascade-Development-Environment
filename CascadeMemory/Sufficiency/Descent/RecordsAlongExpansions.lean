import Cascade.Family.Fitting
import Cascade.Observation

/-!
# Records along iterated expansions

A history of `n` steps is formed by expanding each case `n` times by its possible successors (`histories`).  At one
step, `ρ` a record and `q` a question, three conditions differ: the record before the step determines the record after
it; the record before determines the answer after; the record after determines the answer after, on the changed
family.  If the first holds at every step and the third at the last, then the record at the start determines the
answer at the end (`resolves_along`).  The second does not give either of the others (`before_after_separate`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent

open Family Observation

variable {M O A : Type}

/-- The histories of `n` steps: `Γ` expanded `n` times by the possible successors of the last case.  Values after `n`
are not constrained. -/
def histories (Γ : Set M) (next : M → Set M) (n : ℕ) : Set (ℕ → M) :=
  {h | h 0 ∈ Γ ∧ ∀ i < n, (h i, h (i + 1)) ∈ expand Set.univ next}

theorem resolves_along {Γ : Set M} {next : M → Set M} {n : ℕ} {ρ : M → O} {q : M → A}
    (track : ∀ i < n, Resolves (expand ((· i) '' histories Γ next i) next) (ρ ∘ Prod.fst) (ρ ∘ Prod.snd))
    (last : Resolves ((· n) '' histories Γ next n) ρ q) :
    Resolves (histories Γ next n) (fun h => ρ (h 0)) fun h => q (h n) := by
  intro h hh h' hh' e
  refine last _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩ ?_
  have key : ∀ i ≤ n, ρ (h i) = ρ (h' i) := by
    intro i
    induction i with
    | zero => exact fun _ => e
    | succ i ih =>
      intro hi
      have mem {g} (hg : g ∈ histories Γ next n) : (g i, g (i + 1)) ∈ expand ((· i) '' histories Γ next i) next :=
        ⟨⟨g, ⟨hg.1, fun j hj => hg.2 j (by omega)⟩, rfl⟩, (hg.2 i hi).2⟩
      exact track i hi _ (mem hh) _ (mem hh') (ih (by omega))
  exact key n le_rfl

theorem before_after_separate :
    (let E := expand (Set.univ : Set (Bool × Bool)) fun m => {(m.2, m.2)};
      Resolves E (fun p => p.1.1) (fun _ => true) ∧ Resolves (Prod.snd '' E) Prod.fst (fun _ => true) ∧
        ¬ Resolves E (fun p => p.1.1) fun p => p.2.1) ∧
      let E := expand {m : Bool × Bool | m.2 = !m.1} fun m => {(false, m.2)};
      Resolves E (fun p => p.1.1) (fun p => p.2.2) ∧ Resolves E (fun p => p.1.1) (fun p => p.2.1) ∧
        ¬ Resolves (Prod.snd '' E) Prod.fst Prod.snd := by
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun h => ?_⟩, ?_, ?_, fun h => ?_⟩
  · simpa using h ((true, true), (true, true)) ⟨trivial, rfl⟩ ((true, false), (false, false)) ⟨trivial, rfl⟩ rfl
  · intro p hp p' hp' (e : p.1.1 = p'.1.1)
    have h1 : p.2 = (false, p.1.2) := hp.2
    have h2 : p'.2 = (false, p'.1.2) := hp'.2
    have h3 : p.1.2 = !p.1.1 := hp.1
    have h4 : p'.1.2 = !p'.1.1 := hp'.1
    simp [h1, h2, h3, h4, e]
  · intro p hp p' hp' _
    have h1 : p.2 = (false, p.1.2) := hp.2
    have h2 : p'.2 = (false, p'.1.2) := hp'.2
    simp [h1, h2]
  · simpa using h (false, false) ⟨((true, false), (false, false)), ⟨rfl, rfl⟩, rfl⟩ (false, true)
      ⟨((false, true), (false, true)), ⟨rfl, rfl⟩, rfl⟩ rfl

end Cascade.Sufficiency.Descent
