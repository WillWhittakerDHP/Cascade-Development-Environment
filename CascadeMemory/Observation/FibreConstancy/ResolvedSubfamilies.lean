import Cascade.Observation

/-!
# Passing from a resolved subfamily to the whole family

Whether an observation resolves a question on a family depends only on the pairs of outcome and answer realized there,
and fewer pairs are easier to resolve (`resolves_of_pairs_subset`).  If a subfamily `Γ` realizes every outcome of `Δ`,
the question is resolved on `Δ` exactly when it is resolved on `Γ` and `Γ` realizes every pair of `Δ`
(`resolves_iff_pairs_subset`).  In general the outcomes that `Γ` does not realize have to be resolved by themselves
(`resolves_iff_of_subset`); if they are, only the pairs at outcomes of `Γ` matter.

The least families on which a question is not resolved are the pairs of situations with one outcome and two answers
(`minimal_not_resolves_iff`), and every family on which it is not resolved contains one.

Realizing every outcome and every answer separately is not enough.  An observation and a
question extend by one situation, with no new outcome and no new answer, to a pair that is not resolved, iff the
question has two answers (`exists_unresolved_extension_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.FibreConstancy

variable {M M' O A : Type} {Γ Δ : Set M} {obs : M → O} {q : M → A}

theorem resolves_of_pairs_subset {Γ' : Set M'} {obs' : M' → O} {q' : M' → A}
    (h : (fun m => (obs' m, q' m)) '' Γ' ⊆ (fun m => (obs m, q m)) '' Γ) (hr : Resolves Γ obs q) :
    Resolves Γ' obs' q' := by
  intro m hm n hn e
  obtain ⟨m₁, hm₁, e₁⟩ := h ⟨m, hm, rfl⟩
  obtain ⟨n₁, hn₁, e₂⟩ := h ⟨n, hn, rfl⟩
  simp only [Prod.mk.injEq] at e₁ e₂
  rw [← e₁.2, ← e₂.2]
  exact hr m₁ hm₁ n₁ hn₁ (e₁.1.trans (e.trans e₂.1.symm))

theorem resolves_iff_of_subset (h : Γ ⊆ Δ) :
    Resolves Δ obs q ↔ Resolves Γ obs q ∧
      (∀ m ∈ Δ, obs m ∈ obs '' Γ → (obs m, q m) ∈ (fun m => (obs m, q m)) '' Γ) ∧
      Resolves {m ∈ Δ | obs m ∉ obs '' Γ} obs q := by
  constructor
  · refine fun hr => ⟨fun m hm n hn => hr m (h hm) n (h hn), ?_, fun m hm n hn => hr m hm.1 n hn.1⟩
    rintro m hm ⟨n, hn, e⟩
    exact ⟨n, hn, Prod.ext e (hr n (h hn) m hm e)⟩
  · rintro ⟨hΓ, hp, hr⟩ m hm n hn e
    by_cases ho : obs m ∈ obs '' Γ
    · obtain ⟨m₁, hm₁, e₁⟩ := hp m hm ho
      obtain ⟨n₁, hn₁, e₂⟩ := hp n hn (e ▸ ho)
      simp only [Prod.mk.injEq] at e₁ e₂
      rw [← e₁.2, ← e₂.2]
      exact hΓ m₁ hm₁ n₁ hn₁ (e₁.1.trans (e.trans e₂.1.symm))
    · exact hr m ⟨hm, ho⟩ n ⟨hn, e ▸ ho⟩ e

theorem resolves_iff_pairs_subset (h : Γ ⊆ Δ) (ho : obs '' Δ ⊆ obs '' Γ) :
    Resolves Δ obs q ↔
      Resolves Γ obs q ∧ (fun m => (obs m, q m)) '' Δ ⊆ (fun m => (obs m, q m)) '' Γ := by
  refine ⟨fun hr => ?_, fun ⟨hr, hp⟩ => resolves_of_pairs_subset hp hr⟩
  obtain ⟨hΓ, hp, -⟩ := (resolves_iff_of_subset h).1 hr
  exact ⟨hΓ, by rintro _ ⟨m, hm, rfl⟩; exact hp m hm (ho ⟨m, hm, rfl⟩)⟩

theorem exists_unresolved_extension_iff (obs : M → O) (q : M → A) :
    (∃ (obs' : Option M → O) (q' : Option M → A), obs' ∘ some = obs ∧ q' ∘ some = q ∧
        Set.range obs' = Set.range obs ∧ Set.range q' = Set.range q ∧ ¬ Resolves Set.univ obs' q') ↔
      ∃ m n, q m ≠ q n := by
  constructor
  · rintro ⟨obs', q', -, -, -, hq, hr⟩
    by_contra hc
    push Not at hc
    refine hr fun m _ n _ _ => ?_
    obtain ⟨m₁, e₁⟩ := hq ▸ Set.mem_range_self (f := q') m
    obtain ⟨n₁, e₂⟩ := hq ▸ Set.mem_range_self (f := q') n
    rw [← e₁, ← e₂, hc m₁ n₁]
  · rintro ⟨m, n, hne⟩
    refine ⟨fun x => x.elim (obs m) obs, fun x => x.elim (q n) q, rfl, rfl, ?_, ?_, fun hr => ?_⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_ | x, rfl⟩
        exacts [⟨m, rfl⟩, ⟨x, rfl⟩]
      · rintro _ ⟨x, rfl⟩
        exact ⟨some x, rfl⟩
    · refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_ | x, rfl⟩
        exacts [⟨n, rfl⟩, ⟨x, rfl⟩]
      · rintro _ ⟨x, rfl⟩
        exact ⟨some x, rfl⟩
    · exact hne (hr (some m) trivial none trivial rfl)

theorem minimal_not_resolves_iff {S : Set M} :
    Minimal (fun S => ¬ Resolves S obs q) S ↔ ∃ m n, obs m = obs n ∧ q m ≠ q n ∧ S = {m, n} := by
  have pair {m n : M} (e : obs m = obs n) (hne : q m ≠ q n) : ¬ Resolves {m, n} obs q := fun h =>
    hne (h m (.inl rfl) n (.inr rfl) e)
  constructor
  · intro h
    have hS := h.1
    simp only [Resolves, not_forall] at hS
    obtain ⟨m, hm, n, hn, e, hne⟩ := hS
    have hs : ({m, n} : Set M) ⊆ S := by rintro _ (rfl | rfl) <;> assumption
    exact ⟨m, n, e, hne, (h.2 (pair e hne) hs).antisymm hs⟩
  · rintro ⟨m, n, e, hne, rfl⟩
    refine ⟨pair e hne, fun T hT hs => ?_⟩
    simp only [Resolves, not_forall] at hT
    obtain ⟨a, ha, b, hb, -, hab⟩ := hT
    rintro _ (rfl | rfl) <;> rcases hs ha with rfl | rfl <;> rcases hs hb with rfl | rfl <;>
      first | assumption | exact absurd rfl hab

end Cascade.Observation.FibreConstancy
